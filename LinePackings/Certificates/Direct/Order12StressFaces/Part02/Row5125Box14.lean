module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5125Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5125Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5125 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5125_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5125Pattern row5125Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box5125_14_start : Option (Grid 12) := box5125_14_startRows.map Grid.ofRows
private theorem box5125_14_start_eq : (some (angleStart row5125Pattern row5125Cuts (208959985835573, 209329421742506))) = box5125_14_start := by decide +kernel

private def box5125_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_start.bind (run row5125Orientation.signs 8 0x3261403121303210437132612130714343713261a174))).map Grid.toRows)
private def box5125_14_gram0_run0 : Option (Grid 12) := box5125_14_gram0_run0Rows.map Grid.ofRows
private theorem box5125_14_gram0_run0_eq : (box5125_14_start.bind (run row5125Orientation.signs 8 0x3261403121303210437132612130714343713261a174)) = box5125_14_gram0_run0 := by decide +kernel

private def box5125_14_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram0_run0.bind (run row5125Orientation.signs 3 0x326140312130))).map Grid.toRows)
private def box5125_14_gram0_run8 : Option (Grid 12) := box5125_14_gram0_run8Rows.map Grid.ofRows
private theorem box5125_14_gram0_run8_eq : (box5125_14_gram0_run0.bind (run row5125Orientation.signs 3 0x326140312130)) = box5125_14_gram0_run8 := by decide +kernel

private theorem box5125_14_gram0_run : box5125_14_start.bind (run row5125Orientation.signs 11 0x3261403121303210437132612130714343713261a174) = box5125_14_gram0_run8 :=
  run_from_eq row5125Orientation.signs 8 3 0x3261403121303210437132612130714343713261a174 box5125_14_gram0_run0_eq (box5125_14_gram0_run8_eq)

private def box5125_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_14_gram0_run8 0 0 6 9 (-119053892000608) false).map Grid.toRows)
private def box5125_14_gram0_left : Option (Grid 12) := box5125_14_gram0_leftRows.map Grid.ofRows
private theorem box5125_14_gram0_left_eq : splitChild? row5125Orientation.signs box5125_14_gram0_run8 0 0 6 9 (-119053892000608) false = box5125_14_gram0_left := by decide +kernel

private def box5125_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_14_gram0_run8 0 0 6 9 (-119053892000608) true).map Grid.toRows)
private def box5125_14_gram0_right : Option (Grid 12) := box5125_14_gram0_rightRows.map Grid.ofRows
private theorem box5125_14_gram0_right_eq : splitChild? row5125Orientation.signs box5125_14_gram0_run8 0 0 6 9 (-119053892000608) true = box5125_14_gram0_right := by decide +kernel

private def box5125_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram0_left.bind (run row5125Orientation.signs 8 0x42102130321032612130321032612130321032612130321032612130321064a9a6959365326121303210))).map Grid.toRows)
private def box5125_14_gram1_run0 : Option (Grid 12) := box5125_14_gram1_run0Rows.map Grid.ofRows
private theorem box5125_14_gram1_run0_eq : (box5125_14_gram0_left.bind (run row5125Orientation.signs 8 0x42102130321032612130321032612130321032612130321032612130321064a9a6959365326121303210)) = box5125_14_gram1_run0 := by decide +kernel

private def box5125_14_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram1_run0.bind (run row5125Orientation.signs 8 0x4210213032103261213032103261213032103261213032103261))).map Grid.toRows)
private def box5125_14_gram1_run8 : Option (Grid 12) := box5125_14_gram1_run8Rows.map Grid.ofRows
private theorem box5125_14_gram1_run8_eq : (box5125_14_gram1_run0.bind (run row5125Orientation.signs 8 0x4210213032103261213032103261213032103261213032103261)) = box5125_14_gram1_run8 := by decide +kernel

private def box5125_14_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram1_run8.bind (run row5125Orientation.signs 5 0x42102130321032612130))).map Grid.toRows)
private def box5125_14_gram1_run16 : Option (Grid 12) := box5125_14_gram1_run16Rows.map Grid.ofRows
private theorem box5125_14_gram1_run16_eq : (box5125_14_gram1_run8.bind (run row5125Orientation.signs 5 0x42102130321032612130)) = box5125_14_gram1_run16 := by decide +kernel

private theorem box5125_14_gram1_run : box5125_14_gram0_left.bind (run row5125Orientation.signs 21 0x42102130321032612130321032612130321032612130321032612130321064a9a6959365326121303210) = box5125_14_gram1_run16 :=
  run_from_eq row5125Orientation.signs 8 13 0x42102130321032612130321032612130321032612130321032612130321064a9a6959365326121303210 box5125_14_gram1_run0_eq (run_from_eq row5125Orientation.signs 8 5 0x4210213032103261213032103261213032103261213032103261 box5125_14_gram1_run8_eq (box5125_14_gram1_run16_eq))

private def box5125_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_14_gram1_run16 0 0 10 11 (94065559810084) false).map Grid.toRows)
private def box5125_14_gram1_left : Option (Grid 12) := box5125_14_gram1_leftRows.map Grid.ofRows
private theorem box5125_14_gram1_left_eq : splitChild? row5125Orientation.signs box5125_14_gram1_run16 0 0 10 11 (94065559810084) false = box5125_14_gram1_left := by decide +kernel

private def box5125_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_14_gram1_run16 0 0 10 11 (94065559810084) true).map Grid.toRows)
private def box5125_14_gram1_right : Option (Grid 12) := box5125_14_gram1_rightRows.map Grid.ofRows
private theorem box5125_14_gram1_right_eq : splitChild? row5125Orientation.signs box5125_14_gram1_run16 0 0 10 11 (94065559810084) true = box5125_14_gram1_right := by decide +kernel

private def box5125_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram1_left.bind (run row5125Orientation.signs 2 0xb7a5b5a9))).map Grid.toRows)
private def box5125_14_gram2_run0 : Option (Grid 12) := box5125_14_gram2_run0Rows.map Grid.ofRows
private theorem box5125_14_gram2_run0_eq : (box5125_14_gram1_left.bind (run row5125Orientation.signs 2 0xb7a5b5a9)) = box5125_14_gram2_run0 := by decide +kernel

private theorem box5125_14_gram2_run : box5125_14_gram1_left.bind (run row5125Orientation.signs 2 0xb7a5b5a9) = box5125_14_gram2_run0 :=
  box5125_14_gram2_run0_eq

private def box5125_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_14_gram2_run0 0 0 6 9 (-164191656871557) false).map Grid.toRows)
private def box5125_14_gram2_left : Option (Grid 12) := box5125_14_gram2_leftRows.map Grid.ofRows
private theorem box5125_14_gram2_left_eq : splitChild? row5125Orientation.signs box5125_14_gram2_run0 0 0 6 9 (-164191656871557) false = box5125_14_gram2_left := by decide +kernel

private def box5125_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_14_gram2_run0 0 0 6 9 (-164191656871557) true).map Grid.toRows)
private def box5125_14_gram2_right : Option (Grid 12) := box5125_14_gram2_rightRows.map Grid.ofRows
private theorem box5125_14_gram2_right_eq : splitChild? row5125Orientation.signs box5125_14_gram2_run0 0 0 6 9 (-164191656871557) true = box5125_14_gram2_right := by decide +kernel

private def box5125_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram2_left.bind (run row5125Orientation.signs 1 0x9062))).map Grid.toRows)
private def box5125_14_gram3_run0 : Option (Grid 12) := box5125_14_gram3_run0Rows.map Grid.ofRows
private theorem box5125_14_gram3_run0_eq : (box5125_14_gram2_left.bind (run row5125Orientation.signs 1 0x9062)) = box5125_14_gram3_run0 := by decide +kernel

private theorem box5125_14_gram3_run : box5125_14_gram2_left.bind (run row5125Orientation.signs 1 0x9062) = box5125_14_gram3_run0 :=
  box5125_14_gram3_run0_eq

def box5125_14_gram3 : Tree 12 := .close 1 0x9062
private theorem box5125_14_gram3_checked : box5125_14_gram3.checkToFrom row5125Orientation.signs (fun _ => false) box5125_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box5125_14_gram3_run (by decide +kernel)

private def box5125_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram2_right.bind (run row5125Orientation.signs 8 0x76a5659776a5659776a5659776a5659776b9))).map Grid.toRows)
private def box5125_14_gram4_run0 : Option (Grid 12) := box5125_14_gram4_run0Rows.map Grid.ofRows
private theorem box5125_14_gram4_run0_eq : (box5125_14_gram2_right.bind (run row5125Orientation.signs 8 0x76a5659776a5659776a5659776a5659776b9)) = box5125_14_gram4_run0 := by decide +kernel

private def box5125_14_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram4_run0.bind (run row5125Orientation.signs 1 0x76a5))).map Grid.toRows)
private def box5125_14_gram4_run8 : Option (Grid 12) := box5125_14_gram4_run8Rows.map Grid.ofRows
private theorem box5125_14_gram4_run8_eq : (box5125_14_gram4_run0.bind (run row5125Orientation.signs 1 0x76a5)) = box5125_14_gram4_run8 := by decide +kernel

private theorem box5125_14_gram4_run : box5125_14_gram2_right.bind (run row5125Orientation.signs 9 0x76a5659776a5659776a5659776a5659776b9) = box5125_14_gram4_run8 :=
  run_from_eq row5125Orientation.signs 8 1 0x76a5659776a5659776a5659776a5659776b9 box5125_14_gram4_run0_eq (box5125_14_gram4_run8_eq)

private def box5125_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_14_gram4_run8 0 0 10 11 (61421961034397) false).map Grid.toRows)
private def box5125_14_gram4_left : Option (Grid 12) := box5125_14_gram4_leftRows.map Grid.ofRows
private theorem box5125_14_gram4_left_eq : splitChild? row5125Orientation.signs box5125_14_gram4_run8 0 0 10 11 (61421961034397) false = box5125_14_gram4_left := by decide +kernel

private def box5125_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_14_gram4_run8 0 0 10 11 (61421961034397) true).map Grid.toRows)
private def box5125_14_gram4_right : Option (Grid 12) := box5125_14_gram4_rightRows.map Grid.ofRows
private theorem box5125_14_gram4_right_eq : splitChild? row5125Orientation.signs box5125_14_gram4_run8 0 0 10 11 (61421961034397) true = box5125_14_gram4_right := by decide +kernel

private def box5125_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram4_left.bind (run row5125Orientation.signs 2 0x76b9b7a9))).map Grid.toRows)
private def box5125_14_gram5_run0 : Option (Grid 12) := box5125_14_gram5_run0Rows.map Grid.ofRows
private theorem box5125_14_gram5_run0_eq : (box5125_14_gram4_left.bind (run row5125Orientation.signs 2 0x76b9b7a9)) = box5125_14_gram5_run0 := by decide +kernel

private theorem box5125_14_gram5_run : box5125_14_gram4_left.bind (run row5125Orientation.signs 2 0x76b9b7a9) = box5125_14_gram5_run0 :=
  box5125_14_gram5_run0_eq

def box5125_14_gram5 : Tree 12 := .close 2 0x76b9b7a9
private theorem box5125_14_gram5_checked : box5125_14_gram5.checkToFrom row5125Orientation.signs (fun _ => false) box5125_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box5125_14_gram5_run (by decide +kernel)

private def box5125_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram4_right.bind (run row5125Orientation.signs 8 0x406240314321427064b943b993b74296b376407696a576a5a675b36565737063607276b974b964b9b7a9b4a9))).map Grid.toRows)
private def box5125_14_gram6_run0 : Option (Grid 12) := box5125_14_gram6_run0Rows.map Grid.ofRows
private theorem box5125_14_gram6_run0_eq : (box5125_14_gram4_right.bind (run row5125Orientation.signs 8 0x406240314321427064b943b993b74296b376407696a576a5a675b36565737063607276b974b964b9b7a9b4a9)) = box5125_14_gram6_run0 := by decide +kernel

private def box5125_14_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram6_run0.bind (run row5125Orientation.signs 8 0x406240314321427064b943b993b74296b376407696a576a5a675b365))).map Grid.toRows)
private def box5125_14_gram6_run8 : Option (Grid 12) := box5125_14_gram6_run8Rows.map Grid.ofRows
private theorem box5125_14_gram6_run8_eq : (box5125_14_gram6_run0.bind (run row5125Orientation.signs 8 0x406240314321427064b943b993b74296b376407696a576a5a675b365)) = box5125_14_gram6_run8 := by decide +kernel

private def box5125_14_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram6_run8.bind (run row5125Orientation.signs 6 0x406240314321427064b943b9))).map Grid.toRows)
private def box5125_14_gram6_run16 : Option (Grid 12) := box5125_14_gram6_run16Rows.map Grid.ofRows
private theorem box5125_14_gram6_run16_eq : (box5125_14_gram6_run8.bind (run row5125Orientation.signs 6 0x406240314321427064b943b9)) = box5125_14_gram6_run16 := by decide +kernel

private theorem box5125_14_gram6_run : box5125_14_gram4_right.bind (run row5125Orientation.signs 22 0x406240314321427064b943b993b74296b376407696a576a5a675b36565737063607276b974b964b9b7a9b4a9) = box5125_14_gram6_run16 :=
  run_from_eq row5125Orientation.signs 8 14 0x406240314321427064b943b993b74296b376407696a576a5a675b36565737063607276b974b964b9b7a9b4a9 box5125_14_gram6_run0_eq (run_from_eq row5125Orientation.signs 8 6 0x406240314321427064b943b993b74296b376407696a576a5a675b365 box5125_14_gram6_run8_eq (box5125_14_gram6_run16_eq))

def box5125_14_gram6 : Tree 12 := .close 22 0x406240314321427064b943b993b74296b376407696a576a5a675b36565737063607276b974b964b9b7a9b4a9
private theorem box5125_14_gram6_checked : box5125_14_gram6.checkToFrom row5125Orientation.signs (fun _ => false) box5125_14_gram4_right = true :=
  Tree.checkToFrom_close_eq box5125_14_gram6_run (by decide +kernel)

def box5125_14_gram4 : Tree 12 := .split 9 0x76a5659776a5659776a5659776a5659776b9 10 11 (61421961034397) box5125_14_gram5 box5125_14_gram6
private theorem box5125_14_gram4_checked : box5125_14_gram4.checkToFrom row5125Orientation.signs (fun _ => false) box5125_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box5125_14_gram4_run box5125_14_gram4_left_eq box5125_14_gram4_right_eq box5125_14_gram5_checked box5125_14_gram6_checked

def box5125_14_gram2 : Tree 12 := .split 2 0xb7a5b5a9 6 9 (-164191656871557) box5125_14_gram3 box5125_14_gram4
private theorem box5125_14_gram2_checked : box5125_14_gram2.checkToFrom row5125Orientation.signs (fun _ => false) box5125_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box5125_14_gram2_run box5125_14_gram2_left_eq box5125_14_gram2_right_eq box5125_14_gram3_checked box5125_14_gram4_checked

private def box5125_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram1_right.bind (run row5125Orientation.signs 8 0x104343724072324142702130431040723241429574a954a9a4b854b7ba75b7a9b4a9))).map Grid.toRows)
private def box5125_14_gram7_run0 : Option (Grid 12) := box5125_14_gram7_run0Rows.map Grid.ofRows
private theorem box5125_14_gram7_run0_eq : (box5125_14_gram1_right.bind (run row5125Orientation.signs 8 0x104343724072324142702130431040723241429574a954a9a4b854b7ba75b7a9b4a9)) = box5125_14_gram7_run0 := by decide +kernel

private def box5125_14_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram7_run0.bind (run row5125Orientation.signs 8 0x104343724072324142702130431040723241))).map Grid.toRows)
private def box5125_14_gram7_run8 : Option (Grid 12) := box5125_14_gram7_run8Rows.map Grid.ofRows
private theorem box5125_14_gram7_run8_eq : (box5125_14_gram7_run0.bind (run row5125Orientation.signs 8 0x104343724072324142702130431040723241)) = box5125_14_gram7_run8 := by decide +kernel

private def box5125_14_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram7_run8.bind (run row5125Orientation.signs 1 0x1043))).map Grid.toRows)
private def box5125_14_gram7_run16 : Option (Grid 12) := box5125_14_gram7_run16Rows.map Grid.ofRows
private theorem box5125_14_gram7_run16_eq : (box5125_14_gram7_run8.bind (run row5125Orientation.signs 1 0x1043)) = box5125_14_gram7_run16 := by decide +kernel

private theorem box5125_14_gram7_run : box5125_14_gram1_right.bind (run row5125Orientation.signs 17 0x104343724072324142702130431040723241429574a954a9a4b854b7ba75b7a9b4a9) = box5125_14_gram7_run16 :=
  run_from_eq row5125Orientation.signs 8 9 0x104343724072324142702130431040723241429574a954a9a4b854b7ba75b7a9b4a9 box5125_14_gram7_run0_eq (run_from_eq row5125Orientation.signs 8 1 0x104343724072324142702130431040723241 box5125_14_gram7_run8_eq (box5125_14_gram7_run16_eq))

def box5125_14_gram7 : Tree 12 := .close 17 0x104343724072324142702130431040723241429574a954a9a4b854b7ba75b7a9b4a9
private theorem box5125_14_gram7_checked : box5125_14_gram7.checkToFrom row5125Orientation.signs (fun _ => false) box5125_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box5125_14_gram7_run (by decide +kernel)

def box5125_14_gram1 : Tree 12 := .split 21 0x42102130321032612130321032612130321032612130321032612130321064a9a6959365326121303210 10 11 (94065559810084) box5125_14_gram2 box5125_14_gram7
private theorem box5125_14_gram1_checked : box5125_14_gram1.checkToFrom row5125Orientation.signs (fun _ => false) box5125_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box5125_14_gram1_run box5125_14_gram1_left_eq box5125_14_gram1_right_eq box5125_14_gram2_checked box5125_14_gram7_checked

private def box5125_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram0_right.bind (run row5125Orientation.signs 8 0x603221304210321021303210326121303210326121303210326121303210326121303210))).map Grid.toRows)
private def box5125_14_gram8_run0 : Option (Grid 12) := box5125_14_gram8_run0Rows.map Grid.ofRows
private theorem box5125_14_gram8_run0_eq : (box5125_14_gram0_right.bind (run row5125Orientation.signs 8 0x603221304210321021303210326121303210326121303210326121303210326121303210)) = box5125_14_gram8_run0 := by decide +kernel

private def box5125_14_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram8_run0.bind (run row5125Orientation.signs 8 0x6032213042103210213032103261213032103261))).map Grid.toRows)
private def box5125_14_gram8_run8 : Option (Grid 12) := box5125_14_gram8_run8Rows.map Grid.ofRows
private theorem box5125_14_gram8_run8_eq : (box5125_14_gram8_run0.bind (run row5125Orientation.signs 8 0x6032213042103210213032103261213032103261)) = box5125_14_gram8_run8 := by decide +kernel

private def box5125_14_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram8_run8.bind (run row5125Orientation.signs 2 0x60322130))).map Grid.toRows)
private def box5125_14_gram8_run16 : Option (Grid 12) := box5125_14_gram8_run16Rows.map Grid.ofRows
private theorem box5125_14_gram8_run16_eq : (box5125_14_gram8_run8.bind (run row5125Orientation.signs 2 0x60322130)) = box5125_14_gram8_run16 := by decide +kernel

private theorem box5125_14_gram8_run : box5125_14_gram0_right.bind (run row5125Orientation.signs 18 0x603221304210321021303210326121303210326121303210326121303210326121303210) = box5125_14_gram8_run16 :=
  run_from_eq row5125Orientation.signs 8 10 0x603221304210321021303210326121303210326121303210326121303210326121303210 box5125_14_gram8_run0_eq (run_from_eq row5125Orientation.signs 8 2 0x6032213042103210213032103261213032103261 box5125_14_gram8_run8_eq (box5125_14_gram8_run16_eq))

private def box5125_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_14_gram8_run16 0 0 10 11 (94065559810084) false).map Grid.toRows)
private def box5125_14_gram8_left : Option (Grid 12) := box5125_14_gram8_leftRows.map Grid.ofRows
private theorem box5125_14_gram8_left_eq : splitChild? row5125Orientation.signs box5125_14_gram8_run16 0 0 10 11 (94065559810084) false = box5125_14_gram8_left := by decide +kernel

private def box5125_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_14_gram8_run16 0 0 10 11 (94065559810084) true).map Grid.toRows)
private def box5125_14_gram8_right : Option (Grid 12) := box5125_14_gram8_rightRows.map Grid.ofRows
private theorem box5125_14_gram8_right_eq : splitChild? row5125Orientation.signs box5125_14_gram8_run16 0 0 10 11 (94065559810084) true = box5125_14_gram8_right := by decide +kernel

private def box5125_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram8_left.bind (run row5125Orientation.signs 3 0x82b5b7a5b5a9))).map Grid.toRows)
private def box5125_14_gram9_run0 : Option (Grid 12) := box5125_14_gram9_run0Rows.map Grid.ofRows
private theorem box5125_14_gram9_run0_eq : (box5125_14_gram8_left.bind (run row5125Orientation.signs 3 0x82b5b7a5b5a9)) = box5125_14_gram9_run0 := by decide +kernel

private theorem box5125_14_gram9_run : box5125_14_gram8_left.bind (run row5125Orientation.signs 3 0x82b5b7a5b5a9) = box5125_14_gram9_run0 :=
  box5125_14_gram9_run0_eq

private def box5125_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_14_gram9_run0 0 0 6 9 (-73916127129659) false).map Grid.toRows)
private def box5125_14_gram9_left : Option (Grid 12) := box5125_14_gram9_leftRows.map Grid.ofRows
private theorem box5125_14_gram9_left_eq : splitChild? row5125Orientation.signs box5125_14_gram9_run0 0 0 6 9 (-73916127129659) false = box5125_14_gram9_left := by decide +kernel

private def box5125_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_14_gram9_run0 0 0 6 9 (-73916127129659) true).map Grid.toRows)
private def box5125_14_gram9_right : Option (Grid 12) := box5125_14_gram9_rightRows.map Grid.ofRows
private theorem box5125_14_gram9_right_eq : splitChild? row5125Orientation.signs box5125_14_gram9_run0 0 0 6 9 (-73916127129659) true = box5125_14_gram9_right := by decide +kernel

private def box5125_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram9_left.bind (run row5125Orientation.signs 1 0xa695))).map Grid.toRows)
private def box5125_14_gram10_run0 : Option (Grid 12) := box5125_14_gram10_run0Rows.map Grid.ofRows
private theorem box5125_14_gram10_run0_eq : (box5125_14_gram9_left.bind (run row5125Orientation.signs 1 0xa695)) = box5125_14_gram10_run0 := by decide +kernel

private theorem box5125_14_gram10_run : box5125_14_gram9_left.bind (run row5125Orientation.signs 1 0xa695) = box5125_14_gram10_run0 :=
  box5125_14_gram10_run0_eq

private def box5125_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_14_gram10_run0 0 0 10 11 (61421961034397) false).map Grid.toRows)
private def box5125_14_gram10_left : Option (Grid 12) := box5125_14_gram10_leftRows.map Grid.ofRows
private theorem box5125_14_gram10_left_eq : splitChild? row5125Orientation.signs box5125_14_gram10_run0 0 0 10 11 (61421961034397) false = box5125_14_gram10_left := by decide +kernel

private def box5125_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_14_gram10_run0 0 0 10 11 (61421961034397) true).map Grid.toRows)
private def box5125_14_gram10_right : Option (Grid 12) := box5125_14_gram10_rightRows.map Grid.ofRows
private theorem box5125_14_gram10_right_eq : splitChild? row5125Orientation.signs box5125_14_gram10_run0 0 0 10 11 (61421961034397) true = box5125_14_gram10_right := by decide +kernel

private def box5125_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram10_left.bind (run row5125Orientation.signs 8 0x706393a7a39676a592a5b365a265a164647365a993a7a396a196917496baa6b9a4b974b964b993b7a697b48776b9b7a9))).map Grid.toRows)
private def box5125_14_gram11_run0 : Option (Grid 12) := box5125_14_gram11_run0Rows.map Grid.ofRows
private theorem box5125_14_gram11_run0_eq : (box5125_14_gram10_left.bind (run row5125Orientation.signs 8 0x706393a7a39676a592a5b365a265a164647365a993a7a396a196917496baa6b9a4b974b964b993b7a697b48776b9b7a9)) = box5125_14_gram11_run0 := by decide +kernel

private def box5125_14_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram11_run0.bind (run row5125Orientation.signs 8 0x706393a7a39676a592a5b365a265a164647365a993a7a396a196917496baa6b9))).map Grid.toRows)
private def box5125_14_gram11_run8 : Option (Grid 12) := box5125_14_gram11_run8Rows.map Grid.ofRows
private theorem box5125_14_gram11_run8_eq : (box5125_14_gram11_run0.bind (run row5125Orientation.signs 8 0x706393a7a39676a592a5b365a265a164647365a993a7a396a196917496baa6b9)) = box5125_14_gram11_run8 := by decide +kernel

private def box5125_14_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram11_run8.bind (run row5125Orientation.signs 8 0x706393a7a39676a592a5b365a265a164))).map Grid.toRows)
private def box5125_14_gram11_run16 : Option (Grid 12) := box5125_14_gram11_run16Rows.map Grid.ofRows
private theorem box5125_14_gram11_run16_eq : (box5125_14_gram11_run8.bind (run row5125Orientation.signs 8 0x706393a7a39676a592a5b365a265a164)) = box5125_14_gram11_run16 := by decide +kernel

private theorem box5125_14_gram11_run : box5125_14_gram10_left.bind (run row5125Orientation.signs 24 0x706393a7a39676a592a5b365a265a164647365a993a7a396a196917496baa6b9a4b974b964b993b7a697b48776b9b7a9) = box5125_14_gram11_run16 :=
  run_from_eq row5125Orientation.signs 8 16 0x706393a7a39676a592a5b365a265a164647365a993a7a396a196917496baa6b9a4b974b964b993b7a697b48776b9b7a9 box5125_14_gram11_run0_eq (run_from_eq row5125Orientation.signs 8 8 0x706393a7a39676a592a5b365a265a164647365a993a7a396a196917496baa6b9 box5125_14_gram11_run8_eq (box5125_14_gram11_run16_eq))

private def box5125_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_14_gram11_run16 0 0 6 9 (-94106252221222) false).map Grid.toRows)
private def box5125_14_gram11_left : Option (Grid 12) := box5125_14_gram11_leftRows.map Grid.ofRows
private theorem box5125_14_gram11_left_eq : splitChild? row5125Orientation.signs box5125_14_gram11_run16 0 0 6 9 (-94106252221222) false = box5125_14_gram11_left := by decide +kernel

private def box5125_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_14_gram11_run16 0 0 6 9 (-94106252221222) true).map Grid.toRows)
private def box5125_14_gram11_right : Option (Grid 12) := box5125_14_gram11_rightRows.map Grid.ofRows
private theorem box5125_14_gram11_right_eq : splitChild? row5125Orientation.signs box5125_14_gram11_run16 0 0 6 9 (-94106252221222) true = box5125_14_gram11_right := by decide +kernel

private def box5125_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram11_left.bind (run row5125Orientation.signs 8 0xa064a043a3724072a0626032a4613241a0314031a6b964b943b993a7a496b396a3964296a695))).map Grid.toRows)
private def box5125_14_gram12_run0 : Option (Grid 12) := box5125_14_gram12_run0Rows.map Grid.ofRows
private theorem box5125_14_gram12_run0_eq : (box5125_14_gram11_left.bind (run row5125Orientation.signs 8 0xa064a043a3724072a0626032a4613241a0314031a6b964b943b993a7a496b396a3964296a695)) = box5125_14_gram12_run0 := by decide +kernel

private def box5125_14_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram12_run0.bind (run row5125Orientation.signs 8 0xa064a043a3724072a0626032a4613241a0314031a6b9))).map Grid.toRows)
private def box5125_14_gram12_run8 : Option (Grid 12) := box5125_14_gram12_run8Rows.map Grid.ofRows
private theorem box5125_14_gram12_run8_eq : (box5125_14_gram12_run0.bind (run row5125Orientation.signs 8 0xa064a043a3724072a0626032a4613241a0314031a6b9)) = box5125_14_gram12_run8 := by decide +kernel

private def box5125_14_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram12_run8.bind (run row5125Orientation.signs 3 0xa064a043a372))).map Grid.toRows)
private def box5125_14_gram12_run16 : Option (Grid 12) := box5125_14_gram12_run16Rows.map Grid.ofRows
private theorem box5125_14_gram12_run16_eq : (box5125_14_gram12_run8.bind (run row5125Orientation.signs 3 0xa064a043a372)) = box5125_14_gram12_run16 := by decide +kernel

private theorem box5125_14_gram12_run : box5125_14_gram11_left.bind (run row5125Orientation.signs 19 0xa064a043a3724072a0626032a4613241a0314031a6b964b943b993a7a496b396a3964296a695) = box5125_14_gram12_run16 :=
  run_from_eq row5125Orientation.signs 8 11 0xa064a043a3724072a0626032a4613241a0314031a6b964b943b993a7a496b396a3964296a695 box5125_14_gram12_run0_eq (run_from_eq row5125Orientation.signs 8 3 0xa064a043a3724072a0626032a4613241a0314031a6b9 box5125_14_gram12_run8_eq (box5125_14_gram12_run16_eq))

def box5125_14_gram12 : Tree 12 := .close 19 0xa064a043a3724072a0626032a4613241a0314031a6b964b943b993a7a496b396a3964296a695
private theorem box5125_14_gram12_checked : box5125_14_gram12.checkToFrom row5125Orientation.signs (fun _ => false) box5125_14_gram11_left = true :=
  Tree.checkToFrom_close_eq box5125_14_gram12_run (by decide +kernel)

private def box5125_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram11_right.bind (run row5125Orientation.signs 8 0x64214270642042104296403164b943b993a7b396a396))).map Grid.toRows)
private def box5125_14_gram13_run0 : Option (Grid 12) := box5125_14_gram13_run0Rows.map Grid.ofRows
private theorem box5125_14_gram13_run0_eq : (box5125_14_gram11_right.bind (run row5125Orientation.signs 8 0x64214270642042104296403164b943b993a7b396a396)) = box5125_14_gram13_run0 := by decide +kernel

private def box5125_14_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram13_run0.bind (run row5125Orientation.signs 3 0x642142706420))).map Grid.toRows)
private def box5125_14_gram13_run8 : Option (Grid 12) := box5125_14_gram13_run8Rows.map Grid.ofRows
private theorem box5125_14_gram13_run8_eq : (box5125_14_gram13_run0.bind (run row5125Orientation.signs 3 0x642142706420)) = box5125_14_gram13_run8 := by decide +kernel

private theorem box5125_14_gram13_run : box5125_14_gram11_right.bind (run row5125Orientation.signs 11 0x64214270642042104296403164b943b993a7b396a396) = box5125_14_gram13_run8 :=
  run_from_eq row5125Orientation.signs 8 3 0x64214270642042104296403164b943b993a7b396a396 box5125_14_gram13_run0_eq (box5125_14_gram13_run8_eq)

def box5125_14_gram13 : Tree 12 := .close 11 0x64214270642042104296403164b943b993a7b396a396
private theorem box5125_14_gram13_checked : box5125_14_gram13.checkToFrom row5125Orientation.signs (fun _ => false) box5125_14_gram11_right = true :=
  Tree.checkToFrom_close_eq box5125_14_gram13_run (by decide +kernel)

def box5125_14_gram11 : Tree 12 := .split 24 0x706393a7a39676a592a5b365a265a164647365a993a7a396a196917496baa6b9a4b974b964b993b7a697b48776b9b7a9 6 9 (-94106252221222) box5125_14_gram12 box5125_14_gram13
private theorem box5125_14_gram11_checked : box5125_14_gram11.checkToFrom row5125Orientation.signs (fun _ => false) box5125_14_gram10_left = true :=
  Tree.checkToFrom_split_eq box5125_14_gram11_run box5125_14_gram11_left_eq box5125_14_gram11_right_eq box5125_14_gram12_checked box5125_14_gram13_checked

private def box5125_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram10_right.bind (run row5125Orientation.signs 8 0xa4b8a697a2b592b5917485ba76b9b7a9b5a9b4a9))).map Grid.toRows)
private def box5125_14_gram14_run0 : Option (Grid 12) := box5125_14_gram14_run0Rows.map Grid.ofRows
private theorem box5125_14_gram14_run0_eq : (box5125_14_gram10_right.bind (run row5125Orientation.signs 8 0xa4b8a697a2b592b5917485ba76b9b7a9b5a9b4a9)) = box5125_14_gram14_run0 := by decide +kernel

private def box5125_14_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram14_run0.bind (run row5125Orientation.signs 2 0xa4b8a697))).map Grid.toRows)
private def box5125_14_gram14_run8 : Option (Grid 12) := box5125_14_gram14_run8Rows.map Grid.ofRows
private theorem box5125_14_gram14_run8_eq : (box5125_14_gram14_run0.bind (run row5125Orientation.signs 2 0xa4b8a697)) = box5125_14_gram14_run8 := by decide +kernel

private theorem box5125_14_gram14_run : box5125_14_gram10_right.bind (run row5125Orientation.signs 10 0xa4b8a697a2b592b5917485ba76b9b7a9b5a9b4a9) = box5125_14_gram14_run8 :=
  run_from_eq row5125Orientation.signs 8 2 0xa4b8a697a2b592b5917485ba76b9b7a9b5a9b4a9 box5125_14_gram14_run0_eq (box5125_14_gram14_run8_eq)

private def box5125_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_14_gram14_run8 0 0 6 9 (-96485009565134) false).map Grid.toRows)
private def box5125_14_gram14_left : Option (Grid 12) := box5125_14_gram14_leftRows.map Grid.ofRows
private theorem box5125_14_gram14_left_eq : splitChild? row5125Orientation.signs box5125_14_gram14_run8 0 0 6 9 (-96485009565134) false = box5125_14_gram14_left := by decide +kernel

private def box5125_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_14_gram14_run8 0 0 6 9 (-96485009565134) true).map Grid.toRows)
private def box5125_14_gram14_right : Option (Grid 12) := box5125_14_gram14_rightRows.map Grid.ofRows
private theorem box5125_14_gram14_right_eq : splitChild? row5125Orientation.signs box5125_14_gram14_run8 0 0 6 9 (-96485009565134) true = box5125_14_gram14_right := by decide +kernel

private def box5125_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram14_left.bind (run row5125Orientation.signs 8 0x82b5b0638041b396816593a751a6a39686b5b365b265a164a192407265a993a7a3964296937692a5a2657063a6b976b964b976a965a964a95196a695))).map Grid.toRows)
private def box5125_14_gram15_run0 : Option (Grid 12) := box5125_14_gram15_run0Rows.map Grid.ofRows
private theorem box5125_14_gram15_run0_eq : (box5125_14_gram14_left.bind (run row5125Orientation.signs 8 0x82b5b0638041b396816593a751a6a39686b5b365b265a164a192407265a993a7a3964296937692a5a2657063a6b976b964b976a965a964a95196a695)) = box5125_14_gram15_run0 := by decide +kernel

private def box5125_14_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram15_run0.bind (run row5125Orientation.signs 8 0x82b5b0638041b396816593a751a6a39686b5b365b265a164a192407265a993a7a3964296937692a5a2657063))).map Grid.toRows)
private def box5125_14_gram15_run8 : Option (Grid 12) := box5125_14_gram15_run8Rows.map Grid.ofRows
private theorem box5125_14_gram15_run8_eq : (box5125_14_gram15_run0.bind (run row5125Orientation.signs 8 0x82b5b0638041b396816593a751a6a39686b5b365b265a164a192407265a993a7a3964296937692a5a2657063)) = box5125_14_gram15_run8 := by decide +kernel

private def box5125_14_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram15_run8.bind (run row5125Orientation.signs 8 0x82b5b0638041b396816593a751a6a39686b5b365b265a164a1924072))).map Grid.toRows)
private def box5125_14_gram15_run16 : Option (Grid 12) := box5125_14_gram15_run16Rows.map Grid.ofRows
private theorem box5125_14_gram15_run16_eq : (box5125_14_gram15_run8.bind (run row5125Orientation.signs 8 0x82b5b0638041b396816593a751a6a39686b5b365b265a164a1924072)) = box5125_14_gram15_run16 := by decide +kernel

private def box5125_14_gram15_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram15_run16.bind (run row5125Orientation.signs 6 0x82b5b0638041b396816593a7))).map Grid.toRows)
private def box5125_14_gram15_run24 : Option (Grid 12) := box5125_14_gram15_run24Rows.map Grid.ofRows
private theorem box5125_14_gram15_run24_eq : (box5125_14_gram15_run16.bind (run row5125Orientation.signs 6 0x82b5b0638041b396816593a7)) = box5125_14_gram15_run24 := by decide +kernel

private theorem box5125_14_gram15_run : box5125_14_gram14_left.bind (run row5125Orientation.signs 30 0x82b5b0638041b396816593a751a6a39686b5b365b265a164a192407265a993a7a3964296937692a5a2657063a6b976b964b976a965a964a95196a695) = box5125_14_gram15_run24 :=
  run_from_eq row5125Orientation.signs 8 22 0x82b5b0638041b396816593a751a6a39686b5b365b265a164a192407265a993a7a3964296937692a5a2657063a6b976b964b976a965a964a95196a695 box5125_14_gram15_run0_eq (run_from_eq row5125Orientation.signs 8 14 0x82b5b0638041b396816593a751a6a39686b5b365b265a164a192407265a993a7a3964296937692a5a2657063 box5125_14_gram15_run8_eq (run_from_eq row5125Orientation.signs 8 6 0x82b5b0638041b396816593a751a6a39686b5b365b265a164a1924072 box5125_14_gram15_run16_eq (box5125_14_gram15_run24_eq)))

private def box5125_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_14_gram15_run24 0 0 10 11 (77743760422240) false).map Grid.toRows)
private def box5125_14_gram15_left : Option (Grid 12) := box5125_14_gram15_leftRows.map Grid.ofRows
private theorem box5125_14_gram15_left_eq : splitChild? row5125Orientation.signs box5125_14_gram15_run24 0 0 10 11 (77743760422240) false = box5125_14_gram15_left := by decide +kernel

private def box5125_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_14_gram15_run24 0 0 10 11 (77743760422240) true).map Grid.toRows)
private def box5125_14_gram15_right : Option (Grid 12) := box5125_14_gram15_rightRows.map Grid.ofRows
private theorem box5125_14_gram15_right_eq : splitChild? row5125Orientation.signs box5125_14_gram15_run24 0 0 10 11 (77743760422240) true = box5125_14_gram15_right := by decide +kernel

private def box5125_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram15_left.bind (run row5125Orientation.signs 8 0x4321427042ba74b943b9b4a993a74087a396b376a26580747063807280628271a46187ba96ba86baa6b976b974b9b7a9))).map Grid.toRows)
private def box5125_14_gram16_run0 : Option (Grid 12) := box5125_14_gram16_run0Rows.map Grid.ofRows
private theorem box5125_14_gram16_run0_eq : (box5125_14_gram15_left.bind (run row5125Orientation.signs 8 0x4321427042ba74b943b9b4a993a74087a396b376a26580747063807280628271a46187ba96ba86baa6b976b974b9b7a9)) = box5125_14_gram16_run0 := by decide +kernel

private def box5125_14_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram16_run0.bind (run row5125Orientation.signs 8 0x4321427042ba74b943b9b4a993a74087a396b376a26580747063807280628271))).map Grid.toRows)
private def box5125_14_gram16_run8 : Option (Grid 12) := box5125_14_gram16_run8Rows.map Grid.ofRows
private theorem box5125_14_gram16_run8_eq : (box5125_14_gram16_run0.bind (run row5125Orientation.signs 8 0x4321427042ba74b943b9b4a993a74087a396b376a26580747063807280628271)) = box5125_14_gram16_run8 := by decide +kernel

private def box5125_14_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram16_run8.bind (run row5125Orientation.signs 8 0x4321427042ba74b943b9b4a993a74087))).map Grid.toRows)
private def box5125_14_gram16_run16 : Option (Grid 12) := box5125_14_gram16_run16Rows.map Grid.ofRows
private theorem box5125_14_gram16_run16_eq : (box5125_14_gram16_run8.bind (run row5125Orientation.signs 8 0x4321427042ba74b943b9b4a993a74087)) = box5125_14_gram16_run16 := by decide +kernel

private theorem box5125_14_gram16_run : box5125_14_gram15_left.bind (run row5125Orientation.signs 24 0x4321427042ba74b943b9b4a993a74087a396b376a26580747063807280628271a46187ba96ba86baa6b976b974b9b7a9) = box5125_14_gram16_run16 :=
  run_from_eq row5125Orientation.signs 8 16 0x4321427042ba74b943b9b4a993a74087a396b376a26580747063807280628271a46187ba96ba86baa6b976b974b9b7a9 box5125_14_gram16_run0_eq (run_from_eq row5125Orientation.signs 8 8 0x4321427042ba74b943b9b4a993a74087a396b376a26580747063807280628271 box5125_14_gram16_run8_eq (box5125_14_gram16_run16_eq))

def box5125_14_gram16 : Tree 12 := .close 24 0x4321427042ba74b943b9b4a993a74087a396b376a26580747063807280628271a46187ba96ba86baa6b976b974b9b7a9
private theorem box5125_14_gram16_checked : box5125_14_gram16.checkToFrom row5125Orientation.signs (fun _ => false) box5125_14_gram15_left = true :=
  Tree.checkToFrom_close_eq box5125_14_gram16_run (by decide +kernel)

private def box5125_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram15_right.bind (run row5125Orientation.signs 8 0x642142706430431074b964b943b9b4a9a4b893b742b740b7b07274b9b7a9b4a9a4b8))).map Grid.toRows)
private def box5125_14_gram17_run0 : Option (Grid 12) := box5125_14_gram17_run0Rows.map Grid.ofRows
private theorem box5125_14_gram17_run0_eq : (box5125_14_gram15_right.bind (run row5125Orientation.signs 8 0x642142706430431074b964b943b9b4a9a4b893b742b740b7b07274b9b7a9b4a9a4b8)) = box5125_14_gram17_run0 := by decide +kernel

private def box5125_14_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram17_run0.bind (run row5125Orientation.signs 8 0x642142706430431074b964b943b9b4a9a4b8))).map Grid.toRows)
private def box5125_14_gram17_run8 : Option (Grid 12) := box5125_14_gram17_run8Rows.map Grid.ofRows
private theorem box5125_14_gram17_run8_eq : (box5125_14_gram17_run0.bind (run row5125Orientation.signs 8 0x642142706430431074b964b943b9b4a9a4b8)) = box5125_14_gram17_run8 := by decide +kernel

private def box5125_14_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram17_run8.bind (run row5125Orientation.signs 1 0x6421))).map Grid.toRows)
private def box5125_14_gram17_run16 : Option (Grid 12) := box5125_14_gram17_run16Rows.map Grid.ofRows
private theorem box5125_14_gram17_run16_eq : (box5125_14_gram17_run8.bind (run row5125Orientation.signs 1 0x6421)) = box5125_14_gram17_run16 := by decide +kernel

private theorem box5125_14_gram17_run : box5125_14_gram15_right.bind (run row5125Orientation.signs 17 0x642142706430431074b964b943b9b4a9a4b893b742b740b7b07274b9b7a9b4a9a4b8) = box5125_14_gram17_run16 :=
  run_from_eq row5125Orientation.signs 8 9 0x642142706430431074b964b943b9b4a9a4b893b742b740b7b07274b9b7a9b4a9a4b8 box5125_14_gram17_run0_eq (run_from_eq row5125Orientation.signs 8 1 0x642142706430431074b964b943b9b4a9a4b8 box5125_14_gram17_run8_eq (box5125_14_gram17_run16_eq))

def box5125_14_gram17 : Tree 12 := .close 17 0x642142706430431074b964b943b9b4a9a4b893b742b740b7b07274b9b7a9b4a9a4b8
private theorem box5125_14_gram17_checked : box5125_14_gram17.checkToFrom row5125Orientation.signs (fun _ => false) box5125_14_gram15_right = true :=
  Tree.checkToFrom_close_eq box5125_14_gram17_run (by decide +kernel)

def box5125_14_gram15 : Tree 12 := .split 30 0x82b5b0638041b396816593a751a6a39686b5b365b265a164a192407265a993a7a3964296937692a5a2657063a6b976b964b976a965a964a95196a695 10 11 (77743760422240) box5125_14_gram16 box5125_14_gram17
private theorem box5125_14_gram15_checked : box5125_14_gram15.checkToFrom row5125Orientation.signs (fun _ => false) box5125_14_gram14_left = true :=
  Tree.checkToFrom_split_eq box5125_14_gram15_run box5125_14_gram15_left_eq box5125_14_gram15_right_eq box5125_14_gram16_checked box5125_14_gram17_checked

private def box5125_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram14_right.bind (run row5125Orientation.signs 8 0x403171434371b1a9a1967163a6b976b9))).map Grid.toRows)
private def box5125_14_gram18_run0 : Option (Grid 12) := box5125_14_gram18_run0Rows.map Grid.ofRows
private theorem box5125_14_gram18_run0_eq : (box5125_14_gram14_right.bind (run row5125Orientation.signs 8 0x403171434371b1a9a1967163a6b976b9)) = box5125_14_gram18_run0 := by decide +kernel

private theorem box5125_14_gram18_run : box5125_14_gram14_right.bind (run row5125Orientation.signs 8 0x403171434371b1a9a1967163a6b976b9) = box5125_14_gram18_run0 :=
  box5125_14_gram18_run0_eq

private def box5125_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_14_gram18_run0 0 0 10 11 (77743760422240) false).map Grid.toRows)
private def box5125_14_gram18_left : Option (Grid 12) := box5125_14_gram18_leftRows.map Grid.ofRows
private theorem box5125_14_gram18_left_eq : splitChild? row5125Orientation.signs box5125_14_gram18_run0 0 0 10 11 (77743760422240) false = box5125_14_gram18_left := by decide +kernel

private def box5125_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_14_gram18_run0 0 0 10 11 (77743760422240) true).map Grid.toRows)
private def box5125_14_gram18_right : Option (Grid 12) := box5125_14_gram18_rightRows.map Grid.ofRows
private theorem box5125_14_gram18_right_eq : splitChild? row5125Orientation.signs box5125_14_gram18_run0 0 0 10 11 (77743760422240) true = box5125_14_gram18_right := by decide +kernel

private def box5125_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram18_left.bind (run row5125Orientation.signs 8 0x809686948094908480746473906340638072437190417031827087b974b964b971b9b1a8b49893a7a396b196a19686b582b5b26581948094918490638062827198ba65a993b78196b376b17682b59875b2659174706398ba87ba86ba85ba65baa6b976b974b9b7a9b5a9))).map Grid.toRows)
private def box5125_14_gram19_run0 : Option (Grid 12) := box5125_14_gram19_run0Rows.map Grid.ofRows
private theorem box5125_14_gram19_run0_eq : (box5125_14_gram18_left.bind (run row5125Orientation.signs 8 0x809686948094908480746473906340638072437190417031827087b974b964b971b9b1a8b49893a7a396b196a19686b582b5b26581948094918490638062827198ba65a993b78196b376b17682b59875b2659174706398ba87ba86ba85ba65baa6b976b974b9b7a9b5a9)) = box5125_14_gram19_run0 := by decide +kernel

private def box5125_14_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram19_run0.bind (run row5125Orientation.signs 8 0x809686948094908480746473906340638072437190417031827087b974b964b971b9b1a8b49893a7a396b196a19686b582b5b26581948094918490638062827198ba65a993b78196b376b17682b59875b2659174706398ba87ba))).map Grid.toRows)
private def box5125_14_gram19_run8 : Option (Grid 12) := box5125_14_gram19_run8Rows.map Grid.ofRows
private theorem box5125_14_gram19_run8_eq : (box5125_14_gram19_run0.bind (run row5125Orientation.signs 8 0x809686948094908480746473906340638072437190417031827087b974b964b971b9b1a8b49893a7a396b196a19686b582b5b26581948094918490638062827198ba65a993b78196b376b17682b59875b2659174706398ba87ba)) = box5125_14_gram19_run8 := by decide +kernel

private def box5125_14_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram19_run8.bind (run row5125Orientation.signs 8 0x809686948094908480746473906340638072437190417031827087b974b964b971b9b1a8b49893a7a396b196a19686b582b5b26581948094918490638062827198ba65a993b78196b376))).map Grid.toRows)
private def box5125_14_gram19_run16 : Option (Grid 12) := box5125_14_gram19_run16Rows.map Grid.ofRows
private theorem box5125_14_gram19_run16_eq : (box5125_14_gram19_run8.bind (run row5125Orientation.signs 8 0x809686948094908480746473906340638072437190417031827087b974b964b971b9b1a8b49893a7a396b196a19686b582b5b26581948094918490638062827198ba65a993b78196b376)) = box5125_14_gram19_run16 := by decide +kernel

private def box5125_14_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram19_run16.bind (run row5125Orientation.signs 8 0x809686948094908480746473906340638072437190417031827087b974b964b971b9b1a8b49893a7a396b196a19686b582b5b265819480949184))).map Grid.toRows)
private def box5125_14_gram19_run24 : Option (Grid 12) := box5125_14_gram19_run24Rows.map Grid.ofRows
private theorem box5125_14_gram19_run24_eq : (box5125_14_gram19_run16.bind (run row5125Orientation.signs 8 0x809686948094908480746473906340638072437190417031827087b974b964b971b9b1a8b49893a7a396b196a19686b582b5b265819480949184)) = box5125_14_gram19_run24 := by decide +kernel

private def box5125_14_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram19_run24.bind (run row5125Orientation.signs 8 0x809686948094908480746473906340638072437190417031827087b974b964b971b9b1a8b49893a7a396))).map Grid.toRows)
private def box5125_14_gram19_run32 : Option (Grid 12) := box5125_14_gram19_run32Rows.map Grid.ofRows
private theorem box5125_14_gram19_run32_eq : (box5125_14_gram19_run24.bind (run row5125Orientation.signs 8 0x809686948094908480746473906340638072437190417031827087b974b964b971b9b1a8b49893a7a396)) = box5125_14_gram19_run32 := by decide +kernel

private def box5125_14_gram19_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram19_run32.bind (run row5125Orientation.signs 8 0x8096869480949084807464739063406380724371904170318270))).map Grid.toRows)
private def box5125_14_gram19_run40 : Option (Grid 12) := box5125_14_gram19_run40Rows.map Grid.ofRows
private theorem box5125_14_gram19_run40_eq : (box5125_14_gram19_run32.bind (run row5125Orientation.signs 8 0x8096869480949084807464739063406380724371904170318270)) = box5125_14_gram19_run40 := by decide +kernel

private def box5125_14_gram19_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram19_run40.bind (run row5125Orientation.signs 5 0x80968694809490848074))).map Grid.toRows)
private def box5125_14_gram19_run48 : Option (Grid 12) := box5125_14_gram19_run48Rows.map Grid.ofRows
private theorem box5125_14_gram19_run48_eq : (box5125_14_gram19_run40.bind (run row5125Orientation.signs 5 0x80968694809490848074)) = box5125_14_gram19_run48 := by decide +kernel

private theorem box5125_14_gram19_run : box5125_14_gram18_left.bind (run row5125Orientation.signs 53 0x809686948094908480746473906340638072437190417031827087b974b964b971b9b1a8b49893a7a396b196a19686b582b5b26581948094918490638062827198ba65a993b78196b376b17682b59875b2659174706398ba87ba86ba85ba65baa6b976b974b9b7a9b5a9) = box5125_14_gram19_run48 :=
  run_from_eq row5125Orientation.signs 8 45 0x809686948094908480746473906340638072437190417031827087b974b964b971b9b1a8b49893a7a396b196a19686b582b5b26581948094918490638062827198ba65a993b78196b376b17682b59875b2659174706398ba87ba86ba85ba65baa6b976b974b9b7a9b5a9 box5125_14_gram19_run0_eq (run_from_eq row5125Orientation.signs 8 37 0x809686948094908480746473906340638072437190417031827087b974b964b971b9b1a8b49893a7a396b196a19686b582b5b26581948094918490638062827198ba65a993b78196b376b17682b59875b2659174706398ba87ba box5125_14_gram19_run8_eq (run_from_eq row5125Orientation.signs 8 29 0x809686948094908480746473906340638072437190417031827087b974b964b971b9b1a8b49893a7a396b196a19686b582b5b26581948094918490638062827198ba65a993b78196b376 box5125_14_gram19_run16_eq (run_from_eq row5125Orientation.signs 8 21 0x809686948094908480746473906340638072437190417031827087b974b964b971b9b1a8b49893a7a396b196a19686b582b5b265819480949184 box5125_14_gram19_run24_eq (run_from_eq row5125Orientation.signs 8 13 0x809686948094908480746473906340638072437190417031827087b974b964b971b9b1a8b49893a7a396 box5125_14_gram19_run32_eq (run_from_eq row5125Orientation.signs 8 5 0x8096869480949084807464739063406380724371904170318270 box5125_14_gram19_run40_eq (box5125_14_gram19_run48_eq))))))

def box5125_14_gram19 : Tree 12 := .close 53 0x809686948094908480746473906340638072437190417031827087b974b964b971b9b1a8b49893a7a396b196a19686b582b5b26581948094918490638062827198ba65a993b78196b376b17682b59875b2659174706398ba87ba86ba85ba65baa6b976b974b9b7a9b5a9
private theorem box5125_14_gram19_checked : box5125_14_gram19.checkToFrom row5125Orientation.signs (fun _ => false) box5125_14_gram18_left = true :=
  Tree.checkToFrom_close_eq box5125_14_gram19_run (by decide +kernel)

private def box5125_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram18_right.bind (run row5125Orientation.signs 8 0x4261427064306420421074b964b9b4a9a4b84295607440634031431064b9b4a954a9a4b854b7407676b974b964b9b7a9b4a9a4b8))).map Grid.toRows)
private def box5125_14_gram20_run0 : Option (Grid 12) := box5125_14_gram20_run0Rows.map Grid.ofRows
private theorem box5125_14_gram20_run0_eq : (box5125_14_gram18_right.bind (run row5125Orientation.signs 8 0x4261427064306420421074b964b9b4a9a4b84295607440634031431064b9b4a954a9a4b854b7407676b974b964b9b7a9b4a9a4b8)) = box5125_14_gram20_run0 := by decide +kernel

private def box5125_14_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram20_run0.bind (run row5125Orientation.signs 8 0x4261427064306420421074b964b9b4a9a4b84295607440634031431064b9b4a954a9a4b8))).map Grid.toRows)
private def box5125_14_gram20_run8 : Option (Grid 12) := box5125_14_gram20_run8Rows.map Grid.ofRows
private theorem box5125_14_gram20_run8_eq : (box5125_14_gram20_run0.bind (run row5125Orientation.signs 8 0x4261427064306420421074b964b9b4a9a4b84295607440634031431064b9b4a954a9a4b8)) = box5125_14_gram20_run8 := by decide +kernel

private def box5125_14_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram20_run8.bind (run row5125Orientation.signs 8 0x4261427064306420421074b964b9b4a9a4b84295))).map Grid.toRows)
private def box5125_14_gram20_run16 : Option (Grid 12) := box5125_14_gram20_run16Rows.map Grid.ofRows
private theorem box5125_14_gram20_run16_eq : (box5125_14_gram20_run8.bind (run row5125Orientation.signs 8 0x4261427064306420421074b964b9b4a9a4b84295)) = box5125_14_gram20_run16 := by decide +kernel

private def box5125_14_gram20_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram20_run16.bind (run row5125Orientation.signs 2 0x42614270))).map Grid.toRows)
private def box5125_14_gram20_run24 : Option (Grid 12) := box5125_14_gram20_run24Rows.map Grid.ofRows
private theorem box5125_14_gram20_run24_eq : (box5125_14_gram20_run16.bind (run row5125Orientation.signs 2 0x42614270)) = box5125_14_gram20_run24 := by decide +kernel

private theorem box5125_14_gram20_run : box5125_14_gram18_right.bind (run row5125Orientation.signs 26 0x4261427064306420421074b964b9b4a9a4b84295607440634031431064b9b4a954a9a4b854b7407676b974b964b9b7a9b4a9a4b8) = box5125_14_gram20_run24 :=
  run_from_eq row5125Orientation.signs 8 18 0x4261427064306420421074b964b9b4a9a4b84295607440634031431064b9b4a954a9a4b854b7407676b974b964b9b7a9b4a9a4b8 box5125_14_gram20_run0_eq (run_from_eq row5125Orientation.signs 8 10 0x4261427064306420421074b964b9b4a9a4b84295607440634031431064b9b4a954a9a4b8 box5125_14_gram20_run8_eq (run_from_eq row5125Orientation.signs 8 2 0x4261427064306420421074b964b9b4a9a4b84295 box5125_14_gram20_run16_eq (box5125_14_gram20_run24_eq)))

def box5125_14_gram20 : Tree 12 := .close 26 0x4261427064306420421074b964b9b4a9a4b84295607440634031431064b9b4a954a9a4b854b7407676b974b964b9b7a9b4a9a4b8
private theorem box5125_14_gram20_checked : box5125_14_gram20.checkToFrom row5125Orientation.signs (fun _ => false) box5125_14_gram18_right = true :=
  Tree.checkToFrom_close_eq box5125_14_gram20_run (by decide +kernel)

def box5125_14_gram18 : Tree 12 := .split 8 0x403171434371b1a9a1967163a6b976b9 10 11 (77743760422240) box5125_14_gram19 box5125_14_gram20
private theorem box5125_14_gram18_checked : box5125_14_gram18.checkToFrom row5125Orientation.signs (fun _ => false) box5125_14_gram14_right = true :=
  Tree.checkToFrom_split_eq box5125_14_gram18_run box5125_14_gram18_left_eq box5125_14_gram18_right_eq box5125_14_gram19_checked box5125_14_gram20_checked

def box5125_14_gram14 : Tree 12 := .split 10 0xa4b8a697a2b592b5917485ba76b9b7a9b5a9b4a9 6 9 (-96485009565134) box5125_14_gram15 box5125_14_gram18
private theorem box5125_14_gram14_checked : box5125_14_gram14.checkToFrom row5125Orientation.signs (fun _ => false) box5125_14_gram10_right = true :=
  Tree.checkToFrom_split_eq box5125_14_gram14_run box5125_14_gram14_left_eq box5125_14_gram14_right_eq box5125_14_gram15_checked box5125_14_gram18_checked

def box5125_14_gram10 : Tree 12 := .split 1 0xa695 10 11 (61421961034397) box5125_14_gram11 box5125_14_gram14
private theorem box5125_14_gram10_checked : box5125_14_gram10.checkToFrom row5125Orientation.signs (fun _ => false) box5125_14_gram9_left = true :=
  Tree.checkToFrom_split_eq box5125_14_gram10_run box5125_14_gram10_left_eq box5125_14_gram10_right_eq box5125_14_gram11_checked box5125_14_gram14_checked

private def box5125_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram9_right.bind (run row5125Orientation.signs 5 0x7621a196a6b9a6979163))).map Grid.toRows)
private def box5125_14_gram21_run0 : Option (Grid 12) := box5125_14_gram21_run0Rows.map Grid.ofRows
private theorem box5125_14_gram21_run0_eq : (box5125_14_gram9_right.bind (run row5125Orientation.signs 5 0x7621a196a6b9a6979163)) = box5125_14_gram21_run0 := by decide +kernel

private theorem box5125_14_gram21_run : box5125_14_gram9_right.bind (run row5125Orientation.signs 5 0x7621a196a6b9a6979163) = box5125_14_gram21_run0 :=
  box5125_14_gram21_run0_eq

private def box5125_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_14_gram21_run0 0 0 10 11 (61421961034397) false).map Grid.toRows)
private def box5125_14_gram21_left : Option (Grid 12) := box5125_14_gram21_leftRows.map Grid.ofRows
private theorem box5125_14_gram21_left_eq : splitChild? row5125Orientation.signs box5125_14_gram21_run0 0 0 10 11 (61421961034397) false = box5125_14_gram21_left := by decide +kernel

private def box5125_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_14_gram21_run0 0 0 10 11 (61421961034397) true).map Grid.toRows)
private def box5125_14_gram21_right : Option (Grid 12) := box5125_14_gram21_rightRows.map Grid.ofRows
private theorem box5125_14_gram21_right_eq : splitChild? row5125Orientation.signs box5125_14_gram21_run0 0 0 10 11 (61421961034397) true = box5125_14_gram21_right := by decide +kernel

private def box5125_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram21_left.bind (run row5125Orientation.signs 5 0x74b993b7b487b7a9b5a9))).map Grid.toRows)
private def box5125_14_gram22_run0 : Option (Grid 12) := box5125_14_gram22_run0Rows.map Grid.ofRows
private theorem box5125_14_gram22_run0_eq : (box5125_14_gram21_left.bind (run row5125Orientation.signs 5 0x74b993b7b487b7a9b5a9)) = box5125_14_gram22_run0 := by decide +kernel

private theorem box5125_14_gram22_run : box5125_14_gram21_left.bind (run row5125Orientation.signs 5 0x74b993b7b487b7a9b5a9) = box5125_14_gram22_run0 :=
  box5125_14_gram22_run0_eq

private def box5125_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_14_gram22_run0 0 0 6 9 (-51347244694185) false).map Grid.toRows)
private def box5125_14_gram22_left : Option (Grid 12) := box5125_14_gram22_leftRows.map Grid.ofRows
private theorem box5125_14_gram22_left_eq : splitChild? row5125Orientation.signs box5125_14_gram22_run0 0 0 6 9 (-51347244694185) false = box5125_14_gram22_left := by decide +kernel

private def box5125_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_14_gram22_run0 0 0 6 9 (-51347244694185) true).map Grid.toRows)
private def box5125_14_gram22_right : Option (Grid 12) := box5125_14_gram22_rightRows.map Grid.ofRows
private theorem box5125_14_gram22_right_eq : splitChild? row5125Orientation.signs box5125_14_gram22_run0 0 0 6 9 (-51347244694185) true = box5125_14_gram22_right := by decide +kernel

private def box5125_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram22_left.bind (run row5125Orientation.signs 8 0x4210403151a7b176b17371434371b3967143437193a7a396a1967163a6b976b993b7b396))).map Grid.toRows)
private def box5125_14_gram23_run0 : Option (Grid 12) := box5125_14_gram23_run0Rows.map Grid.ofRows
private theorem box5125_14_gram23_run0_eq : (box5125_14_gram22_left.bind (run row5125Orientation.signs 8 0x4210403151a7b176b17371434371b3967143437193a7a396a1967163a6b976b993b7b396)) = box5125_14_gram23_run0 := by decide +kernel

private def box5125_14_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram23_run0.bind (run row5125Orientation.signs 8 0x4210403151a7b176b17371434371b39671434371))).map Grid.toRows)
private def box5125_14_gram23_run8 : Option (Grid 12) := box5125_14_gram23_run8Rows.map Grid.ofRows
private theorem box5125_14_gram23_run8_eq : (box5125_14_gram23_run0.bind (run row5125Orientation.signs 8 0x4210403151a7b176b17371434371b39671434371)) = box5125_14_gram23_run8 := by decide +kernel

private def box5125_14_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram23_run8.bind (run row5125Orientation.signs 2 0x42104031))).map Grid.toRows)
private def box5125_14_gram23_run16 : Option (Grid 12) := box5125_14_gram23_run16Rows.map Grid.ofRows
private theorem box5125_14_gram23_run16_eq : (box5125_14_gram23_run8.bind (run row5125Orientation.signs 2 0x42104031)) = box5125_14_gram23_run16 := by decide +kernel

private theorem box5125_14_gram23_run : box5125_14_gram22_left.bind (run row5125Orientation.signs 18 0x4210403151a7b176b17371434371b3967143437193a7a396a1967163a6b976b993b7b396) = box5125_14_gram23_run16 :=
  run_from_eq row5125Orientation.signs 8 10 0x4210403151a7b176b17371434371b3967143437193a7a396a1967163a6b976b993b7b396 box5125_14_gram23_run0_eq (run_from_eq row5125Orientation.signs 8 2 0x4210403151a7b176b17371434371b39671434371 box5125_14_gram23_run8_eq (box5125_14_gram23_run16_eq))

private def box5125_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_14_gram23_run16 0 0 10 11 (45100161646553) false).map Grid.toRows)
private def box5125_14_gram23_left : Option (Grid 12) := box5125_14_gram23_leftRows.map Grid.ofRows
private theorem box5125_14_gram23_left_eq : splitChild? row5125Orientation.signs box5125_14_gram23_run16 0 0 10 11 (45100161646553) false = box5125_14_gram23_left := by decide +kernel

private def box5125_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_14_gram23_run16 0 0 10 11 (45100161646553) true).map Grid.toRows)
private def box5125_14_gram23_right : Option (Grid 12) := box5125_14_gram23_rightRows.map Grid.ofRows
private theorem box5125_14_gram23_right_eq : splitChild? row5125Orientation.signs box5125_14_gram23_run16 0 0 10 11 (45100161646553) true = box5125_14_gram23_right := by decide +kernel

private def box5125_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram23_left.bind (run row5125Orientation.signs 8 0x8075807470637643604380725062604265b164a16431403143218270427042ba51baa1b6b1a6a2b5b184807470634072a6b1b261b25142ba51baa1b6b1a6a2b582b581b56074706351b2a6b1a461b26151baa1b651b642964076b1846074827151baa4b964b965a9b487a487b1a6a196819686b59875b2658094b1849174817490749063706398ba87ba86ba85ba65baa6b976b974b9b7a9b5a9))).map Grid.toRows)
private def box5125_14_gram24_run0 : Option (Grid 12) := box5125_14_gram24_run0Rows.map Grid.ofRows
private theorem box5125_14_gram24_run0_eq : (box5125_14_gram23_left.bind (run row5125Orientation.signs 8 0x8075807470637643604380725062604265b164a16431403143218270427042ba51baa1b6b1a6a2b5b184807470634072a6b1b261b25142ba51baa1b6b1a6a2b582b581b56074706351b2a6b1a461b26151baa1b651b642964076b1846074827151baa4b964b965a9b487a487b1a6a196819686b59875b2658094b1849174817490749063706398ba87ba86ba85ba65baa6b976b974b9b7a9b5a9)) = box5125_14_gram24_run0 := by decide +kernel

private def box5125_14_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram24_run0.bind (run row5125Orientation.signs 8 0x8075807470637643604380725062604265b164a16431403143218270427042ba51baa1b6b1a6a2b5b184807470634072a6b1b261b25142ba51baa1b6b1a6a2b582b581b56074706351b2a6b1a461b26151baa1b651b642964076b1846074827151baa4b964b965a9b487a487b1a6a196819686b59875b2658094b1849174817490749063706398ba87ba))).map Grid.toRows)
private def box5125_14_gram24_run8 : Option (Grid 12) := box5125_14_gram24_run8Rows.map Grid.ofRows
private theorem box5125_14_gram24_run8_eq : (box5125_14_gram24_run0.bind (run row5125Orientation.signs 8 0x8075807470637643604380725062604265b164a16431403143218270427042ba51baa1b6b1a6a2b5b184807470634072a6b1b261b25142ba51baa1b6b1a6a2b582b581b56074706351b2a6b1a461b26151baa1b651b642964076b1846074827151baa4b964b965a9b487a487b1a6a196819686b59875b2658094b1849174817490749063706398ba87ba)) = box5125_14_gram24_run8 := by decide +kernel

private def box5125_14_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram24_run8.bind (run row5125Orientation.signs 8 0x8075807470637643604380725062604265b164a16431403143218270427042ba51baa1b6b1a6a2b5b184807470634072a6b1b261b25142ba51baa1b6b1a6a2b582b581b56074706351b2a6b1a461b26151baa1b651b642964076b1846074827151baa4b964b965a9b487a487b1a6a196819686b59875b2658094))).map Grid.toRows)
private def box5125_14_gram24_run16 : Option (Grid 12) := box5125_14_gram24_run16Rows.map Grid.ofRows
private theorem box5125_14_gram24_run16_eq : (box5125_14_gram24_run8.bind (run row5125Orientation.signs 8 0x8075807470637643604380725062604265b164a16431403143218270427042ba51baa1b6b1a6a2b5b184807470634072a6b1b261b25142ba51baa1b6b1a6a2b582b581b56074706351b2a6b1a461b26151baa1b651b642964076b1846074827151baa4b964b965a9b487a487b1a6a196819686b59875b2658094)) = box5125_14_gram24_run16 := by decide +kernel

private def box5125_14_gram24_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram24_run16.bind (run row5125Orientation.signs 8 0x8075807470637643604380725062604265b164a16431403143218270427042ba51baa1b6b1a6a2b5b184807470634072a6b1b261b25142ba51baa1b6b1a6a2b582b581b56074706351b2a6b1a461b26151baa1b651b642964076b1846074827151baa4b964b965a9b487))).map Grid.toRows)
private def box5125_14_gram24_run24 : Option (Grid 12) := box5125_14_gram24_run24Rows.map Grid.ofRows
private theorem box5125_14_gram24_run24_eq : (box5125_14_gram24_run16.bind (run row5125Orientation.signs 8 0x8075807470637643604380725062604265b164a16431403143218270427042ba51baa1b6b1a6a2b5b184807470634072a6b1b261b25142ba51baa1b6b1a6a2b582b581b56074706351b2a6b1a461b26151baa1b651b642964076b1846074827151baa4b964b965a9b487)) = box5125_14_gram24_run24 := by decide +kernel

private def box5125_14_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram24_run24.bind (run row5125Orientation.signs 8 0x8075807470637643604380725062604265b164a16431403143218270427042ba51baa1b6b1a6a2b5b184807470634072a6b1b261b25142ba51baa1b6b1a6a2b582b581b56074706351b2a6b1a461b26151baa1b651b642964076))).map Grid.toRows)
private def box5125_14_gram24_run32 : Option (Grid 12) := box5125_14_gram24_run32Rows.map Grid.ofRows
private theorem box5125_14_gram24_run32_eq : (box5125_14_gram24_run24.bind (run row5125Orientation.signs 8 0x8075807470637643604380725062604265b164a16431403143218270427042ba51baa1b6b1a6a2b5b184807470634072a6b1b261b25142ba51baa1b6b1a6a2b582b581b56074706351b2a6b1a461b26151baa1b651b642964076)) = box5125_14_gram24_run32 := by decide +kernel

private def box5125_14_gram24_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram24_run32.bind (run row5125Orientation.signs 8 0x8075807470637643604380725062604265b164a16431403143218270427042ba51baa1b6b1a6a2b5b184807470634072a6b1b261b25142ba51baa1b6b1a6a2b582b581b56074706351b2))).map Grid.toRows)
private def box5125_14_gram24_run40 : Option (Grid 12) := box5125_14_gram24_run40Rows.map Grid.ofRows
private theorem box5125_14_gram24_run40_eq : (box5125_14_gram24_run32.bind (run row5125Orientation.signs 8 0x8075807470637643604380725062604265b164a16431403143218270427042ba51baa1b6b1a6a2b5b184807470634072a6b1b261b25142ba51baa1b6b1a6a2b582b581b56074706351b2)) = box5125_14_gram24_run40 := by decide +kernel

private def box5125_14_gram24_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram24_run40.bind (run row5125Orientation.signs 8 0x8075807470637643604380725062604265b164a16431403143218270427042ba51baa1b6b1a6a2b5b184807470634072a6b1b261b25142ba51ba))).map Grid.toRows)
private def box5125_14_gram24_run48 : Option (Grid 12) := box5125_14_gram24_run48Rows.map Grid.ofRows
private theorem box5125_14_gram24_run48_eq : (box5125_14_gram24_run40.bind (run row5125Orientation.signs 8 0x8075807470637643604380725062604265b164a16431403143218270427042ba51baa1b6b1a6a2b5b184807470634072a6b1b261b25142ba51ba)) = box5125_14_gram24_run48 := by decide +kernel

private def box5125_14_gram24_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram24_run48.bind (run row5125Orientation.signs 8 0x8075807470637643604380725062604265b164a16431403143218270427042ba51baa1b6b1a6a2b5b184))).map Grid.toRows)
private def box5125_14_gram24_run56 : Option (Grid 12) := box5125_14_gram24_run56Rows.map Grid.ofRows
private theorem box5125_14_gram24_run56_eq : (box5125_14_gram24_run48.bind (run row5125Orientation.signs 8 0x8075807470637643604380725062604265b164a16431403143218270427042ba51baa1b6b1a6a2b5b184)) = box5125_14_gram24_run56 := by decide +kernel

private def box5125_14_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram24_run56.bind (run row5125Orientation.signs 8 0x8075807470637643604380725062604265b164a1643140314321))).map Grid.toRows)
private def box5125_14_gram24_run64 : Option (Grid 12) := box5125_14_gram24_run64Rows.map Grid.ofRows
private theorem box5125_14_gram24_run64_eq : (box5125_14_gram24_run56.bind (run row5125Orientation.signs 8 0x8075807470637643604380725062604265b164a1643140314321)) = box5125_14_gram24_run64 := by decide +kernel

private def box5125_14_gram24_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram24_run64.bind (run row5125Orientation.signs 5 0x80758074706376436043))).map Grid.toRows)
private def box5125_14_gram24_run72 : Option (Grid 12) := box5125_14_gram24_run72Rows.map Grid.ofRows
private theorem box5125_14_gram24_run72_eq : (box5125_14_gram24_run64.bind (run row5125Orientation.signs 5 0x80758074706376436043)) = box5125_14_gram24_run72 := by decide +kernel

private theorem box5125_14_gram24_run : box5125_14_gram23_left.bind (run row5125Orientation.signs 77 0x8075807470637643604380725062604265b164a16431403143218270427042ba51baa1b6b1a6a2b5b184807470634072a6b1b261b25142ba51baa1b6b1a6a2b582b581b56074706351b2a6b1a461b26151baa1b651b642964076b1846074827151baa4b964b965a9b487a487b1a6a196819686b59875b2658094b1849174817490749063706398ba87ba86ba85ba65baa6b976b974b9b7a9b5a9) = box5125_14_gram24_run72 :=
  run_from_eq row5125Orientation.signs 8 69 0x8075807470637643604380725062604265b164a16431403143218270427042ba51baa1b6b1a6a2b5b184807470634072a6b1b261b25142ba51baa1b6b1a6a2b582b581b56074706351b2a6b1a461b26151baa1b651b642964076b1846074827151baa4b964b965a9b487a487b1a6a196819686b59875b2658094b1849174817490749063706398ba87ba86ba85ba65baa6b976b974b9b7a9b5a9 box5125_14_gram24_run0_eq (run_from_eq row5125Orientation.signs 8 61 0x8075807470637643604380725062604265b164a16431403143218270427042ba51baa1b6b1a6a2b5b184807470634072a6b1b261b25142ba51baa1b6b1a6a2b582b581b56074706351b2a6b1a461b26151baa1b651b642964076b1846074827151baa4b964b965a9b487a487b1a6a196819686b59875b2658094b1849174817490749063706398ba87ba box5125_14_gram24_run8_eq (run_from_eq row5125Orientation.signs 8 53 0x8075807470637643604380725062604265b164a16431403143218270427042ba51baa1b6b1a6a2b5b184807470634072a6b1b261b25142ba51baa1b6b1a6a2b582b581b56074706351b2a6b1a461b26151baa1b651b642964076b1846074827151baa4b964b965a9b487a487b1a6a196819686b59875b2658094 box5125_14_gram24_run16_eq (run_from_eq row5125Orientation.signs 8 45 0x8075807470637643604380725062604265b164a16431403143218270427042ba51baa1b6b1a6a2b5b184807470634072a6b1b261b25142ba51baa1b6b1a6a2b582b581b56074706351b2a6b1a461b26151baa1b651b642964076b1846074827151baa4b964b965a9b487 box5125_14_gram24_run24_eq (run_from_eq row5125Orientation.signs 8 37 0x8075807470637643604380725062604265b164a16431403143218270427042ba51baa1b6b1a6a2b5b184807470634072a6b1b261b25142ba51baa1b6b1a6a2b582b581b56074706351b2a6b1a461b26151baa1b651b642964076 box5125_14_gram24_run32_eq (run_from_eq row5125Orientation.signs 8 29 0x8075807470637643604380725062604265b164a16431403143218270427042ba51baa1b6b1a6a2b5b184807470634072a6b1b261b25142ba51baa1b6b1a6a2b582b581b56074706351b2 box5125_14_gram24_run40_eq (run_from_eq row5125Orientation.signs 8 21 0x8075807470637643604380725062604265b164a16431403143218270427042ba51baa1b6b1a6a2b5b184807470634072a6b1b261b25142ba51ba box5125_14_gram24_run48_eq (run_from_eq row5125Orientation.signs 8 13 0x8075807470637643604380725062604265b164a16431403143218270427042ba51baa1b6b1a6a2b5b184 box5125_14_gram24_run56_eq (run_from_eq row5125Orientation.signs 8 5 0x8075807470637643604380725062604265b164a1643140314321 box5125_14_gram24_run64_eq (box5125_14_gram24_run72_eq)))))))))

def box5125_14_gram24 : Tree 12 := .close 77 0x8075807470637643604380725062604265b164a16431403143218270427042ba51baa1b6b1a6a2b5b184807470634072a6b1b261b25142ba51baa1b6b1a6a2b582b581b56074706351b2a6b1a461b26151baa1b651b642964076b1846074827151baa4b964b965a9b487a487b1a6a196819686b59875b2658094b1849174817490749063706398ba87ba86ba85ba65baa6b976b974b9b7a9b5a9
private theorem box5125_14_gram24_checked : box5125_14_gram24.checkToFrom row5125Orientation.signs (fun _ => false) box5125_14_gram23_left = true :=
  Tree.checkToFrom_close_eq box5125_14_gram24_run (by decide +kernel)

private def box5125_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram23_right.bind (run row5125Orientation.signs 8 0x872082b58074706380626032b261324140312130428782b54295b184b26192618196b265b184918481747143437182713261804165a9b1a681969875917481746173716398ba87ba86ba85baa6b976b9b7a9b5a9))).map Grid.toRows)
private def box5125_14_gram25_run0 : Option (Grid 12) := box5125_14_gram25_run0Rows.map Grid.ofRows
private theorem box5125_14_gram25_run0_eq : (box5125_14_gram23_right.bind (run row5125Orientation.signs 8 0x872082b58074706380626032b261324140312130428782b54295b184b26192618196b265b184918481747143437182713261804165a9b1a681969875917481746173716398ba87ba86ba85baa6b976b9b7a9b5a9)) = box5125_14_gram25_run0 := by decide +kernel

private def box5125_14_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram25_run0.bind (run row5125Orientation.signs 8 0x872082b58074706380626032b261324140312130428782b54295b184b26192618196b265b184918481747143437182713261804165a9b1a6819698759174817461737163))).map Grid.toRows)
private def box5125_14_gram25_run8 : Option (Grid 12) := box5125_14_gram25_run8Rows.map Grid.ofRows
private theorem box5125_14_gram25_run8_eq : (box5125_14_gram25_run0.bind (run row5125Orientation.signs 8 0x872082b58074706380626032b261324140312130428782b54295b184b26192618196b265b184918481747143437182713261804165a9b1a6819698759174817461737163)) = box5125_14_gram25_run8 := by decide +kernel

private def box5125_14_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram25_run8.bind (run row5125Orientation.signs 8 0x872082b58074706380626032b261324140312130428782b54295b184b26192618196b265b1849184817471434371827132618041))).map Grid.toRows)
private def box5125_14_gram25_run16 : Option (Grid 12) := box5125_14_gram25_run16Rows.map Grid.ofRows
private theorem box5125_14_gram25_run16_eq : (box5125_14_gram25_run8.bind (run row5125Orientation.signs 8 0x872082b58074706380626032b261324140312130428782b54295b184b26192618196b265b1849184817471434371827132618041)) = box5125_14_gram25_run16 := by decide +kernel

private def box5125_14_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram25_run16.bind (run row5125Orientation.signs 8 0x872082b58074706380626032b261324140312130428782b54295b184b26192618196b265))).map Grid.toRows)
private def box5125_14_gram25_run24 : Option (Grid 12) := box5125_14_gram25_run24Rows.map Grid.ofRows
private theorem box5125_14_gram25_run24_eq : (box5125_14_gram25_run16.bind (run row5125Orientation.signs 8 0x872082b58074706380626032b261324140312130428782b54295b184b26192618196b265)) = box5125_14_gram25_run24 := by decide +kernel

private def box5125_14_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram25_run24.bind (run row5125Orientation.signs 8 0x872082b58074706380626032b261324140312130))).map Grid.toRows)
private def box5125_14_gram25_run32 : Option (Grid 12) := box5125_14_gram25_run32Rows.map Grid.ofRows
private theorem box5125_14_gram25_run32_eq : (box5125_14_gram25_run24.bind (run row5125Orientation.signs 8 0x872082b58074706380626032b261324140312130)) = box5125_14_gram25_run32 := by decide +kernel

private def box5125_14_gram25_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram25_run32.bind (run row5125Orientation.signs 2 0x872082b5))).map Grid.toRows)
private def box5125_14_gram25_run40 : Option (Grid 12) := box5125_14_gram25_run40Rows.map Grid.ofRows
private theorem box5125_14_gram25_run40_eq : (box5125_14_gram25_run32.bind (run row5125Orientation.signs 2 0x872082b5)) = box5125_14_gram25_run40 := by decide +kernel

private theorem box5125_14_gram25_run : box5125_14_gram23_right.bind (run row5125Orientation.signs 42 0x872082b58074706380626032b261324140312130428782b54295b184b26192618196b265b184918481747143437182713261804165a9b1a681969875917481746173716398ba87ba86ba85baa6b976b9b7a9b5a9) = box5125_14_gram25_run40 :=
  run_from_eq row5125Orientation.signs 8 34 0x872082b58074706380626032b261324140312130428782b54295b184b26192618196b265b184918481747143437182713261804165a9b1a681969875917481746173716398ba87ba86ba85baa6b976b9b7a9b5a9 box5125_14_gram25_run0_eq (run_from_eq row5125Orientation.signs 8 26 0x872082b58074706380626032b261324140312130428782b54295b184b26192618196b265b184918481747143437182713261804165a9b1a6819698759174817461737163 box5125_14_gram25_run8_eq (run_from_eq row5125Orientation.signs 8 18 0x872082b58074706380626032b261324140312130428782b54295b184b26192618196b265b1849184817471434371827132618041 box5125_14_gram25_run16_eq (run_from_eq row5125Orientation.signs 8 10 0x872082b58074706380626032b261324140312130428782b54295b184b26192618196b265 box5125_14_gram25_run24_eq (run_from_eq row5125Orientation.signs 8 2 0x872082b58074706380626032b261324140312130 box5125_14_gram25_run32_eq (box5125_14_gram25_run40_eq)))))

def box5125_14_gram25 : Tree 12 := .close 42 0x872082b58074706380626032b261324140312130428782b54295b184b26192618196b265b184918481747143437182713261804165a9b1a681969875917481746173716398ba87ba86ba85baa6b976b9b7a9b5a9
private theorem box5125_14_gram25_checked : box5125_14_gram25.checkToFrom row5125Orientation.signs (fun _ => false) box5125_14_gram23_right = true :=
  Tree.checkToFrom_close_eq box5125_14_gram25_run (by decide +kernel)

def box5125_14_gram23 : Tree 12 := .split 18 0x4210403151a7b176b17371434371b3967143437193a7a396a1967163a6b976b993b7b396 10 11 (45100161646553) box5125_14_gram24 box5125_14_gram25
private theorem box5125_14_gram23_checked : box5125_14_gram23.checkToFrom row5125Orientation.signs (fun _ => false) box5125_14_gram22_left = true :=
  Tree.checkToFrom_split_eq box5125_14_gram23_run box5125_14_gram23_left_eq box5125_14_gram23_right_eq box5125_14_gram24_checked box5125_14_gram25_checked

private def box5125_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram22_right.bind (run row5125Orientation.signs 8 0x651065a951a7a69561737143506260524371603150316521213065a951a7a697a17561737143516243713261762165a951a7617371635163a6b976b965b9a697))).map Grid.toRows)
private def box5125_14_gram26_run0 : Option (Grid 12) := box5125_14_gram26_run0Rows.map Grid.ofRows
private theorem box5125_14_gram26_run0_eq : (box5125_14_gram22_right.bind (run row5125Orientation.signs 8 0x651065a951a7a69561737143506260524371603150316521213065a951a7a697a17561737143516243713261762165a951a7617371635163a6b976b965b9a697)) = box5125_14_gram26_run0 := by decide +kernel

private def box5125_14_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram26_run0.bind (run row5125Orientation.signs 8 0x651065a951a7a69561737143506260524371603150316521213065a951a7a697a17561737143516243713261762165a9))).map Grid.toRows)
private def box5125_14_gram26_run8 : Option (Grid 12) := box5125_14_gram26_run8Rows.map Grid.ofRows
private theorem box5125_14_gram26_run8_eq : (box5125_14_gram26_run0.bind (run row5125Orientation.signs 8 0x651065a951a7a69561737143506260524371603150316521213065a951a7a697a17561737143516243713261762165a9)) = box5125_14_gram26_run8 := by decide +kernel

private def box5125_14_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram26_run8.bind (run row5125Orientation.signs 8 0x651065a951a7a69561737143506260524371603150316521213065a951a7a697))).map Grid.toRows)
private def box5125_14_gram26_run16 : Option (Grid 12) := box5125_14_gram26_run16Rows.map Grid.ofRows
private theorem box5125_14_gram26_run16_eq : (box5125_14_gram26_run8.bind (run row5125Orientation.signs 8 0x651065a951a7a69561737143506260524371603150316521213065a951a7a697)) = box5125_14_gram26_run16 := by decide +kernel

private def box5125_14_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram26_run16.bind (run row5125Orientation.signs 8 0x651065a951a7a6956173714350626052))).map Grid.toRows)
private def box5125_14_gram26_run24 : Option (Grid 12) := box5125_14_gram26_run24Rows.map Grid.ofRows
private theorem box5125_14_gram26_run24_eq : (box5125_14_gram26_run16.bind (run row5125Orientation.signs 8 0x651065a951a7a6956173714350626052)) = box5125_14_gram26_run24 := by decide +kernel

private theorem box5125_14_gram26_run : box5125_14_gram22_right.bind (run row5125Orientation.signs 32 0x651065a951a7a69561737143506260524371603150316521213065a951a7a697a17561737143516243713261762165a951a7617371635163a6b976b965b9a697) = box5125_14_gram26_run24 :=
  run_from_eq row5125Orientation.signs 8 24 0x651065a951a7a69561737143506260524371603150316521213065a951a7a697a17561737143516243713261762165a951a7617371635163a6b976b965b9a697 box5125_14_gram26_run0_eq (run_from_eq row5125Orientation.signs 8 16 0x651065a951a7a69561737143506260524371603150316521213065a951a7a697a17561737143516243713261762165a9 box5125_14_gram26_run8_eq (run_from_eq row5125Orientation.signs 8 8 0x651065a951a7a69561737143506260524371603150316521213065a951a7a697 box5125_14_gram26_run16_eq (box5125_14_gram26_run24_eq)))

def box5125_14_gram26 : Tree 12 := .close 32 0x651065a951a7a69561737143506260524371603150316521213065a951a7a697a17561737143516243713261762165a951a7617371635163a6b976b965b9a697
private theorem box5125_14_gram26_checked : box5125_14_gram26.checkToFrom row5125Orientation.signs (fun _ => false) box5125_14_gram22_right = true :=
  Tree.checkToFrom_close_eq box5125_14_gram26_run (by decide +kernel)

def box5125_14_gram22 : Tree 12 := .split 5 0x74b993b7b487b7a9b5a9 6 9 (-51347244694185) box5125_14_gram23 box5125_14_gram26
private theorem box5125_14_gram22_checked : box5125_14_gram22.checkToFrom row5125Orientation.signs (fun _ => false) box5125_14_gram21_left = true :=
  Tree.checkToFrom_split_eq box5125_14_gram22_run box5125_14_gram22_left_eq box5125_14_gram22_right_eq box5125_14_gram23_checked box5125_14_gram26_checked

private def box5125_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram21_right.bind (run row5125Orientation.signs 8 0x714340314371326161737143437191748174716385baa6b976b9b7a9b5a9b4a9b1a9))).map Grid.toRows)
private def box5125_14_gram27_run0 : Option (Grid 12) := box5125_14_gram27_run0Rows.map Grid.ofRows
private theorem box5125_14_gram27_run0_eq : (box5125_14_gram21_right.bind (run row5125Orientation.signs 8 0x714340314371326161737143437191748174716385baa6b976b9b7a9b5a9b4a9b1a9)) = box5125_14_gram27_run0 := by decide +kernel

private def box5125_14_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram27_run0.bind (run row5125Orientation.signs 8 0x714340314371326161737143437191748174))).map Grid.toRows)
private def box5125_14_gram27_run8 : Option (Grid 12) := box5125_14_gram27_run8Rows.map Grid.ofRows
private theorem box5125_14_gram27_run8_eq : (box5125_14_gram27_run0.bind (run row5125Orientation.signs 8 0x714340314371326161737143437191748174)) = box5125_14_gram27_run8 := by decide +kernel

private def box5125_14_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram27_run8.bind (run row5125Orientation.signs 1 0x7143))).map Grid.toRows)
private def box5125_14_gram27_run16 : Option (Grid 12) := box5125_14_gram27_run16Rows.map Grid.ofRows
private theorem box5125_14_gram27_run16_eq : (box5125_14_gram27_run8.bind (run row5125Orientation.signs 1 0x7143)) = box5125_14_gram27_run16 := by decide +kernel

private theorem box5125_14_gram27_run : box5125_14_gram21_right.bind (run row5125Orientation.signs 17 0x714340314371326161737143437191748174716385baa6b976b9b7a9b5a9b4a9b1a9) = box5125_14_gram27_run16 :=
  run_from_eq row5125Orientation.signs 8 9 0x714340314371326161737143437191748174716385baa6b976b9b7a9b5a9b4a9b1a9 box5125_14_gram27_run0_eq (run_from_eq row5125Orientation.signs 8 1 0x714340314371326161737143437191748174 box5125_14_gram27_run8_eq (box5125_14_gram27_run16_eq))

private def box5125_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_14_gram27_run16 0 0 6 9 (-51347244694185) false).map Grid.toRows)
private def box5125_14_gram27_left : Option (Grid 12) := box5125_14_gram27_leftRows.map Grid.ofRows
private theorem box5125_14_gram27_left_eq : splitChild? row5125Orientation.signs box5125_14_gram27_run16 0 0 6 9 (-51347244694185) false = box5125_14_gram27_left := by decide +kernel

private def box5125_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_14_gram27_run16 0 0 6 9 (-51347244694185) true).map Grid.toRows)
private def box5125_14_gram27_right : Option (Grid 12) := box5125_14_gram27_rightRows.map Grid.ofRows
private theorem box5125_14_gram27_right_eq : splitChild? row5125Orientation.signs box5125_14_gram27_run16 0 0 6 9 (-51347244694185) true = box5125_14_gram27_right := by decide +kernel

private def box5125_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram27_left.bind (run row5125Orientation.signs 8 0xa69781b5b184516376212130321065a951a7a196b1763261762121303210a697326176212130321064b932612130))).map Grid.toRows)
private def box5125_14_gram28_run0 : Option (Grid 12) := box5125_14_gram28_run0Rows.map Grid.ofRows
private theorem box5125_14_gram28_run0_eq : (box5125_14_gram27_left.bind (run row5125Orientation.signs 8 0xa69781b5b184516376212130321065a951a7a196b1763261762121303210a697326176212130321064b932612130)) = box5125_14_gram28_run0 := by decide +kernel

private def box5125_14_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram28_run0.bind (run row5125Orientation.signs 8 0xa69781b5b184516376212130321065a951a7a196b1763261762121303210))).map Grid.toRows)
private def box5125_14_gram28_run8 : Option (Grid 12) := box5125_14_gram28_run8Rows.map Grid.ofRows
private theorem box5125_14_gram28_run8_eq : (box5125_14_gram28_run0.bind (run row5125Orientation.signs 8 0xa69781b5b184516376212130321065a951a7a196b1763261762121303210)) = box5125_14_gram28_run8 := by decide +kernel

private def box5125_14_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram28_run8.bind (run row5125Orientation.signs 7 0xa69781b5b1845163762121303210))).map Grid.toRows)
private def box5125_14_gram28_run16 : Option (Grid 12) := box5125_14_gram28_run16Rows.map Grid.ofRows
private theorem box5125_14_gram28_run16_eq : (box5125_14_gram28_run8.bind (run row5125Orientation.signs 7 0xa69781b5b1845163762121303210)) = box5125_14_gram28_run16 := by decide +kernel

private theorem box5125_14_gram28_run : box5125_14_gram27_left.bind (run row5125Orientation.signs 23 0xa69781b5b184516376212130321065a951a7a196b1763261762121303210a697326176212130321064b932612130) = box5125_14_gram28_run16 :=
  run_from_eq row5125Orientation.signs 8 15 0xa69781b5b184516376212130321065a951a7a196b1763261762121303210a697326176212130321064b932612130 box5125_14_gram28_run0_eq (run_from_eq row5125Orientation.signs 8 7 0xa69781b5b184516376212130321065a951a7a196b1763261762121303210 box5125_14_gram28_run8_eq (box5125_14_gram28_run16_eq))

private def box5125_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_14_gram28_run16 0 0 10 11 (77743760422240) false).map Grid.toRows)
private def box5125_14_gram28_left : Option (Grid 12) := box5125_14_gram28_leftRows.map Grid.ofRows
private theorem box5125_14_gram28_left_eq : splitChild? row5125Orientation.signs box5125_14_gram28_run16 0 0 10 11 (77743760422240) false = box5125_14_gram28_left := by decide +kernel

private def box5125_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_14_gram28_run16 0 0 10 11 (77743760422240) true).map Grid.toRows)
private def box5125_14_gram28_right : Option (Grid 12) := box5125_14_gram28_rightRows.map Grid.ofRows
private theorem box5125_14_gram28_right_eq : splitChild? row5125Orientation.signs box5125_14_gram28_run16 0 0 10 11 (77743760422240) true = box5125_14_gram28_right := by decide +kernel

private def box5125_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram28_left.bind (run row5125Orientation.signs 8 0x706440636043645260525031403143214270421074b964b954b942b8b49851875196407682b5b26581949184607464314031652198ba65a9518781969875917471434371827198ba87ba86ba85baa6b976b974b9b7a9b5a951a7a1b5b184))).map Grid.toRows)
private def box5125_14_gram29_run0 : Option (Grid 12) := box5125_14_gram29_run0Rows.map Grid.ofRows
private theorem box5125_14_gram29_run0_eq : (box5125_14_gram28_left.bind (run row5125Orientation.signs 8 0x706440636043645260525031403143214270421074b964b954b942b8b49851875196407682b5b26581949184607464314031652198ba65a9518781969875917471434371827198ba87ba86ba85baa6b976b974b9b7a9b5a951a7a1b5b184)) = box5125_14_gram29_run0 := by decide +kernel

private def box5125_14_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram29_run0.bind (run row5125Orientation.signs 8 0x706440636043645260525031403143214270421074b964b954b942b8b49851875196407682b5b26581949184607464314031652198ba65a9518781969875917471434371827198ba87ba86ba85ba))).map Grid.toRows)
private def box5125_14_gram29_run8 : Option (Grid 12) := box5125_14_gram29_run8Rows.map Grid.ofRows
private theorem box5125_14_gram29_run8_eq : (box5125_14_gram29_run0.bind (run row5125Orientation.signs 8 0x706440636043645260525031403143214270421074b964b954b942b8b49851875196407682b5b26581949184607464314031652198ba65a9518781969875917471434371827198ba87ba86ba85ba)) = box5125_14_gram29_run8 := by decide +kernel

private def box5125_14_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram29_run8.bind (run row5125Orientation.signs 8 0x706440636043645260525031403143214270421074b964b954b942b8b49851875196407682b5b26581949184607464314031652198ba65a9518781969875))).map Grid.toRows)
private def box5125_14_gram29_run16 : Option (Grid 12) := box5125_14_gram29_run16Rows.map Grid.ofRows
private theorem box5125_14_gram29_run16_eq : (box5125_14_gram29_run8.bind (run row5125Orientation.signs 8 0x706440636043645260525031403143214270421074b964b954b942b8b49851875196407682b5b26581949184607464314031652198ba65a9518781969875)) = box5125_14_gram29_run16 := by decide +kernel

private def box5125_14_gram29_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram29_run16.bind (run row5125Orientation.signs 8 0x706440636043645260525031403143214270421074b964b954b942b8b49851875196407682b5b265819491846074))).map Grid.toRows)
private def box5125_14_gram29_run24 : Option (Grid 12) := box5125_14_gram29_run24Rows.map Grid.ofRows
private theorem box5125_14_gram29_run24_eq : (box5125_14_gram29_run16.bind (run row5125Orientation.signs 8 0x706440636043645260525031403143214270421074b964b954b942b8b49851875196407682b5b265819491846074)) = box5125_14_gram29_run24 := by decide +kernel

private def box5125_14_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram29_run24.bind (run row5125Orientation.signs 8 0x706440636043645260525031403143214270421074b964b954b942b8b498))).map Grid.toRows)
private def box5125_14_gram29_run32 : Option (Grid 12) := box5125_14_gram29_run32Rows.map Grid.ofRows
private theorem box5125_14_gram29_run32_eq : (box5125_14_gram29_run24.bind (run row5125Orientation.signs 8 0x706440636043645260525031403143214270421074b964b954b942b8b498)) = box5125_14_gram29_run32 := by decide +kernel

private def box5125_14_gram29_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram29_run32.bind (run row5125Orientation.signs 7 0x7064406360436452605250314031))).map Grid.toRows)
private def box5125_14_gram29_run40 : Option (Grid 12) := box5125_14_gram29_run40Rows.map Grid.ofRows
private theorem box5125_14_gram29_run40_eq : (box5125_14_gram29_run32.bind (run row5125Orientation.signs 7 0x7064406360436452605250314031)) = box5125_14_gram29_run40 := by decide +kernel

private theorem box5125_14_gram29_run : box5125_14_gram28_left.bind (run row5125Orientation.signs 47 0x706440636043645260525031403143214270421074b964b954b942b8b49851875196407682b5b26581949184607464314031652198ba65a9518781969875917471434371827198ba87ba86ba85baa6b976b974b9b7a9b5a951a7a1b5b184) = box5125_14_gram29_run40 :=
  run_from_eq row5125Orientation.signs 8 39 0x706440636043645260525031403143214270421074b964b954b942b8b49851875196407682b5b26581949184607464314031652198ba65a9518781969875917471434371827198ba87ba86ba85baa6b976b974b9b7a9b5a951a7a1b5b184 box5125_14_gram29_run0_eq (run_from_eq row5125Orientation.signs 8 31 0x706440636043645260525031403143214270421074b964b954b942b8b49851875196407682b5b26581949184607464314031652198ba65a9518781969875917471434371827198ba87ba86ba85ba box5125_14_gram29_run8_eq (run_from_eq row5125Orientation.signs 8 23 0x706440636043645260525031403143214270421074b964b954b942b8b49851875196407682b5b26581949184607464314031652198ba65a9518781969875 box5125_14_gram29_run16_eq (run_from_eq row5125Orientation.signs 8 15 0x706440636043645260525031403143214270421074b964b954b942b8b49851875196407682b5b265819491846074 box5125_14_gram29_run24_eq (run_from_eq row5125Orientation.signs 8 7 0x706440636043645260525031403143214270421074b964b954b942b8b498 box5125_14_gram29_run32_eq (box5125_14_gram29_run40_eq)))))

def box5125_14_gram29 : Tree 12 := .close 47 0x706440636043645260525031403143214270421074b964b954b942b8b49851875196407682b5b26581949184607464314031652198ba65a9518781969875917471434371827198ba87ba86ba85baa6b976b974b9b7a9b5a951a7a1b5b184
private theorem box5125_14_gram29_checked : box5125_14_gram29.checkToFrom row5125Orientation.signs (fun _ => false) box5125_14_gram28_left = true :=
  Tree.checkToFrom_close_eq box5125_14_gram29_run (by decide +kernel)

private def box5125_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram28_right.bind (run row5125Orientation.signs 8 0x60424261425164704270421074b9b4a964a954a9a4b854b85187407687b581b5b184607461737163516385ba76b965b974b964b9b7a9b5a9b4a964a9a4b8))).map Grid.toRows)
private def box5125_14_gram30_run0 : Option (Grid 12) := box5125_14_gram30_run0Rows.map Grid.ofRows
private theorem box5125_14_gram30_run0_eq : (box5125_14_gram28_right.bind (run row5125Orientation.signs 8 0x60424261425164704270421074b9b4a964a954a9a4b854b85187407687b581b5b184607461737163516385ba76b965b974b964b9b7a9b5a9b4a964a9a4b8)) = box5125_14_gram30_run0 := by decide +kernel

private def box5125_14_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram30_run0.bind (run row5125Orientation.signs 8 0x60424261425164704270421074b9b4a964a954a9a4b854b85187407687b581b5b184607461737163516385ba76b9))).map Grid.toRows)
private def box5125_14_gram30_run8 : Option (Grid 12) := box5125_14_gram30_run8Rows.map Grid.ofRows
private theorem box5125_14_gram30_run8_eq : (box5125_14_gram30_run0.bind (run row5125Orientation.signs 8 0x60424261425164704270421074b9b4a964a954a9a4b854b85187407687b581b5b184607461737163516385ba76b9)) = box5125_14_gram30_run8 := by decide +kernel

private def box5125_14_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram30_run8.bind (run row5125Orientation.signs 8 0x60424261425164704270421074b9b4a964a954a9a4b854b85187407687b5))).map Grid.toRows)
private def box5125_14_gram30_run16 : Option (Grid 12) := box5125_14_gram30_run16Rows.map Grid.ofRows
private theorem box5125_14_gram30_run16_eq : (box5125_14_gram30_run8.bind (run row5125Orientation.signs 8 0x60424261425164704270421074b9b4a964a954a9a4b854b85187407687b5)) = box5125_14_gram30_run16 := by decide +kernel

private def box5125_14_gram30_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram30_run16.bind (run row5125Orientation.signs 7 0x60424261425164704270421074b9))).map Grid.toRows)
private def box5125_14_gram30_run24 : Option (Grid 12) := box5125_14_gram30_run24Rows.map Grid.ofRows
private theorem box5125_14_gram30_run24_eq : (box5125_14_gram30_run16.bind (run row5125Orientation.signs 7 0x60424261425164704270421074b9)) = box5125_14_gram30_run24 := by decide +kernel

private theorem box5125_14_gram30_run : box5125_14_gram28_right.bind (run row5125Orientation.signs 31 0x60424261425164704270421074b9b4a964a954a9a4b854b85187407687b581b5b184607461737163516385ba76b965b974b964b9b7a9b5a9b4a964a9a4b8) = box5125_14_gram30_run24 :=
  run_from_eq row5125Orientation.signs 8 23 0x60424261425164704270421074b9b4a964a954a9a4b854b85187407687b581b5b184607461737163516385ba76b965b974b964b9b7a9b5a9b4a964a9a4b8 box5125_14_gram30_run0_eq (run_from_eq row5125Orientation.signs 8 15 0x60424261425164704270421074b9b4a964a954a9a4b854b85187407687b581b5b184607461737163516385ba76b9 box5125_14_gram30_run8_eq (run_from_eq row5125Orientation.signs 8 7 0x60424261425164704270421074b9b4a964a954a9a4b854b85187407687b5 box5125_14_gram30_run16_eq (box5125_14_gram30_run24_eq)))

def box5125_14_gram30 : Tree 12 := .close 31 0x60424261425164704270421074b9b4a964a954a9a4b854b85187407687b581b5b184607461737163516385ba76b965b974b964b9b7a9b5a9b4a964a9a4b8
private theorem box5125_14_gram30_checked : box5125_14_gram30.checkToFrom row5125Orientation.signs (fun _ => false) box5125_14_gram28_right = true :=
  Tree.checkToFrom_close_eq box5125_14_gram30_run (by decide +kernel)

def box5125_14_gram28 : Tree 12 := .split 23 0xa69781b5b184516376212130321065a951a7a196b1763261762121303210a697326176212130321064b932612130 10 11 (77743760422240) box5125_14_gram29 box5125_14_gram30
private theorem box5125_14_gram28_checked : box5125_14_gram28.checkToFrom row5125Orientation.signs (fun _ => false) box5125_14_gram27_left = true :=
  Tree.checkToFrom_split_eq box5125_14_gram28_run box5125_14_gram28_left_eq box5125_14_gram28_right_eq box5125_14_gram29_checked box5125_14_gram30_checked

private def box5125_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram27_right.bind (run row5125Orientation.signs 7 0x716361722130321076b932612130))).map Grid.toRows)
private def box5125_14_gram31_run0 : Option (Grid 12) := box5125_14_gram31_run0Rows.map Grid.ofRows
private theorem box5125_14_gram31_run0_eq : (box5125_14_gram27_right.bind (run row5125Orientation.signs 7 0x716361722130321076b932612130)) = box5125_14_gram31_run0 := by decide +kernel

private theorem box5125_14_gram31_run : box5125_14_gram27_right.bind (run row5125Orientation.signs 7 0x716361722130321076b932612130) = box5125_14_gram31_run0 :=
  box5125_14_gram31_run0_eq

def box5125_14_gram31 : Tree 12 := .close 7 0x716361722130321076b932612130
private theorem box5125_14_gram31_checked : box5125_14_gram31.checkToFrom row5125Orientation.signs (fun _ => false) box5125_14_gram27_right = true :=
  Tree.checkToFrom_close_eq box5125_14_gram31_run (by decide +kernel)

def box5125_14_gram27 : Tree 12 := .split 17 0x714340314371326161737143437191748174716385baa6b976b9b7a9b5a9b4a9b1a9 6 9 (-51347244694185) box5125_14_gram28 box5125_14_gram31
private theorem box5125_14_gram27_checked : box5125_14_gram27.checkToFrom row5125Orientation.signs (fun _ => false) box5125_14_gram21_right = true :=
  Tree.checkToFrom_split_eq box5125_14_gram27_run box5125_14_gram27_left_eq box5125_14_gram27_right_eq box5125_14_gram28_checked box5125_14_gram31_checked

def box5125_14_gram21 : Tree 12 := .split 5 0x7621a196a6b9a6979163 10 11 (61421961034397) box5125_14_gram22 box5125_14_gram27
private theorem box5125_14_gram21_checked : box5125_14_gram21.checkToFrom row5125Orientation.signs (fun _ => false) box5125_14_gram9_right = true :=
  Tree.checkToFrom_split_eq box5125_14_gram21_run box5125_14_gram21_left_eq box5125_14_gram21_right_eq box5125_14_gram22_checked box5125_14_gram27_checked

def box5125_14_gram9 : Tree 12 := .split 3 0x82b5b7a5b5a9 6 9 (-73916127129659) box5125_14_gram10 box5125_14_gram21
private theorem box5125_14_gram9_checked : box5125_14_gram9.checkToFrom row5125Orientation.signs (fun _ => false) box5125_14_gram8_left = true :=
  Tree.checkToFrom_split_eq box5125_14_gram9_run box5125_14_gram9_left_eq box5125_14_gram9_right_eq box5125_14_gram10_checked box5125_14_gram21_checked

private def box5125_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram8_right.bind (run row5125Orientation.signs 8 0x10434372324143214270213040723241429574a954a9a4b854b7ba75b7a9b4a9))).map Grid.toRows)
private def box5125_14_gram32_run0 : Option (Grid 12) := box5125_14_gram32_run0Rows.map Grid.ofRows
private theorem box5125_14_gram32_run0_eq : (box5125_14_gram8_right.bind (run row5125Orientation.signs 8 0x10434372324143214270213040723241429574a954a9a4b854b7ba75b7a9b4a9)) = box5125_14_gram32_run0 := by decide +kernel

private def box5125_14_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_14_gram32_run0.bind (run row5125Orientation.signs 8 0x10434372324143214270213040723241))).map Grid.toRows)
private def box5125_14_gram32_run8 : Option (Grid 12) := box5125_14_gram32_run8Rows.map Grid.ofRows
private theorem box5125_14_gram32_run8_eq : (box5125_14_gram32_run0.bind (run row5125Orientation.signs 8 0x10434372324143214270213040723241)) = box5125_14_gram32_run8 := by decide +kernel

private theorem box5125_14_gram32_run : box5125_14_gram8_right.bind (run row5125Orientation.signs 16 0x10434372324143214270213040723241429574a954a9a4b854b7ba75b7a9b4a9) = box5125_14_gram32_run8 :=
  run_from_eq row5125Orientation.signs 8 8 0x10434372324143214270213040723241429574a954a9a4b854b7ba75b7a9b4a9 box5125_14_gram32_run0_eq (box5125_14_gram32_run8_eq)

def box5125_14_gram32 : Tree 12 := .close 16 0x10434372324143214270213040723241429574a954a9a4b854b7ba75b7a9b4a9
private theorem box5125_14_gram32_checked : box5125_14_gram32.checkToFrom row5125Orientation.signs (fun _ => false) box5125_14_gram8_right = true :=
  Tree.checkToFrom_close_eq box5125_14_gram32_run (by decide +kernel)

def box5125_14_gram8 : Tree 12 := .split 18 0x603221304210321021303210326121303210326121303210326121303210326121303210 10 11 (94065559810084) box5125_14_gram9 box5125_14_gram32
private theorem box5125_14_gram8_checked : box5125_14_gram8.checkToFrom row5125Orientation.signs (fun _ => false) box5125_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box5125_14_gram8_run box5125_14_gram8_left_eq box5125_14_gram8_right_eq box5125_14_gram9_checked box5125_14_gram32_checked

def box5125_14_gram0 : Tree 12 := .split 11 0x3261403121303210437132612130714343713261a174 6 9 (-119053892000608) box5125_14_gram1 box5125_14_gram8
private theorem box5125_14_gram0_checked : box5125_14_gram0.checkToFrom row5125Orientation.signs (fun _ => false) box5125_14_start = true :=
  Tree.checkToFrom_split_eq box5125_14_gram0_run box5125_14_gram0_left_eq box5125_14_gram0_right_eq box5125_14_gram1_checked box5125_14_gram8_checked

def box5125_14 : CoherenceTree 12 := .box box5125_14_gram0

theorem box5125_14_checked : box5125_14.withAngles row5125Pattern row5125Orientation.signs row5125Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5125Pattern) (s := row5125Orientation.signs) (cuts := row5125Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box5125_14_gram0)
    box5125_14_start_eq box5125_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
