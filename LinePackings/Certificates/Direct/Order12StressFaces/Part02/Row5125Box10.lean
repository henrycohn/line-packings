module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5125Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5125Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5125 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5125_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5125Pattern row5125Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box5125_10_start : Option (Grid 12) := box5125_10_startRows.map Grid.ofRows
private theorem box5125_10_start_eq : (some (angleStart row5125Pattern row5125Cuts (207482242207841, 207851678114774))) = box5125_10_start := by decide +kernel

private def box5125_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_start.bind (run row5125Orientation.signs 8 0x40317143437132612130a374a17451637653714343713261))).map Grid.toRows)
private def box5125_10_gram0_run0 : Option (Grid 12) := box5125_10_gram0_run0Rows.map Grid.ofRows
private theorem box5125_10_gram0_run0_eq : (box5125_10_start.bind (run row5125Orientation.signs 8 0x40317143437132612130a374a17451637653714343713261)) = box5125_10_gram0_run0 := by decide +kernel

private def box5125_10_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram0_run0.bind (run row5125Orientation.signs 4 0x4031714343713261))).map Grid.toRows)
private def box5125_10_gram0_run8 : Option (Grid 12) := box5125_10_gram0_run8Rows.map Grid.ofRows
private theorem box5125_10_gram0_run8_eq : (box5125_10_gram0_run0.bind (run row5125Orientation.signs 4 0x4031714343713261)) = box5125_10_gram0_run8 := by decide +kernel

private theorem box5125_10_gram0_run : box5125_10_start.bind (run row5125Orientation.signs 12 0x40317143437132612130a374a17451637653714343713261) = box5125_10_gram0_run8 :=
  run_from_eq row5125Orientation.signs 8 4 0x40317143437132612130a374a17451637653714343713261 box5125_10_gram0_run0_eq (box5125_10_gram0_run8_eq)

private def box5125_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_10_gram0_run8 0 0 6 9 (-116128698489512) false).map Grid.toRows)
private def box5125_10_gram0_left : Option (Grid 12) := box5125_10_gram0_leftRows.map Grid.ofRows
private theorem box5125_10_gram0_left_eq : splitChild? row5125Orientation.signs box5125_10_gram0_run8 0 0 6 9 (-116128698489512) false = box5125_10_gram0_left := by decide +kernel

private def box5125_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_10_gram0_run8 0 0 6 9 (-116128698489512) true).map Grid.toRows)
private def box5125_10_gram0_right : Option (Grid 12) := box5125_10_gram0_rightRows.map Grid.ofRows
private theorem box5125_10_gram0_right_eq : splitChild? row5125Orientation.signs box5125_10_gram0_run8 0 0 6 9 (-116128698489512) true = box5125_10_gram0_right := by decide +kernel

private def box5125_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram0_left.bind (run row5125Orientation.signs 8 0x4210213032103261932121303210326121303210326121303210a6959365326121303210))).map Grid.toRows)
private def box5125_10_gram1_run0 : Option (Grid 12) := box5125_10_gram1_run0Rows.map Grid.ofRows
private theorem box5125_10_gram1_run0_eq : (box5125_10_gram0_left.bind (run row5125Orientation.signs 8 0x4210213032103261932121303210326121303210326121303210a6959365326121303210)) = box5125_10_gram1_run0 := by decide +kernel

private def box5125_10_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram1_run0.bind (run row5125Orientation.signs 8 0x4210213032103261932121303210326121303210))).map Grid.toRows)
private def box5125_10_gram1_run8 : Option (Grid 12) := box5125_10_gram1_run8Rows.map Grid.ofRows
private theorem box5125_10_gram1_run8_eq : (box5125_10_gram1_run0.bind (run row5125Orientation.signs 8 0x4210213032103261932121303210326121303210)) = box5125_10_gram1_run8 := by decide +kernel

private def box5125_10_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram1_run8.bind (run row5125Orientation.signs 2 0x42102130))).map Grid.toRows)
private def box5125_10_gram1_run16 : Option (Grid 12) := box5125_10_gram1_run16Rows.map Grid.ofRows
private theorem box5125_10_gram1_run16_eq : (box5125_10_gram1_run8.bind (run row5125Orientation.signs 2 0x42102130)) = box5125_10_gram1_run16 := by decide +kernel

private theorem box5125_10_gram1_run : box5125_10_gram0_left.bind (run row5125Orientation.signs 18 0x4210213032103261932121303210326121303210326121303210a6959365326121303210) = box5125_10_gram1_run16 :=
  run_from_eq row5125Orientation.signs 8 10 0x4210213032103261932121303210326121303210326121303210a6959365326121303210 box5125_10_gram1_run0_eq (run_from_eq row5125Orientation.signs 8 2 0x4210213032103261932121303210326121303210 box5125_10_gram1_run8_eq (box5125_10_gram1_run16_eq))

private def box5125_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_10_gram1_run16 0 0 10 11 (94652287532808) false).map Grid.toRows)
private def box5125_10_gram1_left : Option (Grid 12) := box5125_10_gram1_leftRows.map Grid.ofRows
private theorem box5125_10_gram1_left_eq : splitChild? row5125Orientation.signs box5125_10_gram1_run16 0 0 10 11 (94652287532808) false = box5125_10_gram1_left := by decide +kernel

private def box5125_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_10_gram1_run16 0 0 10 11 (94652287532808) true).map Grid.toRows)
private def box5125_10_gram1_right : Option (Grid 12) := box5125_10_gram1_rightRows.map Grid.ofRows
private theorem box5125_10_gram1_right_eq : splitChild? row5125Orientation.signs box5125_10_gram1_run16 0 0 10 11 (94652287532808) true = box5125_10_gram1_right := by decide +kernel

private def box5125_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram1_left.bind (run row5125Orientation.signs 2 0xb7a5b5a9))).map Grid.toRows)
private def box5125_10_gram2_run0 : Option (Grid 12) := box5125_10_gram2_run0Rows.map Grid.ofRows
private theorem box5125_10_gram2_run0_eq : (box5125_10_gram1_left.bind (run row5125Orientation.signs 2 0xb7a5b5a9)) = box5125_10_gram2_run0 := by decide +kernel

private theorem box5125_10_gram2_run : box5125_10_gram1_left.bind (run row5125Orientation.signs 2 0xb7a5b5a9) = box5125_10_gram2_run0 :=
  box5125_10_gram2_run0_eq

private def box5125_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_10_gram2_run0 0 0 6 9 (-161990188302143) false).map Grid.toRows)
private def box5125_10_gram2_left : Option (Grid 12) := box5125_10_gram2_leftRows.map Grid.ofRows
private theorem box5125_10_gram2_left_eq : splitChild? row5125Orientation.signs box5125_10_gram2_run0 0 0 6 9 (-161990188302143) false = box5125_10_gram2_left := by decide +kernel

private def box5125_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_10_gram2_run0 0 0 6 9 (-161990188302143) true).map Grid.toRows)
private def box5125_10_gram2_right : Option (Grid 12) := box5125_10_gram2_rightRows.map Grid.ofRows
private theorem box5125_10_gram2_right_eq : splitChild? row5125Orientation.signs box5125_10_gram2_run0 0 0 6 9 (-161990188302143) true = box5125_10_gram2_right := by decide +kernel

private def box5125_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram2_left.bind (run row5125Orientation.signs 8 0x93baa3b9b3a993a7b397a397b3969365))).map Grid.toRows)
private def box5125_10_gram3_run0 : Option (Grid 12) := box5125_10_gram3_run0Rows.map Grid.ofRows
private theorem box5125_10_gram3_run0_eq : (box5125_10_gram2_left.bind (run row5125Orientation.signs 8 0x93baa3b9b3a993a7b397a397b3969365)) = box5125_10_gram3_run0 := by decide +kernel

private theorem box5125_10_gram3_run : box5125_10_gram2_left.bind (run row5125Orientation.signs 8 0x93baa3b9b3a993a7b397a397b3969365) = box5125_10_gram3_run0 :=
  box5125_10_gram3_run0_eq

def box5125_10_gram3 : Tree 12 := .close 8 0x93baa3b9b3a993a7b397a397b3969365
private theorem box5125_10_gram3_checked : box5125_10_gram3.checkToFrom row5125Orientation.signs (fun _ => false) box5125_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box5125_10_gram3_run (by decide +kernel)

private def box5125_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram2_right.bind (run row5125Orientation.signs 3 0x76a5659776b9))).map Grid.toRows)
private def box5125_10_gram4_run0 : Option (Grid 12) := box5125_10_gram4_run0Rows.map Grid.ofRows
private theorem box5125_10_gram4_run0_eq : (box5125_10_gram2_right.bind (run row5125Orientation.signs 3 0x76a5659776b9)) = box5125_10_gram4_run0 := by decide +kernel

private theorem box5125_10_gram4_run : box5125_10_gram2_right.bind (run row5125Orientation.signs 3 0x76a5659776b9) = box5125_10_gram4_run0 :=
  box5125_10_gram4_run0_eq

private def box5125_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_10_gram4_run0 0 0 10 11 (59529003198529) false).map Grid.toRows)
private def box5125_10_gram4_left : Option (Grid 12) := box5125_10_gram4_leftRows.map Grid.ofRows
private theorem box5125_10_gram4_left_eq : splitChild? row5125Orientation.signs box5125_10_gram4_run0 0 0 10 11 (59529003198529) false = box5125_10_gram4_left := by decide +kernel

private def box5125_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_10_gram4_run0 0 0 10 11 (59529003198529) true).map Grid.toRows)
private def box5125_10_gram4_right : Option (Grid 12) := box5125_10_gram4_rightRows.map Grid.ofRows
private theorem box5125_10_gram4_right_eq : splitChild? row5125Orientation.signs box5125_10_gram4_run0 0 0 10 11 (59529003198529) true = box5125_10_gram4_right := by decide +kernel

private def box5125_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram4_left.bind (run row5125Orientation.signs 2 0x76b9b7a9))).map Grid.toRows)
private def box5125_10_gram5_run0 : Option (Grid 12) := box5125_10_gram5_run0Rows.map Grid.ofRows
private theorem box5125_10_gram5_run0_eq : (box5125_10_gram4_left.bind (run row5125Orientation.signs 2 0x76b9b7a9)) = box5125_10_gram5_run0 := by decide +kernel

private theorem box5125_10_gram5_run : box5125_10_gram4_left.bind (run row5125Orientation.signs 2 0x76b9b7a9) = box5125_10_gram5_run0 :=
  box5125_10_gram5_run0_eq

def box5125_10_gram5 : Tree 12 := .close 2 0x76b9b7a9
private theorem box5125_10_gram5_checked : box5125_10_gram5.checkToFrom row5125Orientation.signs (fun _ => false) box5125_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box5125_10_gram5_run (by decide +kernel)

private def box5125_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram4_right.bind (run row5125Orientation.signs 8 0x937593655362324143b993b765974296b37696a576a5a675b365657376b964b9b7a9b4a9))).map Grid.toRows)
private def box5125_10_gram6_run0 : Option (Grid 12) := box5125_10_gram6_run0Rows.map Grid.ofRows
private theorem box5125_10_gram6_run0_eq : (box5125_10_gram4_right.bind (run row5125Orientation.signs 8 0x937593655362324143b993b765974296b37696a576a5a675b365657376b964b9b7a9b4a9)) = box5125_10_gram6_run0 := by decide +kernel

private def box5125_10_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram6_run0.bind (run row5125Orientation.signs 8 0x937593655362324143b993b765974296b37696a5))).map Grid.toRows)
private def box5125_10_gram6_run8 : Option (Grid 12) := box5125_10_gram6_run8Rows.map Grid.ofRows
private theorem box5125_10_gram6_run8_eq : (box5125_10_gram6_run0.bind (run row5125Orientation.signs 8 0x937593655362324143b993b765974296b37696a5)) = box5125_10_gram6_run8 := by decide +kernel

private def box5125_10_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram6_run8.bind (run row5125Orientation.signs 2 0x93759365))).map Grid.toRows)
private def box5125_10_gram6_run16 : Option (Grid 12) := box5125_10_gram6_run16Rows.map Grid.ofRows
private theorem box5125_10_gram6_run16_eq : (box5125_10_gram6_run8.bind (run row5125Orientation.signs 2 0x93759365)) = box5125_10_gram6_run16 := by decide +kernel

private theorem box5125_10_gram6_run : box5125_10_gram4_right.bind (run row5125Orientation.signs 18 0x937593655362324143b993b765974296b37696a576a5a675b365657376b964b9b7a9b4a9) = box5125_10_gram6_run16 :=
  run_from_eq row5125Orientation.signs 8 10 0x937593655362324143b993b765974296b37696a576a5a675b365657376b964b9b7a9b4a9 box5125_10_gram6_run0_eq (run_from_eq row5125Orientation.signs 8 2 0x937593655362324143b993b765974296b37696a5 box5125_10_gram6_run8_eq (box5125_10_gram6_run16_eq))

def box5125_10_gram6 : Tree 12 := .close 18 0x937593655362324143b993b765974296b37696a576a5a675b365657376b964b9b7a9b4a9
private theorem box5125_10_gram6_checked : box5125_10_gram6.checkToFrom row5125Orientation.signs (fun _ => false) box5125_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box5125_10_gram6_run (by decide +kernel)

def box5125_10_gram4 : Tree 12 := .split 3 0x76a5659776b9 10 11 (59529003198529) box5125_10_gram5 box5125_10_gram6
private theorem box5125_10_gram4_checked : box5125_10_gram4.checkToFrom row5125Orientation.signs (fun _ => false) box5125_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box5125_10_gram4_run box5125_10_gram4_left_eq box5125_10_gram4_right_eq box5125_10_gram5_checked box5125_10_gram6_checked

def box5125_10_gram2 : Tree 12 := .split 2 0xb7a5b5a9 6 9 (-161990188302143) box5125_10_gram3 box5125_10_gram4
private theorem box5125_10_gram2_checked : box5125_10_gram2.checkToFrom row5125Orientation.signs (fun _ => false) box5125_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box5125_10_gram2_run box5125_10_gram2_left_eq box5125_10_gram2_right_eq box5125_10_gram3_checked box5125_10_gram4_checked

private def box5125_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram1_right.bind (run row5125Orientation.signs 8 0x2174216371323241429574a954a9a4b854b7ba75b7a9b4a9))).map Grid.toRows)
private def box5125_10_gram7_run0 : Option (Grid 12) := box5125_10_gram7_run0Rows.map Grid.ofRows
private theorem box5125_10_gram7_run0_eq : (box5125_10_gram1_right.bind (run row5125Orientation.signs 8 0x2174216371323241429574a954a9a4b854b7ba75b7a9b4a9)) = box5125_10_gram7_run0 := by decide +kernel

private def box5125_10_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram7_run0.bind (run row5125Orientation.signs 4 0x2174216371323241))).map Grid.toRows)
private def box5125_10_gram7_run8 : Option (Grid 12) := box5125_10_gram7_run8Rows.map Grid.ofRows
private theorem box5125_10_gram7_run8_eq : (box5125_10_gram7_run0.bind (run row5125Orientation.signs 4 0x2174216371323241)) = box5125_10_gram7_run8 := by decide +kernel

private theorem box5125_10_gram7_run : box5125_10_gram1_right.bind (run row5125Orientation.signs 12 0x2174216371323241429574a954a9a4b854b7ba75b7a9b4a9) = box5125_10_gram7_run8 :=
  run_from_eq row5125Orientation.signs 8 4 0x2174216371323241429574a954a9a4b854b7ba75b7a9b4a9 box5125_10_gram7_run0_eq (box5125_10_gram7_run8_eq)

def box5125_10_gram7 : Tree 12 := .close 12 0x2174216371323241429574a954a9a4b854b7ba75b7a9b4a9
private theorem box5125_10_gram7_checked : box5125_10_gram7.checkToFrom row5125Orientation.signs (fun _ => false) box5125_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box5125_10_gram7_run (by decide +kernel)

def box5125_10_gram1 : Tree 12 := .split 18 0x4210213032103261932121303210326121303210326121303210a6959365326121303210 10 11 (94652287532808) box5125_10_gram2 box5125_10_gram7
private theorem box5125_10_gram1_checked : box5125_10_gram1.checkToFrom row5125Orientation.signs (fun _ => false) box5125_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box5125_10_gram1_run box5125_10_gram1_left_eq box5125_10_gram1_right_eq box5125_10_gram2_checked box5125_10_gram7_checked

private def box5125_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram0_right.bind (run row5125Orientation.signs 8 0x76212130421032106032326121303210326121303210326121303210326121303210))).map Grid.toRows)
private def box5125_10_gram8_run0 : Option (Grid 12) := box5125_10_gram8_run0Rows.map Grid.ofRows
private theorem box5125_10_gram8_run0_eq : (box5125_10_gram0_right.bind (run row5125Orientation.signs 8 0x76212130421032106032326121303210326121303210326121303210326121303210)) = box5125_10_gram8_run0 := by decide +kernel

private def box5125_10_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram8_run0.bind (run row5125Orientation.signs 8 0x762121304210321060323261213032103261))).map Grid.toRows)
private def box5125_10_gram8_run8 : Option (Grid 12) := box5125_10_gram8_run8Rows.map Grid.ofRows
private theorem box5125_10_gram8_run8_eq : (box5125_10_gram8_run0.bind (run row5125Orientation.signs 8 0x762121304210321060323261213032103261)) = box5125_10_gram8_run8 := by decide +kernel

private def box5125_10_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram8_run8.bind (run row5125Orientation.signs 1 0x7621))).map Grid.toRows)
private def box5125_10_gram8_run16 : Option (Grid 12) := box5125_10_gram8_run16Rows.map Grid.ofRows
private theorem box5125_10_gram8_run16_eq : (box5125_10_gram8_run8.bind (run row5125Orientation.signs 1 0x7621)) = box5125_10_gram8_run16 := by decide +kernel

private theorem box5125_10_gram8_run : box5125_10_gram0_right.bind (run row5125Orientation.signs 17 0x76212130421032106032326121303210326121303210326121303210326121303210) = box5125_10_gram8_run16 :=
  run_from_eq row5125Orientation.signs 8 9 0x76212130421032106032326121303210326121303210326121303210326121303210 box5125_10_gram8_run0_eq (run_from_eq row5125Orientation.signs 8 1 0x762121304210321060323261213032103261 box5125_10_gram8_run8_eq (box5125_10_gram8_run16_eq))

private def box5125_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_10_gram8_run16 0 0 10 11 (94652287532808) false).map Grid.toRows)
private def box5125_10_gram8_left : Option (Grid 12) := box5125_10_gram8_leftRows.map Grid.ofRows
private theorem box5125_10_gram8_left_eq : splitChild? row5125Orientation.signs box5125_10_gram8_run16 0 0 10 11 (94652287532808) false = box5125_10_gram8_left := by decide +kernel

private def box5125_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_10_gram8_run16 0 0 10 11 (94652287532808) true).map Grid.toRows)
private def box5125_10_gram8_right : Option (Grid 12) := box5125_10_gram8_rightRows.map Grid.ofRows
private theorem box5125_10_gram8_right_eq : splitChild? row5125Orientation.signs box5125_10_gram8_run16 0 0 10 11 (94652287532808) true = box5125_10_gram8_right := by decide +kernel

private def box5125_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram8_left.bind (run row5125Orientation.signs 1 0xb7a5))).map Grid.toRows)
private def box5125_10_gram9_run0 : Option (Grid 12) := box5125_10_gram9_run0Rows.map Grid.ofRows
private theorem box5125_10_gram9_run0_eq : (box5125_10_gram8_left.bind (run row5125Orientation.signs 1 0xb7a5)) = box5125_10_gram9_run0 := by decide +kernel

private theorem box5125_10_gram9_run : box5125_10_gram8_left.bind (run row5125Orientation.signs 1 0xb7a5) = box5125_10_gram9_run0 :=
  box5125_10_gram9_run0_eq

private def box5125_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_10_gram9_run0 0 0 6 9 (-70267208676881) false).map Grid.toRows)
private def box5125_10_gram9_left : Option (Grid 12) := box5125_10_gram9_leftRows.map Grid.ofRows
private theorem box5125_10_gram9_left_eq : splitChild? row5125Orientation.signs box5125_10_gram9_run0 0 0 6 9 (-70267208676881) false = box5125_10_gram9_left := by decide +kernel

private def box5125_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_10_gram9_run0 0 0 6 9 (-70267208676881) true).map Grid.toRows)
private def box5125_10_gram9_right : Option (Grid 12) := box5125_10_gram9_rightRows.map Grid.ofRows
private theorem box5125_10_gram9_right_eq : splitChild? row5125Orientation.signs box5125_10_gram9_run0 0 0 6 9 (-70267208676881) true = box5125_10_gram9_right := by decide +kernel

private def box5125_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram9_left.bind (run row5125Orientation.signs 2 0xa697a695))).map Grid.toRows)
private def box5125_10_gram10_run0 : Option (Grid 12) := box5125_10_gram10_run0Rows.map Grid.ofRows
private theorem box5125_10_gram10_run0_eq : (box5125_10_gram9_left.bind (run row5125Orientation.signs 2 0xa697a695)) = box5125_10_gram10_run0 := by decide +kernel

private theorem box5125_10_gram10_run : box5125_10_gram9_left.bind (run row5125Orientation.signs 2 0xa697a695) = box5125_10_gram10_run0 :=
  box5125_10_gram10_run0_eq

private def box5125_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_10_gram10_run0 0 0 10 11 (59529003198529) false).map Grid.toRows)
private def box5125_10_gram10_left : Option (Grid 12) := box5125_10_gram10_leftRows.map Grid.ofRows
private theorem box5125_10_gram10_left_eq : splitChild? row5125Orientation.signs box5125_10_gram10_run0 0 0 10 11 (59529003198529) false = box5125_10_gram10_left := by decide +kernel

private def box5125_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_10_gram10_run0 0 0 10 11 (59529003198529) true).map Grid.toRows)
private def box5125_10_gram10_right : Option (Grid 12) := box5125_10_gram10_rightRows.map Grid.ofRows
private theorem box5125_10_gram10_right_eq : splitChild? row5125Orientation.signs box5125_10_gram10_run0 0 0 10 11 (59529003198529) true = box5125_10_gram10_right := by decide +kernel

private def box5125_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram10_left.bind (run row5125Orientation.signs 8 0xa094a07490749063a461a031403143b993a7a487a1b6a396b365b165b1945194917471646473b17374b964b965a993a7b48791a6a396a196b3769376917487ba96baa6b976b9b7a9b5a9b7a5))).map Grid.toRows)
private def box5125_10_gram11_run0 : Option (Grid 12) := box5125_10_gram11_run0Rows.map Grid.ofRows
private theorem box5125_10_gram11_run0_eq : (box5125_10_gram10_left.bind (run row5125Orientation.signs 8 0xa094a07490749063a461a031403143b993a7a487a1b6a396b365b165b1945194917471646473b17374b964b965a993a7b48791a6a396a196b3769376917487ba96baa6b976b9b7a9b5a9b7a5)) = box5125_10_gram11_run0 := by decide +kernel

private def box5125_10_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram11_run0.bind (run row5125Orientation.signs 8 0xa094a07490749063a461a031403143b993a7a487a1b6a396b365b165b1945194917471646473b17374b964b965a993a7b48791a6a396a196b3769376))).map Grid.toRows)
private def box5125_10_gram11_run8 : Option (Grid 12) := box5125_10_gram11_run8Rows.map Grid.ofRows
private theorem box5125_10_gram11_run8_eq : (box5125_10_gram11_run0.bind (run row5125Orientation.signs 8 0xa094a07490749063a461a031403143b993a7a487a1b6a396b365b165b1945194917471646473b17374b964b965a993a7b48791a6a396a196b3769376)) = box5125_10_gram11_run8 := by decide +kernel

private def box5125_10_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram11_run8.bind (run row5125Orientation.signs 8 0xa094a07490749063a461a031403143b993a7a487a1b6a396b365b165b1945194917471646473b17374b964b9))).map Grid.toRows)
private def box5125_10_gram11_run16 : Option (Grid 12) := box5125_10_gram11_run16Rows.map Grid.ofRows
private theorem box5125_10_gram11_run16_eq : (box5125_10_gram11_run8.bind (run row5125Orientation.signs 8 0xa094a07490749063a461a031403143b993a7a487a1b6a396b365b165b1945194917471646473b17374b964b9)) = box5125_10_gram11_run16 := by decide +kernel

private def box5125_10_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram11_run16.bind (run row5125Orientation.signs 8 0xa094a07490749063a461a031403143b993a7a487a1b6a396b365b165))).map Grid.toRows)
private def box5125_10_gram11_run24 : Option (Grid 12) := box5125_10_gram11_run24Rows.map Grid.ofRows
private theorem box5125_10_gram11_run24_eq : (box5125_10_gram11_run16.bind (run row5125Orientation.signs 8 0xa094a07490749063a461a031403143b993a7a487a1b6a396b365b165)) = box5125_10_gram11_run24 := by decide +kernel

private def box5125_10_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram11_run24.bind (run row5125Orientation.signs 6 0xa094a07490749063a461a031))).map Grid.toRows)
private def box5125_10_gram11_run32 : Option (Grid 12) := box5125_10_gram11_run32Rows.map Grid.ofRows
private theorem box5125_10_gram11_run32_eq : (box5125_10_gram11_run24.bind (run row5125Orientation.signs 6 0xa094a07490749063a461a031)) = box5125_10_gram11_run32 := by decide +kernel

private theorem box5125_10_gram11_run : box5125_10_gram10_left.bind (run row5125Orientation.signs 38 0xa094a07490749063a461a031403143b993a7a487a1b6a396b365b165b1945194917471646473b17374b964b965a993a7b48791a6a396a196b3769376917487ba96baa6b976b9b7a9b5a9b7a5) = box5125_10_gram11_run32 :=
  run_from_eq row5125Orientation.signs 8 30 0xa094a07490749063a461a031403143b993a7a487a1b6a396b365b165b1945194917471646473b17374b964b965a993a7b48791a6a396a196b3769376917487ba96baa6b976b9b7a9b5a9b7a5 box5125_10_gram11_run0_eq (run_from_eq row5125Orientation.signs 8 22 0xa094a07490749063a461a031403143b993a7a487a1b6a396b365b165b1945194917471646473b17374b964b965a993a7b48791a6a396a196b3769376 box5125_10_gram11_run8_eq (run_from_eq row5125Orientation.signs 8 14 0xa094a07490749063a461a031403143b993a7a487a1b6a396b365b165b1945194917471646473b17374b964b9 box5125_10_gram11_run16_eq (run_from_eq row5125Orientation.signs 8 6 0xa094a07490749063a461a031403143b993a7a487a1b6a396b365b165 box5125_10_gram11_run24_eq (box5125_10_gram11_run32_eq))))

def box5125_10_gram11 : Tree 12 := .close 38 0xa094a07490749063a461a031403143b993a7a487a1b6a396b365b165b1945194917471646473b17374b964b965a993a7b48791a6a396a196b3769376917487ba96baa6b976b9b7a9b5a9b7a5
private theorem box5125_10_gram11_checked : box5125_10_gram11.checkToFrom row5125Orientation.signs (fun _ => false) box5125_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box5125_10_gram11_run (by decide +kernel)

private def box5125_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram10_right.bind (run row5125Orientation.signs 3 0xa6b9b7a9b4a9))).map Grid.toRows)
private def box5125_10_gram12_run0 : Option (Grid 12) := box5125_10_gram12_run0Rows.map Grid.ofRows
private theorem box5125_10_gram12_run0_eq : (box5125_10_gram10_right.bind (run row5125Orientation.signs 3 0xa6b9b7a9b4a9)) = box5125_10_gram12_run0 := by decide +kernel

private theorem box5125_10_gram12_run : box5125_10_gram10_right.bind (run row5125Orientation.signs 3 0xa6b9b7a9b4a9) = box5125_10_gram12_run0 :=
  box5125_10_gram12_run0_eq

private def box5125_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_10_gram12_run0 0 0 6 9 (-93197953583197) false).map Grid.toRows)
private def box5125_10_gram12_left : Option (Grid 12) := box5125_10_gram12_leftRows.map Grid.ofRows
private theorem box5125_10_gram12_left_eq : splitChild? row5125Orientation.signs box5125_10_gram12_run0 0 0 6 9 (-93197953583197) false = box5125_10_gram12_left := by decide +kernel

private def box5125_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_10_gram12_run0 0 0 6 9 (-93197953583197) true).map Grid.toRows)
private def box5125_10_gram12_right : Option (Grid 12) := box5125_10_gram12_rightRows.map Grid.ofRows
private theorem box5125_10_gram12_right_eq : splitChild? row5125Orientation.signs box5125_10_gram12_run0 0 0 6 9 (-93197953583197) true = box5125_10_gram12_right := by decide +kernel

private def box5125_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram12_left.bind (run row5125Orientation.signs 8 0x6421427064306420431042104072403143b993a7b396a396429692a5a26593a76597a39693767063a6b976b964b976a9a695))).map Grid.toRows)
private def box5125_10_gram13_run0 : Option (Grid 12) := box5125_10_gram13_run0Rows.map Grid.ofRows
private theorem box5125_10_gram13_run0_eq : (box5125_10_gram12_left.bind (run row5125Orientation.signs 8 0x6421427064306420431042104072403143b993a7b396a396429692a5a26593a76597a39693767063a6b976b964b976a9a695)) = box5125_10_gram13_run0 := by decide +kernel

private def box5125_10_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram13_run0.bind (run row5125Orientation.signs 8 0x6421427064306420431042104072403143b993a7b396a396429692a5a26593a76597))).map Grid.toRows)
private def box5125_10_gram13_run8 : Option (Grid 12) := box5125_10_gram13_run8Rows.map Grid.ofRows
private theorem box5125_10_gram13_run8_eq : (box5125_10_gram13_run0.bind (run row5125Orientation.signs 8 0x6421427064306420431042104072403143b993a7b396a396429692a5a26593a76597)) = box5125_10_gram13_run8 := by decide +kernel

private def box5125_10_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram13_run8.bind (run row5125Orientation.signs 8 0x6421427064306420431042104072403143b9))).map Grid.toRows)
private def box5125_10_gram13_run16 : Option (Grid 12) := box5125_10_gram13_run16Rows.map Grid.ofRows
private theorem box5125_10_gram13_run16_eq : (box5125_10_gram13_run8.bind (run row5125Orientation.signs 8 0x6421427064306420431042104072403143b9)) = box5125_10_gram13_run16 := by decide +kernel

private def box5125_10_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram13_run16.bind (run row5125Orientation.signs 1 0x6421))).map Grid.toRows)
private def box5125_10_gram13_run24 : Option (Grid 12) := box5125_10_gram13_run24Rows.map Grid.ofRows
private theorem box5125_10_gram13_run24_eq : (box5125_10_gram13_run16.bind (run row5125Orientation.signs 1 0x6421)) = box5125_10_gram13_run24 := by decide +kernel

private theorem box5125_10_gram13_run : box5125_10_gram12_left.bind (run row5125Orientation.signs 25 0x6421427064306420431042104072403143b993a7b396a396429692a5a26593a76597a39693767063a6b976b964b976a9a695) = box5125_10_gram13_run24 :=
  run_from_eq row5125Orientation.signs 8 17 0x6421427064306420431042104072403143b993a7b396a396429692a5a26593a76597a39693767063a6b976b964b976a9a695 box5125_10_gram13_run0_eq (run_from_eq row5125Orientation.signs 8 9 0x6421427064306420431042104072403143b993a7b396a396429692a5a26593a76597 box5125_10_gram13_run8_eq (run_from_eq row5125Orientation.signs 8 1 0x6421427064306420431042104072403143b9 box5125_10_gram13_run16_eq (box5125_10_gram13_run24_eq)))

def box5125_10_gram13 : Tree 12 := .close 25 0x6421427064306420431042104072403143b993a7b396a396429692a5a26593a76597a39693767063a6b976b964b976a9a695
private theorem box5125_10_gram13_checked : box5125_10_gram13.checkToFrom row5125Orientation.signs (fun _ => false) box5125_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box5125_10_gram13_run (by decide +kernel)

private def box5125_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram12_right.bind (run row5125Orientation.signs 8 0x403193b7b396437193b7b396716376b965a993b7))).map Grid.toRows)
private def box5125_10_gram14_run0 : Option (Grid 12) := box5125_10_gram14_run0Rows.map Grid.ofRows
private theorem box5125_10_gram14_run0_eq : (box5125_10_gram12_right.bind (run row5125Orientation.signs 8 0x403193b7b396437193b7b396716376b965a993b7)) = box5125_10_gram14_run0 := by decide +kernel

private def box5125_10_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram14_run0.bind (run row5125Orientation.signs 2 0x403193b7))).map Grid.toRows)
private def box5125_10_gram14_run8 : Option (Grid 12) := box5125_10_gram14_run8Rows.map Grid.ofRows
private theorem box5125_10_gram14_run8_eq : (box5125_10_gram14_run0.bind (run row5125Orientation.signs 2 0x403193b7)) = box5125_10_gram14_run8 := by decide +kernel

private theorem box5125_10_gram14_run : box5125_10_gram12_right.bind (run row5125Orientation.signs 10 0x403193b7b396437193b7b396716376b965a993b7) = box5125_10_gram14_run8 :=
  run_from_eq row5125Orientation.signs 8 2 0x403193b7b396437193b7b396716376b965a993b7 box5125_10_gram14_run0_eq (box5125_10_gram14_run8_eq)

private def box5125_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_10_gram14_run8 0 0 10 11 (77090645365668) false).map Grid.toRows)
private def box5125_10_gram14_left : Option (Grid 12) := box5125_10_gram14_leftRows.map Grid.ofRows
private theorem box5125_10_gram14_left_eq : splitChild? row5125Orientation.signs box5125_10_gram14_run8 0 0 10 11 (77090645365668) false = box5125_10_gram14_left := by decide +kernel

private def box5125_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_10_gram14_run8 0 0 10 11 (77090645365668) true).map Grid.toRows)
private def box5125_10_gram14_right : Option (Grid 12) := box5125_10_gram14_rightRows.map Grid.ofRows
private theorem box5125_10_gram14_right_eq : splitChild? row5125Orientation.signs box5125_10_gram14_run8 0 0 10 11 (77090645365668) true = box5125_10_gram14_right := by decide +kernel

private def box5125_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram14_left.bind (run row5125Orientation.signs 8 0x81658194519498ba548791a687b5987587ba86ba85baa6b9b7a9b5a9))).map Grid.toRows)
private def box5125_10_gram15_run0 : Option (Grid 12) := box5125_10_gram15_run0Rows.map Grid.ofRows
private theorem box5125_10_gram15_run0_eq : (box5125_10_gram14_left.bind (run row5125Orientation.signs 8 0x81658194519498ba548791a687b5987587ba86ba85baa6b9b7a9b5a9)) = box5125_10_gram15_run0 := by decide +kernel

private def box5125_10_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram15_run0.bind (run row5125Orientation.signs 6 0x81658194519498ba548791a6))).map Grid.toRows)
private def box5125_10_gram15_run8 : Option (Grid 12) := box5125_10_gram15_run8Rows.map Grid.ofRows
private theorem box5125_10_gram15_run8_eq : (box5125_10_gram15_run0.bind (run row5125Orientation.signs 6 0x81658194519498ba548791a6)) = box5125_10_gram15_run8 := by decide +kernel

private theorem box5125_10_gram15_run : box5125_10_gram14_left.bind (run row5125Orientation.signs 14 0x81658194519498ba548791a687b5987587ba86ba85baa6b9b7a9b5a9) = box5125_10_gram15_run8 :=
  run_from_eq row5125Orientation.signs 8 6 0x81658194519498ba548791a687b5987587ba86ba85baa6b9b7a9b5a9 box5125_10_gram15_run0_eq (box5125_10_gram15_run8_eq)

def box5125_10_gram15 : Tree 12 := .close 14 0x81658194519498ba548791a687b5987587ba86ba85baa6b9b7a9b5a9
private theorem box5125_10_gram15_checked : box5125_10_gram15.checkToFrom row5125Orientation.signs (fun _ => false) box5125_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box5125_10_gram15_run (by decide +kernel)

private def box5125_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram14_right.bind (run row5125Orientation.signs 8 0x70b6b076b0858065b094809450946074b0639063406380625062645243718271436198ba64b965a9b4a954a9a4b854b893b7b396819686b582b59875b26591746074716387ba85baa6b976b974b964b9b7a9b5a9b4a964a9a4b893b7b396a6b5))).map Grid.toRows)
private def box5125_10_gram16_run0 : Option (Grid 12) := box5125_10_gram16_run0Rows.map Grid.ofRows
private theorem box5125_10_gram16_run0_eq : (box5125_10_gram14_right.bind (run row5125Orientation.signs 8 0x70b6b076b0858065b094809450946074b0639063406380625062645243718271436198ba64b965a9b4a954a9a4b854b893b7b396819686b582b59875b26591746074716387ba85baa6b976b974b964b9b7a9b5a9b4a964a9a4b893b7b396a6b5)) = box5125_10_gram16_run0 := by decide +kernel

private def box5125_10_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram16_run0.bind (run row5125Orientation.signs 8 0x70b6b076b0858065b094809450946074b0639063406380625062645243718271436198ba64b965a9b4a954a9a4b854b893b7b396819686b582b59875b26591746074716387ba85baa6b976b974b964b9))).map Grid.toRows)
private def box5125_10_gram16_run8 : Option (Grid 12) := box5125_10_gram16_run8Rows.map Grid.ofRows
private theorem box5125_10_gram16_run8_eq : (box5125_10_gram16_run0.bind (run row5125Orientation.signs 8 0x70b6b076b0858065b094809450946074b0639063406380625062645243718271436198ba64b965a9b4a954a9a4b854b893b7b396819686b582b59875b26591746074716387ba85baa6b976b974b964b9)) = box5125_10_gram16_run8 := by decide +kernel

private def box5125_10_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram16_run8.bind (run row5125Orientation.signs 8 0x70b6b076b0858065b094809450946074b0639063406380625062645243718271436198ba64b965a9b4a954a9a4b854b893b7b396819686b582b59875b2659174))).map Grid.toRows)
private def box5125_10_gram16_run16 : Option (Grid 12) := box5125_10_gram16_run16Rows.map Grid.ofRows
private theorem box5125_10_gram16_run16_eq : (box5125_10_gram16_run8.bind (run row5125Orientation.signs 8 0x70b6b076b0858065b094809450946074b0639063406380625062645243718271436198ba64b965a9b4a954a9a4b854b893b7b396819686b582b59875b2659174)) = box5125_10_gram16_run16 := by decide +kernel

private def box5125_10_gram16_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram16_run16.bind (run row5125Orientation.signs 8 0x70b6b076b0858065b094809450946074b0639063406380625062645243718271436198ba64b965a9b4a954a9a4b854b8))).map Grid.toRows)
private def box5125_10_gram16_run24 : Option (Grid 12) := box5125_10_gram16_run24Rows.map Grid.ofRows
private theorem box5125_10_gram16_run24_eq : (box5125_10_gram16_run16.bind (run row5125Orientation.signs 8 0x70b6b076b0858065b094809450946074b0639063406380625062645243718271436198ba64b965a9b4a954a9a4b854b8)) = box5125_10_gram16_run24 := by decide +kernel

private def box5125_10_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram16_run24.bind (run row5125Orientation.signs 8 0x70b6b076b0858065b094809450946074b0639063406380625062645243718271))).map Grid.toRows)
private def box5125_10_gram16_run32 : Option (Grid 12) := box5125_10_gram16_run32Rows.map Grid.ofRows
private theorem box5125_10_gram16_run32_eq : (box5125_10_gram16_run24.bind (run row5125Orientation.signs 8 0x70b6b076b0858065b094809450946074b0639063406380625062645243718271)) = box5125_10_gram16_run32 := by decide +kernel

private def box5125_10_gram16_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram16_run32.bind (run row5125Orientation.signs 8 0x70b6b076b0858065b094809450946074))).map Grid.toRows)
private def box5125_10_gram16_run40 : Option (Grid 12) := box5125_10_gram16_run40Rows.map Grid.ofRows
private theorem box5125_10_gram16_run40_eq : (box5125_10_gram16_run32.bind (run row5125Orientation.signs 8 0x70b6b076b0858065b094809450946074)) = box5125_10_gram16_run40 := by decide +kernel

private theorem box5125_10_gram16_run : box5125_10_gram14_right.bind (run row5125Orientation.signs 48 0x70b6b076b0858065b094809450946074b0639063406380625062645243718271436198ba64b965a9b4a954a9a4b854b893b7b396819686b582b59875b26591746074716387ba85baa6b976b974b964b9b7a9b5a9b4a964a9a4b893b7b396a6b5) = box5125_10_gram16_run40 :=
  run_from_eq row5125Orientation.signs 8 40 0x70b6b076b0858065b094809450946074b0639063406380625062645243718271436198ba64b965a9b4a954a9a4b854b893b7b396819686b582b59875b26591746074716387ba85baa6b976b974b964b9b7a9b5a9b4a964a9a4b893b7b396a6b5 box5125_10_gram16_run0_eq (run_from_eq row5125Orientation.signs 8 32 0x70b6b076b0858065b094809450946074b0639063406380625062645243718271436198ba64b965a9b4a954a9a4b854b893b7b396819686b582b59875b26591746074716387ba85baa6b976b974b964b9 box5125_10_gram16_run8_eq (run_from_eq row5125Orientation.signs 8 24 0x70b6b076b0858065b094809450946074b0639063406380625062645243718271436198ba64b965a9b4a954a9a4b854b893b7b396819686b582b59875b2659174 box5125_10_gram16_run16_eq (run_from_eq row5125Orientation.signs 8 16 0x70b6b076b0858065b094809450946074b0639063406380625062645243718271436198ba64b965a9b4a954a9a4b854b8 box5125_10_gram16_run24_eq (run_from_eq row5125Orientation.signs 8 8 0x70b6b076b0858065b094809450946074b0639063406380625062645243718271 box5125_10_gram16_run32_eq (box5125_10_gram16_run40_eq)))))

def box5125_10_gram16 : Tree 12 := .close 48 0x70b6b076b0858065b094809450946074b0639063406380625062645243718271436198ba64b965a9b4a954a9a4b854b893b7b396819686b582b59875b26591746074716387ba85baa6b976b974b964b9b7a9b5a9b4a964a9a4b893b7b396a6b5
private theorem box5125_10_gram16_checked : box5125_10_gram16.checkToFrom row5125Orientation.signs (fun _ => false) box5125_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box5125_10_gram16_run (by decide +kernel)

def box5125_10_gram14 : Tree 12 := .split 10 0x403193b7b396437193b7b396716376b965a993b7 10 11 (77090645365668) box5125_10_gram15 box5125_10_gram16
private theorem box5125_10_gram14_checked : box5125_10_gram14.checkToFrom row5125Orientation.signs (fun _ => false) box5125_10_gram12_right = true :=
  Tree.checkToFrom_split_eq box5125_10_gram14_run box5125_10_gram14_left_eq box5125_10_gram14_right_eq box5125_10_gram15_checked box5125_10_gram16_checked

def box5125_10_gram12 : Tree 12 := .split 3 0xa6b9b7a9b4a9 6 9 (-93197953583197) box5125_10_gram13 box5125_10_gram14
private theorem box5125_10_gram12_checked : box5125_10_gram12.checkToFrom row5125Orientation.signs (fun _ => false) box5125_10_gram10_right = true :=
  Tree.checkToFrom_split_eq box5125_10_gram12_run box5125_10_gram12_left_eq box5125_10_gram12_right_eq box5125_10_gram13_checked box5125_10_gram14_checked

def box5125_10_gram10 : Tree 12 := .split 2 0xa697a695 10 11 (59529003198529) box5125_10_gram11 box5125_10_gram12
private theorem box5125_10_gram10_checked : box5125_10_gram10.checkToFrom row5125Orientation.signs (fun _ => false) box5125_10_gram9_left = true :=
  Tree.checkToFrom_split_eq box5125_10_gram10_run box5125_10_gram10_left_eq box5125_10_gram10_right_eq box5125_10_gram11_checked box5125_10_gram12_checked

private def box5125_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram9_right.bind (run row5125Orientation.signs 4 0xa196a6b9a6979163))).map Grid.toRows)
private def box5125_10_gram17_run0 : Option (Grid 12) := box5125_10_gram17_run0Rows.map Grid.ofRows
private theorem box5125_10_gram17_run0_eq : (box5125_10_gram9_right.bind (run row5125Orientation.signs 4 0xa196a6b9a6979163)) = box5125_10_gram17_run0 := by decide +kernel

private theorem box5125_10_gram17_run : box5125_10_gram9_right.bind (run row5125Orientation.signs 4 0xa196a6b9a6979163) = box5125_10_gram17_run0 :=
  box5125_10_gram17_run0_eq

private def box5125_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_10_gram17_run0 0 0 10 11 (59529003198529) false).map Grid.toRows)
private def box5125_10_gram17_left : Option (Grid 12) := box5125_10_gram17_leftRows.map Grid.ofRows
private theorem box5125_10_gram17_left_eq : splitChild? row5125Orientation.signs box5125_10_gram17_run0 0 0 10 11 (59529003198529) false = box5125_10_gram17_left := by decide +kernel

private def box5125_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_10_gram17_run0 0 0 10 11 (59529003198529) true).map Grid.toRows)
private def box5125_10_gram17_right : Option (Grid 12) := box5125_10_gram17_rightRows.map Grid.ofRows
private theorem box5125_10_gram17_right_eq : splitChild? row5125Orientation.signs box5125_10_gram17_run0 0 0 10 11 (59529003198529) true = box5125_10_gram17_right := by decide +kernel

private def box5125_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram17_left.bind (run row5125Orientation.signs 8 0xa48774b9b48782b587ba85bab7a9b5a9b7a5))).map Grid.toRows)
private def box5125_10_gram18_run0 : Option (Grid 12) := box5125_10_gram18_run0Rows.map Grid.ofRows
private theorem box5125_10_gram18_run0_eq : (box5125_10_gram17_left.bind (run row5125Orientation.signs 8 0xa48774b9b48782b587ba85bab7a9b5a9b7a5)) = box5125_10_gram18_run0 := by decide +kernel

private def box5125_10_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram18_run0.bind (run row5125Orientation.signs 1 0xa487))).map Grid.toRows)
private def box5125_10_gram18_run8 : Option (Grid 12) := box5125_10_gram18_run8Rows.map Grid.ofRows
private theorem box5125_10_gram18_run8_eq : (box5125_10_gram18_run0.bind (run row5125Orientation.signs 1 0xa487)) = box5125_10_gram18_run8 := by decide +kernel

private theorem box5125_10_gram18_run : box5125_10_gram17_left.bind (run row5125Orientation.signs 9 0xa48774b9b48782b587ba85bab7a9b5a9b7a5) = box5125_10_gram18_run8 :=
  run_from_eq row5125Orientation.signs 8 1 0xa48774b9b48782b587ba85bab7a9b5a9b7a5 box5125_10_gram18_run0_eq (box5125_10_gram18_run8_eq)

private def box5125_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_10_gram18_run8 0 0 6 9 (-47336463770566) false).map Grid.toRows)
private def box5125_10_gram18_left : Option (Grid 12) := box5125_10_gram18_leftRows.map Grid.ofRows
private theorem box5125_10_gram18_left_eq : splitChild? row5125Orientation.signs box5125_10_gram18_run8 0 0 6 9 (-47336463770566) false = box5125_10_gram18_left := by decide +kernel

private def box5125_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_10_gram18_run8 0 0 6 9 (-47336463770566) true).map Grid.toRows)
private def box5125_10_gram18_right : Option (Grid 12) := box5125_10_gram18_rightRows.map Grid.ofRows
private theorem box5125_10_gram18_right_eq : splitChild? row5125Orientation.signs box5125_10_gram18_run8 0 0 6 9 (-47336463770566) true = box5125_10_gram18_right := by decide +kernel

private def box5125_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram18_left.bind (run row5125Orientation.signs 8 0xb176b153b396b194519465a9b1a993a791a6a396a196a6b976b964b993b79163))).map Grid.toRows)
private def box5125_10_gram19_run0 : Option (Grid 12) := box5125_10_gram19_run0Rows.map Grid.ofRows
private theorem box5125_10_gram19_run0_eq : (box5125_10_gram18_left.bind (run row5125Orientation.signs 8 0xb176b153b396b194519465a9b1a993a791a6a396a196a6b976b964b993b79163)) = box5125_10_gram19_run0 := by decide +kernel

private def box5125_10_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram19_run0.bind (run row5125Orientation.signs 8 0xb176b153b396b194519465a9b1a993a7))).map Grid.toRows)
private def box5125_10_gram19_run8 : Option (Grid 12) := box5125_10_gram19_run8Rows.map Grid.ofRows
private theorem box5125_10_gram19_run8_eq : (box5125_10_gram19_run0.bind (run row5125Orientation.signs 8 0xb176b153b396b194519465a9b1a993a7)) = box5125_10_gram19_run8 := by decide +kernel

private theorem box5125_10_gram19_run : box5125_10_gram18_left.bind (run row5125Orientation.signs 16 0xb176b153b396b194519465a9b1a993a791a6a396a196a6b976b964b993b79163) = box5125_10_gram19_run8 :=
  run_from_eq row5125Orientation.signs 8 8 0xb176b153b396b194519465a9b1a993a791a6a396a196a6b976b964b993b79163 box5125_10_gram19_run0_eq (box5125_10_gram19_run8_eq)

private def box5125_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_10_gram19_run8 0 0 10 11 (41967361031389) false).map Grid.toRows)
private def box5125_10_gram19_left : Option (Grid 12) := box5125_10_gram19_leftRows.map Grid.ofRows
private theorem box5125_10_gram19_left_eq : splitChild? row5125Orientation.signs box5125_10_gram19_run8 0 0 10 11 (41967361031389) false = box5125_10_gram19_left := by decide +kernel

private def box5125_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_10_gram19_run8 0 0 10 11 (41967361031389) true).map Grid.toRows)
private def box5125_10_gram19_right : Option (Grid 12) := box5125_10_gram19_rightRows.map Grid.ofRows
private theorem box5125_10_gram19_right_eq : splitChild? row5125Orientation.signs box5125_10_gram19_run8 0 0 10 11 (41967361031389) true = box5125_10_gram19_right := by decide +kernel

private def box5125_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram19_left.bind (run row5125Orientation.signs 8 0x916464a1a461a641a4b9b487a1b6b1a691a6b184817464738172827187baa6b976b9b7a9))).map Grid.toRows)
private def box5125_10_gram20_run0 : Option (Grid 12) := box5125_10_gram20_run0Rows.map Grid.ofRows
private theorem box5125_10_gram20_run0_eq : (box5125_10_gram19_left.bind (run row5125Orientation.signs 8 0x916464a1a461a641a4b9b487a1b6b1a691a6b184817464738172827187baa6b976b9b7a9)) = box5125_10_gram20_run0 := by decide +kernel

private def box5125_10_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram20_run0.bind (run row5125Orientation.signs 8 0x916464a1a461a641a4b9b487a1b6b1a691a6b184))).map Grid.toRows)
private def box5125_10_gram20_run8 : Option (Grid 12) := box5125_10_gram20_run8Rows.map Grid.ofRows
private theorem box5125_10_gram20_run8_eq : (box5125_10_gram20_run0.bind (run row5125Orientation.signs 8 0x916464a1a461a641a4b9b487a1b6b1a691a6b184)) = box5125_10_gram20_run8 := by decide +kernel

private def box5125_10_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram20_run8.bind (run row5125Orientation.signs 2 0x916464a1))).map Grid.toRows)
private def box5125_10_gram20_run16 : Option (Grid 12) := box5125_10_gram20_run16Rows.map Grid.ofRows
private theorem box5125_10_gram20_run16_eq : (box5125_10_gram20_run8.bind (run row5125Orientation.signs 2 0x916464a1)) = box5125_10_gram20_run16 := by decide +kernel

private theorem box5125_10_gram20_run : box5125_10_gram19_left.bind (run row5125Orientation.signs 18 0x916464a1a461a641a4b9b487a1b6b1a691a6b184817464738172827187baa6b976b9b7a9) = box5125_10_gram20_run16 :=
  run_from_eq row5125Orientation.signs 8 10 0x916464a1a461a641a4b9b487a1b6b1a691a6b184817464738172827187baa6b976b9b7a9 box5125_10_gram20_run0_eq (run_from_eq row5125Orientation.signs 8 2 0x916464a1a461a641a4b9b487a1b6b1a691a6b184 box5125_10_gram20_run8_eq (box5125_10_gram20_run16_eq))

def box5125_10_gram20 : Tree 12 := .close 18 0x916464a1a461a641a4b9b487a1b6b1a691a6b184817464738172827187baa6b976b9b7a9
private theorem box5125_10_gram20_checked : box5125_10_gram20.checkToFrom row5125Orientation.signs (fun _ => false) box5125_10_gram19_left = true :=
  Tree.checkToFrom_close_eq box5125_10_gram20_run (by decide +kernel)

private def box5125_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram19_right.bind (run row5125Orientation.signs 8 0x615265b151b8b1a8a1b651b6b1a68165b19491748174716387ba86ba85ba51baa6b976b974b9b7a9b5a9))).map Grid.toRows)
private def box5125_10_gram21_run0 : Option (Grid 12) := box5125_10_gram21_run0Rows.map Grid.ofRows
private theorem box5125_10_gram21_run0_eq : (box5125_10_gram19_right.bind (run row5125Orientation.signs 8 0x615265b151b8b1a8a1b651b6b1a68165b19491748174716387ba86ba85ba51baa6b976b974b9b7a9b5a9)) = box5125_10_gram21_run0 := by decide +kernel

private def box5125_10_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram21_run0.bind (run row5125Orientation.signs 8 0x615265b151b8b1a8a1b651b6b1a68165b19491748174716387ba))).map Grid.toRows)
private def box5125_10_gram21_run8 : Option (Grid 12) := box5125_10_gram21_run8Rows.map Grid.ofRows
private theorem box5125_10_gram21_run8_eq : (box5125_10_gram21_run0.bind (run row5125Orientation.signs 8 0x615265b151b8b1a8a1b651b6b1a68165b19491748174716387ba)) = box5125_10_gram21_run8 := by decide +kernel

private def box5125_10_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram21_run8.bind (run row5125Orientation.signs 5 0x615265b151b8b1a8a1b6))).map Grid.toRows)
private def box5125_10_gram21_run16 : Option (Grid 12) := box5125_10_gram21_run16Rows.map Grid.ofRows
private theorem box5125_10_gram21_run16_eq : (box5125_10_gram21_run8.bind (run row5125Orientation.signs 5 0x615265b151b8b1a8a1b6)) = box5125_10_gram21_run16 := by decide +kernel

private theorem box5125_10_gram21_run : box5125_10_gram19_right.bind (run row5125Orientation.signs 21 0x615265b151b8b1a8a1b651b6b1a68165b19491748174716387ba86ba85ba51baa6b976b974b9b7a9b5a9) = box5125_10_gram21_run16 :=
  run_from_eq row5125Orientation.signs 8 13 0x615265b151b8b1a8a1b651b6b1a68165b19491748174716387ba86ba85ba51baa6b976b974b9b7a9b5a9 box5125_10_gram21_run0_eq (run_from_eq row5125Orientation.signs 8 5 0x615265b151b8b1a8a1b651b6b1a68165b19491748174716387ba box5125_10_gram21_run8_eq (box5125_10_gram21_run16_eq))

def box5125_10_gram21 : Tree 12 := .close 21 0x615265b151b8b1a8a1b651b6b1a68165b19491748174716387ba86ba85ba51baa6b976b974b9b7a9b5a9
private theorem box5125_10_gram21_checked : box5125_10_gram21.checkToFrom row5125Orientation.signs (fun _ => false) box5125_10_gram19_right = true :=
  Tree.checkToFrom_close_eq box5125_10_gram21_run (by decide +kernel)

def box5125_10_gram19 : Tree 12 := .split 16 0xb176b153b396b194519465a9b1a993a791a6a396a196a6b976b964b993b79163 10 11 (41967361031389) box5125_10_gram20 box5125_10_gram21
private theorem box5125_10_gram19_checked : box5125_10_gram19.checkToFrom row5125Orientation.signs (fun _ => false) box5125_10_gram18_left = true :=
  Tree.checkToFrom_split_eq box5125_10_gram19_run box5125_10_gram19_left_eq box5125_10_gram19_right_eq box5125_10_gram20_checked box5125_10_gram21_checked

private def box5125_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram18_right.bind (run row5125Orientation.signs 8 0x531051ba53a7a387b1a6a695a375a175b165b184516250626052603283513251a34153415031652165a951a7a697a1758175837481746173714351624371762165a951a7617371635163a6b976b965b9a697a196))).map Grid.toRows)
private def box5125_10_gram22_run0 : Option (Grid 12) := box5125_10_gram22_run0Rows.map Grid.ofRows
private theorem box5125_10_gram22_run0_eq : (box5125_10_gram18_right.bind (run row5125Orientation.signs 8 0x531051ba53a7a387b1a6a695a375a175b165b184516250626052603283513251a34153415031652165a951a7a697a1758175837481746173714351624371762165a951a7617371635163a6b976b965b9a697a196)) = box5125_10_gram22_run0 := by decide +kernel

private def box5125_10_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram22_run0.bind (run row5125Orientation.signs 8 0x531051ba53a7a387b1a6a695a375a175b165b184516250626052603283513251a34153415031652165a951a7a697a1758175837481746173714351624371762165a951a7))).map Grid.toRows)
private def box5125_10_gram22_run8 : Option (Grid 12) := box5125_10_gram22_run8Rows.map Grid.ofRows
private theorem box5125_10_gram22_run8_eq : (box5125_10_gram22_run0.bind (run row5125Orientation.signs 8 0x531051ba53a7a387b1a6a695a375a175b165b184516250626052603283513251a34153415031652165a951a7a697a1758175837481746173714351624371762165a951a7)) = box5125_10_gram22_run8 := by decide +kernel

private def box5125_10_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram22_run8.bind (run row5125Orientation.signs 8 0x531051ba53a7a387b1a6a695a375a175b165b184516250626052603283513251a34153415031652165a951a7a697a17581758374))).map Grid.toRows)
private def box5125_10_gram22_run16 : Option (Grid 12) := box5125_10_gram22_run16Rows.map Grid.ofRows
private theorem box5125_10_gram22_run16_eq : (box5125_10_gram22_run8.bind (run row5125Orientation.signs 8 0x531051ba53a7a387b1a6a695a375a175b165b184516250626052603283513251a34153415031652165a951a7a697a17581758374)) = box5125_10_gram22_run16 := by decide +kernel

private def box5125_10_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram22_run16.bind (run row5125Orientation.signs 8 0x531051ba53a7a387b1a6a695a375a175b165b184516250626052603283513251a3415341))).map Grid.toRows)
private def box5125_10_gram22_run24 : Option (Grid 12) := box5125_10_gram22_run24Rows.map Grid.ofRows
private theorem box5125_10_gram22_run24_eq : (box5125_10_gram22_run16.bind (run row5125Orientation.signs 8 0x531051ba53a7a387b1a6a695a375a175b165b184516250626052603283513251a3415341)) = box5125_10_gram22_run24 := by decide +kernel

private def box5125_10_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram22_run24.bind (run row5125Orientation.signs 8 0x531051ba53a7a387b1a6a695a375a175b165b184))).map Grid.toRows)
private def box5125_10_gram22_run32 : Option (Grid 12) := box5125_10_gram22_run32Rows.map Grid.ofRows
private theorem box5125_10_gram22_run32_eq : (box5125_10_gram22_run24.bind (run row5125Orientation.signs 8 0x531051ba53a7a387b1a6a695a375a175b165b184)) = box5125_10_gram22_run32 := by decide +kernel

private def box5125_10_gram22_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram22_run32.bind (run row5125Orientation.signs 2 0x531051ba))).map Grid.toRows)
private def box5125_10_gram22_run40 : Option (Grid 12) := box5125_10_gram22_run40Rows.map Grid.ofRows
private theorem box5125_10_gram22_run40_eq : (box5125_10_gram22_run32.bind (run row5125Orientation.signs 2 0x531051ba)) = box5125_10_gram22_run40 := by decide +kernel

private theorem box5125_10_gram22_run : box5125_10_gram18_right.bind (run row5125Orientation.signs 42 0x531051ba53a7a387b1a6a695a375a175b165b184516250626052603283513251a34153415031652165a951a7a697a1758175837481746173714351624371762165a951a7617371635163a6b976b965b9a697a196) = box5125_10_gram22_run40 :=
  run_from_eq row5125Orientation.signs 8 34 0x531051ba53a7a387b1a6a695a375a175b165b184516250626052603283513251a34153415031652165a951a7a697a1758175837481746173714351624371762165a951a7617371635163a6b976b965b9a697a196 box5125_10_gram22_run0_eq (run_from_eq row5125Orientation.signs 8 26 0x531051ba53a7a387b1a6a695a375a175b165b184516250626052603283513251a34153415031652165a951a7a697a1758175837481746173714351624371762165a951a7 box5125_10_gram22_run8_eq (run_from_eq row5125Orientation.signs 8 18 0x531051ba53a7a387b1a6a695a375a175b165b184516250626052603283513251a34153415031652165a951a7a697a17581758374 box5125_10_gram22_run16_eq (run_from_eq row5125Orientation.signs 8 10 0x531051ba53a7a387b1a6a695a375a175b165b184516250626052603283513251a3415341 box5125_10_gram22_run24_eq (run_from_eq row5125Orientation.signs 8 2 0x531051ba53a7a387b1a6a695a375a175b165b184 box5125_10_gram22_run32_eq (box5125_10_gram22_run40_eq)))))

def box5125_10_gram22 : Tree 12 := .close 42 0x531051ba53a7a387b1a6a695a375a175b165b184516250626052603283513251a34153415031652165a951a7a697a1758175837481746173714351624371762165a951a7617371635163a6b976b965b9a697a196
private theorem box5125_10_gram22_checked : box5125_10_gram22.checkToFrom row5125Orientation.signs (fun _ => false) box5125_10_gram18_right = true :=
  Tree.checkToFrom_close_eq box5125_10_gram22_run (by decide +kernel)

def box5125_10_gram18 : Tree 12 := .split 9 0xa48774b9b48782b587ba85bab7a9b5a9b7a5 6 9 (-47336463770566) box5125_10_gram19 box5125_10_gram22
private theorem box5125_10_gram18_checked : box5125_10_gram18.checkToFrom row5125Orientation.signs (fun _ => false) box5125_10_gram17_left = true :=
  Tree.checkToFrom_split_eq box5125_10_gram18_run box5125_10_gram18_left_eq box5125_10_gram18_right_eq box5125_10_gram19_checked box5125_10_gram22_checked

private def box5125_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram17_right.bind (run row5125Orientation.signs 8 0x64314031617343717163a6b976b9b7a9b4a9b1a9))).map Grid.toRows)
private def box5125_10_gram23_run0 : Option (Grid 12) := box5125_10_gram23_run0Rows.map Grid.ofRows
private theorem box5125_10_gram23_run0_eq : (box5125_10_gram17_right.bind (run row5125Orientation.signs 8 0x64314031617343717163a6b976b9b7a9b4a9b1a9)) = box5125_10_gram23_run0 := by decide +kernel

private def box5125_10_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram23_run0.bind (run row5125Orientation.signs 2 0x64314031))).map Grid.toRows)
private def box5125_10_gram23_run8 : Option (Grid 12) := box5125_10_gram23_run8Rows.map Grid.ofRows
private theorem box5125_10_gram23_run8_eq : (box5125_10_gram23_run0.bind (run row5125Orientation.signs 2 0x64314031)) = box5125_10_gram23_run8 := by decide +kernel

private theorem box5125_10_gram23_run : box5125_10_gram17_right.bind (run row5125Orientation.signs 10 0x64314031617343717163a6b976b9b7a9b4a9b1a9) = box5125_10_gram23_run8 :=
  run_from_eq row5125Orientation.signs 8 2 0x64314031617343717163a6b976b9b7a9b4a9b1a9 box5125_10_gram23_run0_eq (box5125_10_gram23_run8_eq)

private def box5125_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_10_gram23_run8 0 0 6 9 (-47336463770566) false).map Grid.toRows)
private def box5125_10_gram23_left : Option (Grid 12) := box5125_10_gram23_leftRows.map Grid.ofRows
private theorem box5125_10_gram23_left_eq : splitChild? row5125Orientation.signs box5125_10_gram23_run8 0 0 6 9 (-47336463770566) false = box5125_10_gram23_left := by decide +kernel

private def box5125_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_10_gram23_run8 0 0 6 9 (-47336463770566) true).map Grid.toRows)
private def box5125_10_gram23_right : Option (Grid 12) := box5125_10_gram23_rightRows.map Grid.ofRows
private theorem box5125_10_gram23_right_eq : splitChild? row5125Orientation.signs box5125_10_gram23_run8 0 0 6 9 (-47336463770566) true = box5125_10_gram23_right := by decide +kernel

private def box5125_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram23_left.bind (run row5125Orientation.signs 8 0x603232612130321064b9a69732617621))).map Grid.toRows)
private def box5125_10_gram24_run0 : Option (Grid 12) := box5125_10_gram24_run0Rows.map Grid.ofRows
private theorem box5125_10_gram24_run0_eq : (box5125_10_gram23_left.bind (run row5125Orientation.signs 8 0x603232612130321064b9a69732617621)) = box5125_10_gram24_run0 := by decide +kernel

private theorem box5125_10_gram24_run : box5125_10_gram23_left.bind (run row5125Orientation.signs 8 0x603232612130321064b9a69732617621) = box5125_10_gram24_run0 :=
  box5125_10_gram24_run0_eq

private def box5125_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_10_gram24_run0 0 0 10 11 (77090645365668) false).map Grid.toRows)
private def box5125_10_gram24_left : Option (Grid 12) := box5125_10_gram24_leftRows.map Grid.ofRows
private theorem box5125_10_gram24_left_eq : splitChild? row5125Orientation.signs box5125_10_gram24_run0 0 0 10 11 (77090645365668) false = box5125_10_gram24_left := by decide +kernel

private def box5125_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_10_gram24_run0 0 0 10 11 (77090645365668) true).map Grid.toRows)
private def box5125_10_gram24_right : Option (Grid 12) := box5125_10_gram24_rightRows.map Grid.ofRows
private theorem box5125_10_gram24_right_eq : splitChild? row5125Orientation.signs box5125_10_gram24_run0 0 0 10 11 (77090645365668) true = box5125_10_gram24_right := by decide +kernel

private def box5125_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram24_left.bind (run row5125Orientation.signs 8 0xb651652151a9b1a85187a196819671968194918498ba51a78196b17687b598759174714398ba87ba86ba85baa6b974b9b7a9b5a9))).map Grid.toRows)
private def box5125_10_gram25_run0 : Option (Grid 12) := box5125_10_gram25_run0Rows.map Grid.ofRows
private theorem box5125_10_gram25_run0_eq : (box5125_10_gram24_left.bind (run row5125Orientation.signs 8 0xb651652151a9b1a85187a196819671968194918498ba51a78196b17687b598759174714398ba87ba86ba85baa6b974b9b7a9b5a9)) = box5125_10_gram25_run0 := by decide +kernel

private def box5125_10_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram25_run0.bind (run row5125Orientation.signs 8 0xb651652151a9b1a85187a196819671968194918498ba51a78196b17687b5987591747143))).map Grid.toRows)
private def box5125_10_gram25_run8 : Option (Grid 12) := box5125_10_gram25_run8Rows.map Grid.ofRows
private theorem box5125_10_gram25_run8_eq : (box5125_10_gram25_run0.bind (run row5125Orientation.signs 8 0xb651652151a9b1a85187a196819671968194918498ba51a78196b17687b5987591747143)) = box5125_10_gram25_run8 := by decide +kernel

private def box5125_10_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram25_run8.bind (run row5125Orientation.signs 8 0xb651652151a9b1a85187a1968196719681949184))).map Grid.toRows)
private def box5125_10_gram25_run16 : Option (Grid 12) := box5125_10_gram25_run16Rows.map Grid.ofRows
private theorem box5125_10_gram25_run16_eq : (box5125_10_gram25_run8.bind (run row5125Orientation.signs 8 0xb651652151a9b1a85187a1968196719681949184)) = box5125_10_gram25_run16 := by decide +kernel

private def box5125_10_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram25_run16.bind (run row5125Orientation.signs 2 0xb6516521))).map Grid.toRows)
private def box5125_10_gram25_run24 : Option (Grid 12) := box5125_10_gram25_run24Rows.map Grid.ofRows
private theorem box5125_10_gram25_run24_eq : (box5125_10_gram25_run16.bind (run row5125Orientation.signs 2 0xb6516521)) = box5125_10_gram25_run24 := by decide +kernel

private theorem box5125_10_gram25_run : box5125_10_gram24_left.bind (run row5125Orientation.signs 26 0xb651652151a9b1a85187a196819671968194918498ba51a78196b17687b598759174714398ba87ba86ba85baa6b974b9b7a9b5a9) = box5125_10_gram25_run24 :=
  run_from_eq row5125Orientation.signs 8 18 0xb651652151a9b1a85187a196819671968194918498ba51a78196b17687b598759174714398ba87ba86ba85baa6b974b9b7a9b5a9 box5125_10_gram25_run0_eq (run_from_eq row5125Orientation.signs 8 10 0xb651652151a9b1a85187a196819671968194918498ba51a78196b17687b5987591747143 box5125_10_gram25_run8_eq (run_from_eq row5125Orientation.signs 8 2 0xb651652151a9b1a85187a1968196719681949184 box5125_10_gram25_run16_eq (box5125_10_gram25_run24_eq)))

def box5125_10_gram25 : Tree 12 := .close 26 0xb651652151a9b1a85187a196819671968194918498ba51a78196b17687b598759174714398ba87ba86ba85baa6b974b9b7a9b5a9
private theorem box5125_10_gram25_checked : box5125_10_gram25.checkToFrom row5125Orientation.signs (fun _ => false) box5125_10_gram24_left = true :=
  Tree.checkToFrom_close_eq box5125_10_gram25_run (by decide +kernel)

private def box5125_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram24_right.bind (run row5125Orientation.signs 8 0x50424261643142704250431064a954a9a4b854b740766074617371435062437176b965b974b9b7a9b5a9b4a964a9a4b8))).map Grid.toRows)
private def box5125_10_gram26_run0 : Option (Grid 12) := box5125_10_gram26_run0Rows.map Grid.ofRows
private theorem box5125_10_gram26_run0_eq : (box5125_10_gram24_right.bind (run row5125Orientation.signs 8 0x50424261643142704250431064a954a9a4b854b740766074617371435062437176b965b974b9b7a9b5a9b4a964a9a4b8)) = box5125_10_gram26_run0 := by decide +kernel

private def box5125_10_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram26_run0.bind (run row5125Orientation.signs 8 0x50424261643142704250431064a954a9a4b854b7407660746173714350624371))).map Grid.toRows)
private def box5125_10_gram26_run8 : Option (Grid 12) := box5125_10_gram26_run8Rows.map Grid.ofRows
private theorem box5125_10_gram26_run8_eq : (box5125_10_gram26_run0.bind (run row5125Orientation.signs 8 0x50424261643142704250431064a954a9a4b854b7407660746173714350624371)) = box5125_10_gram26_run8 := by decide +kernel

private def box5125_10_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram26_run8.bind (run row5125Orientation.signs 8 0x50424261643142704250431064a954a9))).map Grid.toRows)
private def box5125_10_gram26_run16 : Option (Grid 12) := box5125_10_gram26_run16Rows.map Grid.ofRows
private theorem box5125_10_gram26_run16_eq : (box5125_10_gram26_run8.bind (run row5125Orientation.signs 8 0x50424261643142704250431064a954a9)) = box5125_10_gram26_run16 := by decide +kernel

private theorem box5125_10_gram26_run : box5125_10_gram24_right.bind (run row5125Orientation.signs 24 0x50424261643142704250431064a954a9a4b854b740766074617371435062437176b965b974b9b7a9b5a9b4a964a9a4b8) = box5125_10_gram26_run16 :=
  run_from_eq row5125Orientation.signs 8 16 0x50424261643142704250431064a954a9a4b854b740766074617371435062437176b965b974b9b7a9b5a9b4a964a9a4b8 box5125_10_gram26_run0_eq (run_from_eq row5125Orientation.signs 8 8 0x50424261643142704250431064a954a9a4b854b7407660746173714350624371 box5125_10_gram26_run8_eq (box5125_10_gram26_run16_eq))

def box5125_10_gram26 : Tree 12 := .close 24 0x50424261643142704250431064a954a9a4b854b740766074617371435062437176b965b974b9b7a9b5a9b4a964a9a4b8
private theorem box5125_10_gram26_checked : box5125_10_gram26.checkToFrom row5125Orientation.signs (fun _ => false) box5125_10_gram24_right = true :=
  Tree.checkToFrom_close_eq box5125_10_gram26_run (by decide +kernel)

def box5125_10_gram24 : Tree 12 := .split 8 0x603232612130321064b9a69732617621 10 11 (77090645365668) box5125_10_gram25 box5125_10_gram26
private theorem box5125_10_gram24_checked : box5125_10_gram24.checkToFrom row5125Orientation.signs (fun _ => false) box5125_10_gram23_left = true :=
  Tree.checkToFrom_split_eq box5125_10_gram24_run box5125_10_gram24_left_eq box5125_10_gram24_right_eq box5125_10_gram25_checked box5125_10_gram26_checked

private def box5125_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram23_right.bind (run row5125Orientation.signs 8 0x71a5a175716361725162213076b965a951a7a69732617621))).map Grid.toRows)
private def box5125_10_gram27_run0 : Option (Grid 12) := box5125_10_gram27_run0Rows.map Grid.ofRows
private theorem box5125_10_gram27_run0_eq : (box5125_10_gram23_right.bind (run row5125Orientation.signs 8 0x71a5a175716361725162213076b965a951a7a69732617621)) = box5125_10_gram27_run0 := by decide +kernel

private def box5125_10_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram27_run0.bind (run row5125Orientation.signs 4 0x71a5a17571636172))).map Grid.toRows)
private def box5125_10_gram27_run8 : Option (Grid 12) := box5125_10_gram27_run8Rows.map Grid.ofRows
private theorem box5125_10_gram27_run8_eq : (box5125_10_gram27_run0.bind (run row5125Orientation.signs 4 0x71a5a17571636172)) = box5125_10_gram27_run8 := by decide +kernel

private theorem box5125_10_gram27_run : box5125_10_gram23_right.bind (run row5125Orientation.signs 12 0x71a5a175716361725162213076b965a951a7a69732617621) = box5125_10_gram27_run8 :=
  run_from_eq row5125Orientation.signs 8 4 0x71a5a175716361725162213076b965a951a7a69732617621 box5125_10_gram27_run0_eq (box5125_10_gram27_run8_eq)

def box5125_10_gram27 : Tree 12 := .close 12 0x71a5a175716361725162213076b965a951a7a69732617621
private theorem box5125_10_gram27_checked : box5125_10_gram27.checkToFrom row5125Orientation.signs (fun _ => false) box5125_10_gram23_right = true :=
  Tree.checkToFrom_close_eq box5125_10_gram27_run (by decide +kernel)

def box5125_10_gram23 : Tree 12 := .split 10 0x64314031617343717163a6b976b9b7a9b4a9b1a9 6 9 (-47336463770566) box5125_10_gram24 box5125_10_gram27
private theorem box5125_10_gram23_checked : box5125_10_gram23.checkToFrom row5125Orientation.signs (fun _ => false) box5125_10_gram17_right = true :=
  Tree.checkToFrom_split_eq box5125_10_gram23_run box5125_10_gram23_left_eq box5125_10_gram23_right_eq box5125_10_gram24_checked box5125_10_gram27_checked

def box5125_10_gram17 : Tree 12 := .split 4 0xa196a6b9a6979163 10 11 (59529003198529) box5125_10_gram18 box5125_10_gram23
private theorem box5125_10_gram17_checked : box5125_10_gram17.checkToFrom row5125Orientation.signs (fun _ => false) box5125_10_gram9_right = true :=
  Tree.checkToFrom_split_eq box5125_10_gram17_run box5125_10_gram17_left_eq box5125_10_gram17_right_eq box5125_10_gram18_checked box5125_10_gram23_checked

def box5125_10_gram9 : Tree 12 := .split 1 0xb7a5 6 9 (-70267208676881) box5125_10_gram10 box5125_10_gram17
private theorem box5125_10_gram9_checked : box5125_10_gram9.checkToFrom row5125Orientation.signs (fun _ => false) box5125_10_gram8_left = true :=
  Tree.checkToFrom_split_eq box5125_10_gram9_run box5125_10_gram9_left_eq box5125_10_gram9_right_eq box5125_10_gram10_checked box5125_10_gram17_checked

private def box5125_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram8_right.bind (run row5125Orientation.signs 8 0x2174216371323241429574a954a9a4b854b7ba75b7a9b4a9))).map Grid.toRows)
private def box5125_10_gram28_run0 : Option (Grid 12) := box5125_10_gram28_run0Rows.map Grid.ofRows
private theorem box5125_10_gram28_run0_eq : (box5125_10_gram8_right.bind (run row5125Orientation.signs 8 0x2174216371323241429574a954a9a4b854b7ba75b7a9b4a9)) = box5125_10_gram28_run0 := by decide +kernel

private def box5125_10_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_10_gram28_run0.bind (run row5125Orientation.signs 4 0x2174216371323241))).map Grid.toRows)
private def box5125_10_gram28_run8 : Option (Grid 12) := box5125_10_gram28_run8Rows.map Grid.ofRows
private theorem box5125_10_gram28_run8_eq : (box5125_10_gram28_run0.bind (run row5125Orientation.signs 4 0x2174216371323241)) = box5125_10_gram28_run8 := by decide +kernel

private theorem box5125_10_gram28_run : box5125_10_gram8_right.bind (run row5125Orientation.signs 12 0x2174216371323241429574a954a9a4b854b7ba75b7a9b4a9) = box5125_10_gram28_run8 :=
  run_from_eq row5125Orientation.signs 8 4 0x2174216371323241429574a954a9a4b854b7ba75b7a9b4a9 box5125_10_gram28_run0_eq (box5125_10_gram28_run8_eq)

def box5125_10_gram28 : Tree 12 := .close 12 0x2174216371323241429574a954a9a4b854b7ba75b7a9b4a9
private theorem box5125_10_gram28_checked : box5125_10_gram28.checkToFrom row5125Orientation.signs (fun _ => false) box5125_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box5125_10_gram28_run (by decide +kernel)

def box5125_10_gram8 : Tree 12 := .split 17 0x76212130421032106032326121303210326121303210326121303210326121303210 10 11 (94652287532808) box5125_10_gram9 box5125_10_gram28
private theorem box5125_10_gram8_checked : box5125_10_gram8.checkToFrom row5125Orientation.signs (fun _ => false) box5125_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box5125_10_gram8_run box5125_10_gram8_left_eq box5125_10_gram8_right_eq box5125_10_gram9_checked box5125_10_gram28_checked

def box5125_10_gram0 : Tree 12 := .split 12 0x40317143437132612130a374a17451637653714343713261 6 9 (-116128698489512) box5125_10_gram1 box5125_10_gram8
private theorem box5125_10_gram0_checked : box5125_10_gram0.checkToFrom row5125Orientation.signs (fun _ => false) box5125_10_start = true :=
  Tree.checkToFrom_split_eq box5125_10_gram0_run box5125_10_gram0_left_eq box5125_10_gram0_right_eq box5125_10_gram1_checked box5125_10_gram8_checked

def box5125_10 : CoherenceTree 12 := .box box5125_10_gram0

theorem box5125_10_checked : box5125_10.withAngles row5125Pattern row5125Orientation.signs row5125Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5125Pattern) (s := row5125Orientation.signs) (cuts := row5125Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box5125_10_gram0)
    box5125_10_start_eq box5125_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
