module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part46.Row14695Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part46.Row14695Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14695 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14695_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14695Pattern row14695Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box14695_5_start : Option (Grid 12) := box14695_5_startRows.map Grid.ofRows
private theorem box14695_5_start_eq : (some (angleStart row14695Pattern row14695Cuts (205635062673177, 206004498580110))) = box14695_5_start := by decide +kernel

private def box14695_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_5_start.bind (run row14695Orientation.signs 6 0xa584a6974253403132607230))).map Grid.toRows)
private def box14695_5_gram0_run0 : Option (Grid 12) := box14695_5_gram0_run0Rows.map Grid.ofRows
private theorem box14695_5_gram0_run0_eq : (box14695_5_start.bind (run row14695Orientation.signs 6 0xa584a6974253403132607230)) = box14695_5_gram0_run0 := by decide +kernel

private theorem box14695_5_gram0_run : box14695_5_start.bind (run row14695Orientation.signs 6 0xa584a6974253403132607230) = box14695_5_gram0_run0 :=
  box14695_5_gram0_run0_eq

private def box14695_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_5_gram0_run0 0 0 2 9 (-112494026408898) false).map Grid.toRows)
private def box14695_5_gram0_left : Option (Grid 12) := box14695_5_gram0_leftRows.map Grid.ofRows
private theorem box14695_5_gram0_left_eq : splitChild? row14695Orientation.signs box14695_5_gram0_run0 0 0 2 9 (-112494026408898) false = box14695_5_gram0_left := by decide +kernel

private def box14695_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_5_gram0_run0 0 0 2 9 (-112494026408898) true).map Grid.toRows)
private def box14695_5_gram0_right : Option (Grid 12) := box14695_5_gram0_rightRows.map Grid.ofRows
private theorem box14695_5_gram0_right_eq : splitChild? row14695Orientation.signs box14695_5_gram0_run0 0 0 2 9 (-112494026408898) true = box14695_5_gram0_right := by decide +kernel

private def box14695_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_5_gram0_left.bind (run row14695Orientation.signs 2 0xa2973290))).map Grid.toRows)
private def box14695_5_gram1_run0 : Option (Grid 12) := box14695_5_gram1_run0Rows.map Grid.ofRows
private theorem box14695_5_gram1_run0_eq : (box14695_5_gram0_left.bind (run row14695Orientation.signs 2 0xa2973290)) = box14695_5_gram1_run0 := by decide +kernel

private theorem box14695_5_gram1_run : box14695_5_gram0_left.bind (run row14695Orientation.signs 2 0xa2973290) = box14695_5_gram1_run0 :=
  box14695_5_gram1_run0_eq

private def box14695_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_5_gram1_run0 0 0 2 3 (76251439461877) false).map Grid.toRows)
private def box14695_5_gram1_left : Option (Grid 12) := box14695_5_gram1_leftRows.map Grid.ofRows
private theorem box14695_5_gram1_left_eq : splitChild? row14695Orientation.signs box14695_5_gram1_run0 0 0 2 3 (76251439461877) false = box14695_5_gram1_left := by decide +kernel

private def box14695_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_5_gram1_run0 0 0 2 3 (76251439461877) true).map Grid.toRows)
private def box14695_5_gram1_right : Option (Grid 12) := box14695_5_gram1_rightRows.map Grid.ofRows
private theorem box14695_5_gram1_right_eq : splitChild? row14695Orientation.signs box14695_5_gram1_run0 0 0 2 3 (76251439461877) true = box14695_5_gram1_right := by decide +kernel

private theorem box14695_5_gram2_run : box14695_5_gram1_left.bind (run row14695Orientation.signs 0 0x0) = box14695_5_gram1_left :=
  run_from_zero row14695Orientation.signs 0 box14695_5_gram1_left

private def box14695_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_5_gram1_left 0 0 2 9 (-159249262494504) false).map Grid.toRows)
private def box14695_5_gram2_left : Option (Grid 12) := box14695_5_gram2_leftRows.map Grid.ofRows
private theorem box14695_5_gram2_left_eq : splitChild? row14695Orientation.signs box14695_5_gram1_left 0 0 2 9 (-159249262494504) false = box14695_5_gram2_left := by decide +kernel

private def box14695_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_5_gram1_left 0 0 2 9 (-159249262494504) true).map Grid.toRows)
private def box14695_5_gram2_right : Option (Grid 12) := box14695_5_gram2_rightRows.map Grid.ofRows
private theorem box14695_5_gram2_right_eq : splitChild? row14695Orientation.signs box14695_5_gram1_left 0 0 2 9 (-159249262494504) true = box14695_5_gram2_right := by decide +kernel

private def box14695_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_5_gram2_left.bind (run row14695Orientation.signs 7 0xa296a05475985098759372939532))).map Grid.toRows)
private def box14695_5_gram3_run0 : Option (Grid 12) := box14695_5_gram3_run0Rows.map Grid.ofRows
private theorem box14695_5_gram3_run0_eq : (box14695_5_gram2_left.bind (run row14695Orientation.signs 7 0xa296a05475985098759372939532)) = box14695_5_gram3_run0 := by decide +kernel

private theorem box14695_5_gram3_run : box14695_5_gram2_left.bind (run row14695Orientation.signs 7 0xa296a05475985098759372939532) = box14695_5_gram3_run0 :=
  box14695_5_gram3_run0_eq

private def box14695_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_5_gram3_run0 0 0 2 3 (47617496849781) false).map Grid.toRows)
private def box14695_5_gram3_left : Option (Grid 12) := box14695_5_gram3_leftRows.map Grid.ofRows
private theorem box14695_5_gram3_left_eq : splitChild? row14695Orientation.signs box14695_5_gram3_run0 0 0 2 3 (47617496849781) false = box14695_5_gram3_left := by decide +kernel

private def box14695_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_5_gram3_run0 0 0 2 3 (47617496849781) true).map Grid.toRows)
private def box14695_5_gram3_right : Option (Grid 12) := box14695_5_gram3_rightRows.map Grid.ofRows
private theorem box14695_5_gram3_right_eq : splitChild? row14695Orientation.signs box14695_5_gram3_run0 0 0 2 3 (47617496849781) true = box14695_5_gram3_right := by decide +kernel

private def box14695_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_5_gram3_left.bind (run row14695Orientation.signs 32 0x218551a4a154a1938193a5825182a3629132a890a290a68021303298a29682968692a08186a082a0a890a290a680a180a081a193a392a092a296a68161a9a697869776536132a180618061307598869782737653a0929532653260322130))).map Grid.toRows)
private def box14695_5_gram4_run0 : Option (Grid 12) := box14695_5_gram4_run0Rows.map Grid.ofRows
private theorem box14695_5_gram4_run0_eq : (box14695_5_gram3_left.bind (run row14695Orientation.signs 32 0x218551a4a154a1938193a5825182a3629132a890a290a68021303298a29682968692a08186a082a0a890a290a680a180a081a193a392a092a296a68161a9a697869776536132a180618061307598869782737653a0929532653260322130)) = box14695_5_gram4_run0 := by decide +kernel

private def box14695_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_5_gram4_run0.bind (run row14695Orientation.signs 15 0x218551a4a154a1938193a5825182a3629132a890a290a68021303298a296))).map Grid.toRows)
private def box14695_5_gram4_run32 : Option (Grid 12) := box14695_5_gram4_run32Rows.map Grid.ofRows
private theorem box14695_5_gram4_run32_eq : (box14695_5_gram4_run0.bind (run row14695Orientation.signs 15 0x218551a4a154a1938193a5825182a3629132a890a290a68021303298a296)) = box14695_5_gram4_run32 := by decide +kernel

private theorem box14695_5_gram4_run : box14695_5_gram3_left.bind (run row14695Orientation.signs 47 0x218551a4a154a1938193a5825182a3629132a890a290a68021303298a29682968692a08186a082a0a890a290a680a180a081a193a392a092a296a68161a9a697869776536132a180618061307598869782737653a0929532653260322130) = box14695_5_gram4_run32 :=
  run_from_eq row14695Orientation.signs 32 15 0x218551a4a154a1938193a5825182a3629132a890a290a68021303298a29682968692a08186a082a0a890a290a680a180a081a193a392a092a296a68161a9a697869776536132a180618061307598869782737653a0929532653260322130 box14695_5_gram4_run0_eq (box14695_5_gram4_run32_eq)

def box14695_5_gram4 : Tree 12 := .close 47 0x218551a4a154a1938193a5825182a3629132a890a290a68021303298a29682968692a08186a082a0a890a290a680a180a081a193a392a092a296a68161a9a697869776536132a180618061307598869782737653a0929532653260322130
private theorem box14695_5_gram4_checked : box14695_5_gram4.checkToFrom row14695Orientation.signs (fun _ => false) box14695_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box14695_5_gram4_run (by decide +kernel)

private def box14695_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_5_gram3_right.bind (run row14695Orientation.signs 1 0x9032))).map Grid.toRows)
private def box14695_5_gram5_run0 : Option (Grid 12) := box14695_5_gram5_run0Rows.map Grid.ofRows
private theorem box14695_5_gram5_run0_eq : (box14695_5_gram3_right.bind (run row14695Orientation.signs 1 0x9032)) = box14695_5_gram5_run0 := by decide +kernel

private theorem box14695_5_gram5_run : box14695_5_gram3_right.bind (run row14695Orientation.signs 1 0x9032) = box14695_5_gram5_run0 :=
  box14695_5_gram5_run0_eq

def box14695_5_gram5 : Tree 12 := .close 1 0x9032
private theorem box14695_5_gram5_checked : box14695_5_gram5.checkToFrom row14695Orientation.signs (fun _ => false) box14695_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box14695_5_gram5_run (by decide +kernel)

def box14695_5_gram3 : Tree 12 := .split 7 0xa296a05475985098759372939532 2 3 (47617496849781) box14695_5_gram4 box14695_5_gram5
private theorem box14695_5_gram3_checked : box14695_5_gram3.checkToFrom row14695Orientation.signs (fun _ => false) box14695_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box14695_5_gram3_run box14695_5_gram3_left_eq box14695_5_gram3_right_eq box14695_5_gram4_checked box14695_5_gram5_checked

private def box14695_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_5_gram2_right.bind (run row14695Orientation.signs 1 0xa296))).map Grid.toRows)
private def box14695_5_gram6_run0 : Option (Grid 12) := box14695_5_gram6_run0Rows.map Grid.ofRows
private theorem box14695_5_gram6_run0_eq : (box14695_5_gram2_right.bind (run row14695Orientation.signs 1 0xa296)) = box14695_5_gram6_run0 := by decide +kernel

private theorem box14695_5_gram6_run : box14695_5_gram2_right.bind (run row14695Orientation.signs 1 0xa296) = box14695_5_gram6_run0 :=
  box14695_5_gram6_run0_eq

private def box14695_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_5_gram6_run0 0 0 2 3 (47617496849781) false).map Grid.toRows)
private def box14695_5_gram6_left : Option (Grid 12) := box14695_5_gram6_leftRows.map Grid.ofRows
private theorem box14695_5_gram6_left_eq : splitChild? row14695Orientation.signs box14695_5_gram6_run0 0 0 2 3 (47617496849781) false = box14695_5_gram6_left := by decide +kernel

private def box14695_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_5_gram6_run0 0 0 2 3 (47617496849781) true).map Grid.toRows)
private def box14695_5_gram6_right : Option (Grid 12) := box14695_5_gram6_rightRows.map Grid.ofRows
private theorem box14695_5_gram6_right_eq : splitChild? row14695Orientation.signs box14695_5_gram6_run0 0 0 2 3 (47617496849781) true = box14695_5_gram6_right := by decide +kernel

private def box14695_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_5_gram6_left.bind (run row14695Orientation.signs 4 0x6130827360322130))).map Grid.toRows)
private def box14695_5_gram7_run0 : Option (Grid 12) := box14695_5_gram7_run0Rows.map Grid.ofRows
private theorem box14695_5_gram7_run0_eq : (box14695_5_gram6_left.bind (run row14695Orientation.signs 4 0x6130827360322130)) = box14695_5_gram7_run0 := by decide +kernel

private theorem box14695_5_gram7_run : box14695_5_gram6_left.bind (run row14695Orientation.signs 4 0x6130827360322130) = box14695_5_gram7_run0 :=
  box14695_5_gram7_run0_eq

private def box14695_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_5_gram7_run0 0 0 2 9 (-135871644451701) false).map Grid.toRows)
private def box14695_5_gram7_left : Option (Grid 12) := box14695_5_gram7_leftRows.map Grid.ofRows
private theorem box14695_5_gram7_left_eq : splitChild? row14695Orientation.signs box14695_5_gram7_run0 0 0 2 9 (-135871644451701) false = box14695_5_gram7_left := by decide +kernel

private def box14695_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_5_gram7_run0 0 0 2 9 (-135871644451701) true).map Grid.toRows)
private def box14695_5_gram7_right : Option (Grid 12) := box14695_5_gram7_rightRows.map Grid.ofRows
private theorem box14695_5_gram7_right_eq : splitChild? row14695Orientation.signs box14695_5_gram7_run0 0 0 2 9 (-135871644451701) true = box14695_5_gram7_right := by decide +kernel

private def box14695_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_5_gram7_left.bind (run row14695Orientation.signs 32 0xa062a231a321a1802130321060a921a8a397a296a793a692a392a092a281a081a031a8218210321021a8a2968273a632a132a281a397a297a296a79382937293a193a392))).map Grid.toRows)
private def box14695_5_gram8_run0 : Option (Grid 12) := box14695_5_gram8_run0Rows.map Grid.ofRows
private theorem box14695_5_gram8_run0_eq : (box14695_5_gram7_left.bind (run row14695Orientation.signs 32 0xa062a231a321a1802130321060a921a8a397a296a793a692a392a092a281a081a031a8218210321021a8a2968273a632a132a281a397a297a296a79382937293a193a392)) = box14695_5_gram8_run0 := by decide +kernel

private def box14695_5_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_5_gram8_run0.bind (run row14695Orientation.signs 2 0xa062a231))).map Grid.toRows)
private def box14695_5_gram8_run32 : Option (Grid 12) := box14695_5_gram8_run32Rows.map Grid.ofRows
private theorem box14695_5_gram8_run32_eq : (box14695_5_gram8_run0.bind (run row14695Orientation.signs 2 0xa062a231)) = box14695_5_gram8_run32 := by decide +kernel

private theorem box14695_5_gram8_run : box14695_5_gram7_left.bind (run row14695Orientation.signs 34 0xa062a231a321a1802130321060a921a8a397a296a793a692a392a092a281a081a031a8218210321021a8a2968273a632a132a281a397a297a296a79382937293a193a392) = box14695_5_gram8_run32 :=
  run_from_eq row14695Orientation.signs 32 2 0xa062a231a321a1802130321060a921a8a397a296a793a692a392a092a281a081a031a8218210321021a8a2968273a632a132a281a397a297a296a79382937293a193a392 box14695_5_gram8_run0_eq (box14695_5_gram8_run32_eq)

def box14695_5_gram8 : Tree 12 := .close 34 0xa062a231a321a1802130321060a921a8a397a296a793a692a392a092a281a081a031a8218210321021a8a2968273a632a132a281a397a297a296a79382937293a193a392
private theorem box14695_5_gram8_checked : box14695_5_gram8.checkToFrom row14695Orientation.signs (fun _ => false) box14695_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box14695_5_gram8_run (by decide +kernel)

private def box14695_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_5_gram7_right.bind (run row14695Orientation.signs 32 0xa154a5325132a321a290a180a397a092a081a031a72121a8a397a297a296a193a792a392a681a721a2966132a681618061a97293a1938692a3927298a29682939132))).map Grid.toRows)
private def box14695_5_gram9_run0 : Option (Grid 12) := box14695_5_gram9_run0Rows.map Grid.ofRows
private theorem box14695_5_gram9_run0_eq : (box14695_5_gram7_right.bind (run row14695Orientation.signs 32 0xa154a5325132a321a290a180a397a092a081a031a72121a8a397a297a296a193a792a392a681a721a2966132a681618061a97293a1938692a3927298a29682939132)) = box14695_5_gram9_run0 := by decide +kernel

private def box14695_5_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_5_gram9_run0.bind (run row14695Orientation.signs 1 0xa154))).map Grid.toRows)
private def box14695_5_gram9_run32 : Option (Grid 12) := box14695_5_gram9_run32Rows.map Grid.ofRows
private theorem box14695_5_gram9_run32_eq : (box14695_5_gram9_run0.bind (run row14695Orientation.signs 1 0xa154)) = box14695_5_gram9_run32 := by decide +kernel

private theorem box14695_5_gram9_run : box14695_5_gram7_right.bind (run row14695Orientation.signs 33 0xa154a5325132a321a290a180a397a092a081a031a72121a8a397a297a296a193a792a392a681a721a2966132a681618061a97293a1938692a3927298a29682939132) = box14695_5_gram9_run32 :=
  run_from_eq row14695Orientation.signs 32 1 0xa154a5325132a321a290a180a397a092a081a031a72121a8a397a297a296a193a792a392a681a721a2966132a681618061a97293a1938692a3927298a29682939132 box14695_5_gram9_run0_eq (box14695_5_gram9_run32_eq)

def box14695_5_gram9 : Tree 12 := .close 33 0xa154a5325132a321a290a180a397a092a081a031a72121a8a397a297a296a193a792a392a681a721a2966132a681618061a97293a1938692a3927298a29682939132
private theorem box14695_5_gram9_checked : box14695_5_gram9.checkToFrom row14695Orientation.signs (fun _ => false) box14695_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box14695_5_gram9_run (by decide +kernel)

def box14695_5_gram7 : Tree 12 := .split 4 0x6130827360322130 2 9 (-135871644451701) box14695_5_gram8 box14695_5_gram9
private theorem box14695_5_gram7_checked : box14695_5_gram7.checkToFrom row14695Orientation.signs (fun _ => false) box14695_5_gram6_left = true :=
  Tree.checkToFrom_split_eq box14695_5_gram7_run box14695_5_gram7_left_eq box14695_5_gram7_right_eq box14695_5_gram8_checked box14695_5_gram9_checked

private def box14695_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_5_gram6_right.bind (run row14695Orientation.signs 3 0xa28182312130))).map Grid.toRows)
private def box14695_5_gram10_run0 : Option (Grid 12) := box14695_5_gram10_run0Rows.map Grid.ofRows
private theorem box14695_5_gram10_run0_eq : (box14695_5_gram6_right.bind (run row14695Orientation.signs 3 0xa28182312130)) = box14695_5_gram10_run0 := by decide +kernel

private theorem box14695_5_gram10_run : box14695_5_gram6_right.bind (run row14695Orientation.signs 3 0xa28182312130) = box14695_5_gram10_run0 :=
  box14695_5_gram10_run0_eq

def box14695_5_gram10 : Tree 12 := .close 3 0xa28182312130
private theorem box14695_5_gram10_checked : box14695_5_gram10.checkToFrom row14695Orientation.signs (fun _ => false) box14695_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box14695_5_gram10_run (by decide +kernel)

def box14695_5_gram6 : Tree 12 := .split 1 0xa296 2 3 (47617496849781) box14695_5_gram7 box14695_5_gram10
private theorem box14695_5_gram6_checked : box14695_5_gram6.checkToFrom row14695Orientation.signs (fun _ => false) box14695_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box14695_5_gram6_run box14695_5_gram6_left_eq box14695_5_gram6_right_eq box14695_5_gram7_checked box14695_5_gram10_checked

def box14695_5_gram2 : Tree 12 := .split 0 0x0 2 9 (-159249262494504) box14695_5_gram3 box14695_5_gram6
private theorem box14695_5_gram2_checked : box14695_5_gram2.checkToFrom row14695Orientation.signs (fun _ => false) box14695_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box14695_5_gram2_run box14695_5_gram2_left_eq box14695_5_gram2_right_eq box14695_5_gram3_checked box14695_5_gram6_checked

private def box14695_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_5_gram1_right.bind (run row14695Orientation.signs 13 0xa2858273a263a653a352a5326532a28132418231723021304320))).map Grid.toRows)
private def box14695_5_gram11_run0 : Option (Grid 12) := box14695_5_gram11_run0Rows.map Grid.ofRows
private theorem box14695_5_gram11_run0_eq : (box14695_5_gram1_right.bind (run row14695Orientation.signs 13 0xa2858273a263a653a352a5326532a28132418231723021304320)) = box14695_5_gram11_run0 := by decide +kernel

private theorem box14695_5_gram11_run : box14695_5_gram1_right.bind (run row14695Orientation.signs 13 0xa2858273a263a653a352a5326532a28132418231723021304320) = box14695_5_gram11_run0 :=
  box14695_5_gram11_run0_eq

def box14695_5_gram11 : Tree 12 := .close 13 0xa2858273a263a653a352a5326532a28132418231723021304320
private theorem box14695_5_gram11_checked : box14695_5_gram11.checkToFrom row14695Orientation.signs (fun _ => false) box14695_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box14695_5_gram11_run (by decide +kernel)

def box14695_5_gram1 : Tree 12 := .split 2 0xa2973290 2 3 (76251439461877) box14695_5_gram2 box14695_5_gram11
private theorem box14695_5_gram1_checked : box14695_5_gram1.checkToFrom row14695Orientation.signs (fun _ => false) box14695_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box14695_5_gram1_run box14695_5_gram1_left_eq box14695_5_gram1_right_eq box14695_5_gram2_checked box14695_5_gram11_checked

private theorem box14695_5_gram12_run : box14695_5_gram0_right.bind (run row14695Orientation.signs 0 0x0) = box14695_5_gram0_right :=
  run_from_zero row14695Orientation.signs 0 box14695_5_gram0_right

private def box14695_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_5_gram0_right 0 0 2 3 (78765876776121) false).map Grid.toRows)
private def box14695_5_gram12_left : Option (Grid 12) := box14695_5_gram12_leftRows.map Grid.ofRows
private theorem box14695_5_gram12_left_eq : splitChild? row14695Orientation.signs box14695_5_gram0_right 0 0 2 3 (78765876776121) false = box14695_5_gram12_left := by decide +kernel

private def box14695_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_5_gram0_right 0 0 2 3 (78765876776121) true).map Grid.toRows)
private def box14695_5_gram12_right : Option (Grid 12) := box14695_5_gram12_rightRows.map Grid.ofRows
private theorem box14695_5_gram12_right_eq : splitChild? row14695Orientation.signs box14695_5_gram0_right 0 0 2 3 (78765876776121) true = box14695_5_gram12_right := by decide +kernel

private def box14695_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_5_gram12_left.bind (run row14695Orientation.signs 1 0x2130))).map Grid.toRows)
private def box14695_5_gram13_run0 : Option (Grid 12) := box14695_5_gram13_run0Rows.map Grid.ofRows
private theorem box14695_5_gram13_run0_eq : (box14695_5_gram12_left.bind (run row14695Orientation.signs 1 0x2130)) = box14695_5_gram13_run0 := by decide +kernel

private theorem box14695_5_gram13_run : box14695_5_gram12_left.bind (run row14695Orientation.signs 1 0x2130) = box14695_5_gram13_run0 :=
  box14695_5_gram13_run0_eq

private def box14695_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_5_gram13_run0 0 0 2 9 (-65738790323292) false).map Grid.toRows)
private def box14695_5_gram13_left : Option (Grid 12) := box14695_5_gram13_leftRows.map Grid.ofRows
private theorem box14695_5_gram13_left_eq : splitChild? row14695Orientation.signs box14695_5_gram13_run0 0 0 2 9 (-65738790323292) false = box14695_5_gram13_left := by decide +kernel

private def box14695_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_5_gram13_run0 0 0 2 9 (-65738790323292) true).map Grid.toRows)
private def box14695_5_gram13_right : Option (Grid 12) := box14695_5_gram13_rightRows.map Grid.ofRows
private theorem box14695_5_gram13_right_eq : splitChild? row14695Orientation.signs box14695_5_gram13_run0 0 0 2 9 (-65738790323292) true = box14695_5_gram13_right := by decide +kernel

private def box14695_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_5_gram13_left.bind (run row14695Orientation.signs 1 0xa296))).map Grid.toRows)
private def box14695_5_gram14_run0 : Option (Grid 12) := box14695_5_gram14_run0Rows.map Grid.ofRows
private theorem box14695_5_gram14_run0_eq : (box14695_5_gram13_left.bind (run row14695Orientation.signs 1 0xa296)) = box14695_5_gram14_run0 := by decide +kernel

private theorem box14695_5_gram14_run : box14695_5_gram13_left.bind (run row14695Orientation.signs 1 0xa296) = box14695_5_gram14_run0 :=
  box14695_5_gram14_run0_eq

private def box14695_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_5_gram14_run0 0 0 2 3 (48874715506903) false).map Grid.toRows)
private def box14695_5_gram14_left : Option (Grid 12) := box14695_5_gram14_leftRows.map Grid.ofRows
private theorem box14695_5_gram14_left_eq : splitChild? row14695Orientation.signs box14695_5_gram14_run0 0 0 2 3 (48874715506903) false = box14695_5_gram14_left := by decide +kernel

private def box14695_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_5_gram14_run0 0 0 2 3 (48874715506903) true).map Grid.toRows)
private def box14695_5_gram14_right : Option (Grid 12) := box14695_5_gram14_rightRows.map Grid.ofRows
private theorem box14695_5_gram14_right_eq : splitChild? row14695Orientation.signs box14695_5_gram14_run0 0 0 2 3 (48874715506903) true = box14695_5_gram14_right := by decide +kernel

private def box14695_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_5_gram14_left.bind (run row14695Orientation.signs 32 0xa253a54343a2a392a342a281a241213032102197a2967293a193827342539271432121303210a697a397219772934391a7819431729842858293a1938193719391322130))).map Grid.toRows)
private def box14695_5_gram15_run0 : Option (Grid 12) := box14695_5_gram15_run0Rows.map Grid.ofRows
private theorem box14695_5_gram15_run0_eq : (box14695_5_gram14_left.bind (run row14695Orientation.signs 32 0xa253a54343a2a392a342a281a241213032102197a2967293a193827342539271432121303210a697a397219772934391a7819431729842858293a1938193719391322130)) = box14695_5_gram15_run0 := by decide +kernel

private def box14695_5_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_5_gram15_run0.bind (run row14695Orientation.signs 2 0xa253a543))).map Grid.toRows)
private def box14695_5_gram15_run32 : Option (Grid 12) := box14695_5_gram15_run32Rows.map Grid.ofRows
private theorem box14695_5_gram15_run32_eq : (box14695_5_gram15_run0.bind (run row14695Orientation.signs 2 0xa253a543)) = box14695_5_gram15_run32 := by decide +kernel

private theorem box14695_5_gram15_run : box14695_5_gram14_left.bind (run row14695Orientation.signs 34 0xa253a54343a2a392a342a281a241213032102197a2967293a193827342539271432121303210a697a397219772934391a7819431729842858293a1938193719391322130) = box14695_5_gram15_run32 :=
  run_from_eq row14695Orientation.signs 32 2 0xa253a54343a2a392a342a281a241213032102197a2967293a193827342539271432121303210a697a397219772934391a7819431729842858293a1938193719391322130 box14695_5_gram15_run0_eq (box14695_5_gram15_run32_eq)

def box14695_5_gram15 : Tree 12 := .close 34 0xa253a54343a2a392a342a281a241213032102197a2967293a193827342539271432121303210a697a397219772934391a7819431729842858293a1938193719391322130
private theorem box14695_5_gram15_checked : box14695_5_gram15.checkToFrom row14695Orientation.signs (fun _ => false) box14695_5_gram14_left = true :=
  Tree.checkToFrom_close_eq box14695_5_gram15_run (by decide +kernel)

private def box14695_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_5_gram14_right.bind (run row14695Orientation.signs 5 0xa792a281823172302130))).map Grid.toRows)
private def box14695_5_gram16_run0 : Option (Grid 12) := box14695_5_gram16_run0Rows.map Grid.ofRows
private theorem box14695_5_gram16_run0_eq : (box14695_5_gram14_right.bind (run row14695Orientation.signs 5 0xa792a281823172302130)) = box14695_5_gram16_run0 := by decide +kernel

private theorem box14695_5_gram16_run : box14695_5_gram14_right.bind (run row14695Orientation.signs 5 0xa792a281823172302130) = box14695_5_gram16_run0 :=
  box14695_5_gram16_run0_eq

def box14695_5_gram16 : Tree 12 := .close 5 0xa792a281823172302130
private theorem box14695_5_gram16_checked : box14695_5_gram16.checkToFrom row14695Orientation.signs (fun _ => false) box14695_5_gram14_right = true :=
  Tree.checkToFrom_close_eq box14695_5_gram16_run (by decide +kernel)

def box14695_5_gram14 : Tree 12 := .split 1 0xa296 2 3 (48874715506903) box14695_5_gram15 box14695_5_gram16
private theorem box14695_5_gram14_checked : box14695_5_gram14.checkToFrom row14695Orientation.signs (fun _ => false) box14695_5_gram13_left = true :=
  Tree.checkToFrom_split_eq box14695_5_gram14_run box14695_5_gram14_left_eq box14695_5_gram14_right_eq box14695_5_gram15_checked box14695_5_gram16_checked

private def box14695_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_5_gram13_right.bind (run row14695Orientation.signs 6 0x972121303210729882932193))).map Grid.toRows)
private def box14695_5_gram17_run0 : Option (Grid 12) := box14695_5_gram17_run0Rows.map Grid.ofRows
private theorem box14695_5_gram17_run0_eq : (box14695_5_gram13_right.bind (run row14695Orientation.signs 6 0x972121303210729882932193)) = box14695_5_gram17_run0 := by decide +kernel

private theorem box14695_5_gram17_run : box14695_5_gram13_right.bind (run row14695Orientation.signs 6 0x972121303210729882932193) = box14695_5_gram17_run0 :=
  box14695_5_gram17_run0_eq

def box14695_5_gram17 : Tree 12 := .close 6 0x972121303210729882932193
private theorem box14695_5_gram17_checked : box14695_5_gram17.checkToFrom row14695Orientation.signs (fun _ => false) box14695_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box14695_5_gram17_run (by decide +kernel)

def box14695_5_gram13 : Tree 12 := .split 1 0x2130 2 9 (-65738790323292) box14695_5_gram14 box14695_5_gram17
private theorem box14695_5_gram13_checked : box14695_5_gram13.checkToFrom row14695Orientation.signs (fun _ => false) box14695_5_gram12_left = true :=
  Tree.checkToFrom_split_eq box14695_5_gram13_run box14695_5_gram13_left_eq box14695_5_gram13_right_eq box14695_5_gram14_checked box14695_5_gram17_checked

private def box14695_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_5_gram12_right.bind (run row14695Orientation.signs 7 0x21a8a297a2969271823172302130))).map Grid.toRows)
private def box14695_5_gram18_run0 : Option (Grid 12) := box14695_5_gram18_run0Rows.map Grid.ofRows
private theorem box14695_5_gram18_run0_eq : (box14695_5_gram12_right.bind (run row14695Orientation.signs 7 0x21a8a297a2969271823172302130)) = box14695_5_gram18_run0 := by decide +kernel

private theorem box14695_5_gram18_run : box14695_5_gram12_right.bind (run row14695Orientation.signs 7 0x21a8a297a2969271823172302130) = box14695_5_gram18_run0 :=
  box14695_5_gram18_run0_eq

def box14695_5_gram18 : Tree 12 := .close 7 0x21a8a297a2969271823172302130
private theorem box14695_5_gram18_checked : box14695_5_gram18.checkToFrom row14695Orientation.signs (fun _ => false) box14695_5_gram12_right = true :=
  Tree.checkToFrom_close_eq box14695_5_gram18_run (by decide +kernel)

def box14695_5_gram12 : Tree 12 := .split 0 0x0 2 3 (78765876776121) box14695_5_gram13 box14695_5_gram18
private theorem box14695_5_gram12_checked : box14695_5_gram12.checkToFrom row14695Orientation.signs (fun _ => false) box14695_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box14695_5_gram12_run box14695_5_gram12_left_eq box14695_5_gram12_right_eq box14695_5_gram13_checked box14695_5_gram18_checked

def box14695_5_gram0 : Tree 12 := .split 6 0xa584a6974253403132607230 2 9 (-112494026408898) box14695_5_gram1 box14695_5_gram12
private theorem box14695_5_gram0_checked : box14695_5_gram0.checkToFrom row14695Orientation.signs (fun _ => false) box14695_5_start = true :=
  Tree.checkToFrom_split_eq box14695_5_gram0_run box14695_5_gram0_left_eq box14695_5_gram0_right_eq box14695_5_gram1_checked box14695_5_gram12_checked

def box14695_5 : CoherenceTree 12 := .box box14695_5_gram0

theorem box14695_5_checked : box14695_5.withAngles row14695Pattern row14695Orientation.signs row14695Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14695Pattern) (s := row14695Orientation.signs) (cuts := row14695Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box14695_5_gram0)
    box14695_5_start_eq box14695_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
