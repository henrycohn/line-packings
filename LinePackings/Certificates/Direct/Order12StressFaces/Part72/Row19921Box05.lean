module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19921 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19921_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19921Pattern row19921Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box19921_5_start : Option (Grid 12) := box19921_5_startRows.map Grid.ofRows
private theorem box19921_5_start_eq : (some (angleStart row19921Pattern row19921Cuts (205635062673177, 206004498580110))) = box19921_5_start := by decide +kernel

private def box19921_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_5_start.bind (run row19921Orientation.signs 18 0xb3a7a3b7b3a7a3b7b3a7b26521537051502121303210a3b721532130321086b9b3a85471))).map Grid.toRows)
private def box19921_5_gram0_run0 : Option (Grid 12) := box19921_5_gram0_run0Rows.map Grid.ofRows
private theorem box19921_5_gram0_run0_eq : (box19921_5_start.bind (run row19921Orientation.signs 18 0xb3a7a3b7b3a7a3b7b3a7b26521537051502121303210a3b721532130321086b9b3a85471)) = box19921_5_gram0_run0 := by decide +kernel

private theorem box19921_5_gram0_run : box19921_5_start.bind (run row19921Orientation.signs 18 0xb3a7a3b7b3a7a3b7b3a7b26521537051502121303210a3b721532130321086b9b3a85471) = box19921_5_gram0_run0 :=
  box19921_5_gram0_run0_eq

private def box19921_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_5_gram0_run0 0 0 1 11 (112494026408898) false).map Grid.toRows)
private def box19921_5_gram0_left : Option (Grid 12) := box19921_5_gram0_leftRows.map Grid.ofRows
private theorem box19921_5_gram0_left_eq : splitChild? row19921Orientation.signs box19921_5_gram0_run0 0 0 1 11 (112494026408898) false = box19921_5_gram0_left := by decide +kernel

private def box19921_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_5_gram0_run0 0 0 1 11 (112494026408898) true).map Grid.toRows)
private def box19921_5_gram0_right : Option (Grid 12) := box19921_5_gram0_rightRows.map Grid.ofRows
private theorem box19921_5_gram0_right_eq : splitChild? row19921Orientation.signs box19921_5_gram0_run0 0 0 1 11 (112494026408898) true = box19921_5_gram0_right := by decide +kernel

private def box19921_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_5_gram0_left.bind (run row19921Orientation.signs 11 0x3210b253215365b2213032102153b451502121303210))).map Grid.toRows)
private def box19921_5_gram1_run0 : Option (Grid 12) := box19921_5_gram1_run0Rows.map Grid.ofRows
private theorem box19921_5_gram1_run0_eq : (box19921_5_gram0_left.bind (run row19921Orientation.signs 11 0x3210b253215365b2213032102153b451502121303210)) = box19921_5_gram1_run0 := by decide +kernel

private theorem box19921_5_gram1_run : box19921_5_gram0_left.bind (run row19921Orientation.signs 11 0x3210b253215365b2213032102153b451502121303210) = box19921_5_gram1_run0 :=
  box19921_5_gram1_run0_eq

private def box19921_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_5_gram1_run0 0 0 1 11 (65738790323292) false).map Grid.toRows)
private def box19921_5_gram1_left : Option (Grid 12) := box19921_5_gram1_leftRows.map Grid.ofRows
private theorem box19921_5_gram1_left_eq : splitChild? row19921Orientation.signs box19921_5_gram1_run0 0 0 1 11 (65738790323292) false = box19921_5_gram1_left := by decide +kernel

private def box19921_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_5_gram1_run0 0 0 1 11 (65738790323292) true).map Grid.toRows)
private def box19921_5_gram1_right : Option (Grid 12) := box19921_5_gram1_rightRows.map Grid.ofRows
private theorem box19921_5_gram1_right_eq : splitChild? row19921Orientation.signs box19921_5_gram1_run0 0 0 1 11 (65738790323292) true = box19921_5_gram1_right := by decide +kernel

private def box19921_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_5_gram1_left.bind (run row19921Orientation.signs 7 0x21b3b2532153b352b13232b1b231))).map Grid.toRows)
private def box19921_5_gram2_run0 : Option (Grid 12) := box19921_5_gram2_run0Rows.map Grid.ofRows
private theorem box19921_5_gram2_run0_eq : (box19921_5_gram1_left.bind (run row19921Orientation.signs 7 0x21b3b2532153b352b13232b1b231)) = box19921_5_gram2_run0 := by decide +kernel

private theorem box19921_5_gram2_run : box19921_5_gram1_left.bind (run row19921Orientation.signs 7 0x21b3b2532153b352b13232b1b231) = box19921_5_gram2_run0 :=
  box19921_5_gram2_run0_eq

def box19921_5_gram2 : Tree 12 := .close 7 0x21b3b2532153b352b13232b1b231
private theorem box19921_5_gram2_checked : box19921_5_gram2.checkToFrom row19921Orientation.signs (fun _ => false) box19921_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box19921_5_gram2_run (by decide +kernel)

private def box19921_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_5_gram1_right.bind (run row19921Orientation.signs 2 0xa1b7b051))).map Grid.toRows)
private def box19921_5_gram3_run0 : Option (Grid 12) := box19921_5_gram3_run0Rows.map Grid.ofRows
private theorem box19921_5_gram3_run0_eq : (box19921_5_gram1_right.bind (run row19921Orientation.signs 2 0xa1b7b051)) = box19921_5_gram3_run0 := by decide +kernel

private theorem box19921_5_gram3_run : box19921_5_gram1_right.bind (run row19921Orientation.signs 2 0xa1b7b051) = box19921_5_gram3_run0 :=
  box19921_5_gram3_run0_eq

private def box19921_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_5_gram3_run0 0 0 3 11 (-81350567702535) false).map Grid.toRows)
private def box19921_5_gram3_left : Option (Grid 12) := box19921_5_gram3_leftRows.map Grid.ofRows
private theorem box19921_5_gram3_left_eq : splitChild? row19921Orientation.signs box19921_5_gram3_run0 0 0 3 11 (-81350567702535) false = box19921_5_gram3_left := by decide +kernel

private def box19921_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_5_gram3_run0 0 0 3 11 (-81350567702535) true).map Grid.toRows)
private def box19921_5_gram3_right : Option (Grid 12) := box19921_5_gram3_rightRows.map Grid.ofRows
private theorem box19921_5_gram3_right_eq : splitChild? row19921Orientation.signs box19921_5_gram3_run0 0 0 3 11 (-81350567702535) true = box19921_5_gram3_right := by decide +kernel

private def box19921_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_5_gram3_left.bind (run row19921Orientation.signs 32 0x4062604260b1427172414031742143212130321042a643a5217472b3a263724021306320321021b642a661a4a2b3b253a25360b260b1b261423164b02130321021b642a6a1b561a4a5b3b073b253a25361b260b2615264b021303210b3a7a1b521b543a5a5b370b3b073b253725365b260b26052502121303210a3b7b3a721b5b073b253a3b7b3a772a3a3b7))).map Grid.toRows)
private def box19921_5_gram4_run0 : Option (Grid 12) := box19921_5_gram4_run0Rows.map Grid.ofRows
private theorem box19921_5_gram4_run0_eq : (box19921_5_gram3_left.bind (run row19921Orientation.signs 32 0x4062604260b1427172414031742143212130321042a643a5217472b3a263724021306320321021b642a661a4a2b3b253a25360b260b1b261423164b02130321021b642a6a1b561a4a5b3b073b253a25361b260b2615264b021303210b3a7a1b521b543a5a5b370b3b073b253725365b260b26052502121303210a3b7b3a721b5b073b253a3b7b3a772a3a3b7)) = box19921_5_gram4_run0 := by decide +kernel

private def box19921_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_5_gram4_run0.bind (run row19921Orientation.signs 32 0x4062604260b1427172414031742143212130321042a643a5217472b3a263724021306320321021b642a661a4a2b3b253a25360b260b1b261423164b02130321021b642a6a1b561a4a5b3b073))).map Grid.toRows)
private def box19921_5_gram4_run32 : Option (Grid 12) := box19921_5_gram4_run32Rows.map Grid.ofRows
private theorem box19921_5_gram4_run32_eq : (box19921_5_gram4_run0.bind (run row19921Orientation.signs 32 0x4062604260b1427172414031742143212130321042a643a5217472b3a263724021306320321021b642a661a4a2b3b253a25360b260b1b261423164b02130321021b642a6a1b561a4a5b3b073)) = box19921_5_gram4_run32 := by decide +kernel

private def box19921_5_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_5_gram4_run32.bind (run row19921Orientation.signs 6 0x4062604260b1427172414031))).map Grid.toRows)
private def box19921_5_gram4_run64 : Option (Grid 12) := box19921_5_gram4_run64Rows.map Grid.ofRows
private theorem box19921_5_gram4_run64_eq : (box19921_5_gram4_run32.bind (run row19921Orientation.signs 6 0x4062604260b1427172414031)) = box19921_5_gram4_run64 := by decide +kernel

private theorem box19921_5_gram4_run : box19921_5_gram3_left.bind (run row19921Orientation.signs 70 0x4062604260b1427172414031742143212130321042a643a5217472b3a263724021306320321021b642a661a4a2b3b253a25360b260b1b261423164b02130321021b642a6a1b561a4a5b3b073b253a25361b260b2615264b021303210b3a7a1b521b543a5a5b370b3b073b253725365b260b26052502121303210a3b7b3a721b5b073b253a3b7b3a772a3a3b7) = box19921_5_gram4_run64 :=
  run_from_eq row19921Orientation.signs 32 38 0x4062604260b1427172414031742143212130321042a643a5217472b3a263724021306320321021b642a661a4a2b3b253a25360b260b1b261423164b02130321021b642a6a1b561a4a5b3b073b253a25361b260b2615264b021303210b3a7a1b521b543a5a5b370b3b073b253725365b260b26052502121303210a3b7b3a721b5b073b253a3b7b3a772a3a3b7 box19921_5_gram4_run0_eq (run_from_eq row19921Orientation.signs 32 6 0x4062604260b1427172414031742143212130321042a643a5217472b3a263724021306320321021b642a661a4a2b3b253a25360b260b1b261423164b02130321021b642a6a1b561a4a5b3b073 box19921_5_gram4_run32_eq (box19921_5_gram4_run64_eq))

def box19921_5_gram4 : Tree 12 := .close 70 0x4062604260b1427172414031742143212130321042a643a5217472b3a263724021306320321021b642a661a4a2b3b253a25360b260b1b261423164b02130321021b642a6a1b561a4a5b3b073b253a25361b260b2615264b021303210b3a7a1b521b543a5a5b370b3b073b253725365b260b26052502121303210a3b7b3a721b5b073b253a3b7b3a772a3a3b7
private theorem box19921_5_gram4_checked : box19921_5_gram4.checkToFrom row19921Orientation.signs (fun _ => false) box19921_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box19921_5_gram4_run (by decide +kernel)

private def box19921_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_5_gram3_right.bind (run row19921Orientation.signs 15 0x61a464a363b261b2b152615232b1b2312130321063b8a1b521b5a5b3b253))).map Grid.toRows)
private def box19921_5_gram5_run0 : Option (Grid 12) := box19921_5_gram5_run0Rows.map Grid.ofRows
private theorem box19921_5_gram5_run0_eq : (box19921_5_gram3_right.bind (run row19921Orientation.signs 15 0x61a464a363b261b2b152615232b1b2312130321063b8a1b521b5a5b3b253)) = box19921_5_gram5_run0 := by decide +kernel

private theorem box19921_5_gram5_run : box19921_5_gram3_right.bind (run row19921Orientation.signs 15 0x61a464a363b261b2b152615232b1b2312130321063b8a1b521b5a5b3b253) = box19921_5_gram5_run0 :=
  box19921_5_gram5_run0_eq

def box19921_5_gram5 : Tree 12 := .close 15 0x61a464a363b261b2b152615232b1b2312130321063b8a1b521b5a5b3b253
private theorem box19921_5_gram5_checked : box19921_5_gram5.checkToFrom row19921Orientation.signs (fun _ => false) box19921_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box19921_5_gram5_run (by decide +kernel)

def box19921_5_gram3 : Tree 12 := .split 2 0xa1b7b051 3 11 (-81350567702535) box19921_5_gram4 box19921_5_gram5
private theorem box19921_5_gram3_checked : box19921_5_gram3.checkToFrom row19921Orientation.signs (fun _ => false) box19921_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box19921_5_gram3_run box19921_5_gram3_left_eq box19921_5_gram3_right_eq box19921_5_gram4_checked box19921_5_gram5_checked

def box19921_5_gram1 : Tree 12 := .split 11 0x3210b253215365b2213032102153b451502121303210 1 11 (65738790323292) box19921_5_gram2 box19921_5_gram3
private theorem box19921_5_gram1_checked : box19921_5_gram1.checkToFrom row19921Orientation.signs (fun _ => false) box19921_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box19921_5_gram1_run box19921_5_gram1_left_eq box19921_5_gram1_right_eq box19921_5_gram2_checked box19921_5_gram3_checked

private def box19921_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_5_gram0_right.bind (run row19921Orientation.signs 15 0x321021532130321021536052502121303210215321303210215321303210))).map Grid.toRows)
private def box19921_5_gram6_run0 : Option (Grid 12) := box19921_5_gram6_run0Rows.map Grid.ofRows
private theorem box19921_5_gram6_run0_eq : (box19921_5_gram0_right.bind (run row19921Orientation.signs 15 0x321021532130321021536052502121303210215321303210215321303210)) = box19921_5_gram6_run0 := by decide +kernel

private theorem box19921_5_gram6_run : box19921_5_gram0_right.bind (run row19921Orientation.signs 15 0x321021532130321021536052502121303210215321303210215321303210) = box19921_5_gram6_run0 :=
  box19921_5_gram6_run0_eq

private def box19921_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_5_gram6_run0 0 0 1 11 (159249262494504) false).map Grid.toRows)
private def box19921_5_gram6_left : Option (Grid 12) := box19921_5_gram6_leftRows.map Grid.ofRows
private theorem box19921_5_gram6_left_eq : splitChild? row19921Orientation.signs box19921_5_gram6_run0 0 0 1 11 (159249262494504) false = box19921_5_gram6_left := by decide +kernel

private def box19921_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_5_gram6_run0 0 0 1 11 (159249262494504) true).map Grid.toRows)
private def box19921_5_gram6_right : Option (Grid 12) := box19921_5_gram6_rightRows.map Grid.ofRows
private theorem box19921_5_gram6_right_eq : splitChild? row19921Orientation.signs box19921_5_gram6_run0 0 0 1 11 (159249262494504) true = box19921_5_gram6_right := by decide +kernel

private def box19921_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_5_gram6_left.bind (run row19921Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19921_5_gram7_run0 : Option (Grid 12) := box19921_5_gram7_run0Rows.map Grid.ofRows
private theorem box19921_5_gram7_run0_eq : (box19921_5_gram6_left.bind (run row19921Orientation.signs 1 0xb051)) = box19921_5_gram7_run0 := by decide +kernel

private theorem box19921_5_gram7_run : box19921_5_gram6_left.bind (run row19921Orientation.signs 1 0xb051) = box19921_5_gram7_run0 :=
  box19921_5_gram7_run0_eq

private def box19921_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_5_gram7_run0 0 0 3 11 (-81350567702535) false).map Grid.toRows)
private def box19921_5_gram7_left : Option (Grid 12) := box19921_5_gram7_leftRows.map Grid.ofRows
private theorem box19921_5_gram7_left_eq : splitChild? row19921Orientation.signs box19921_5_gram7_run0 0 0 3 11 (-81350567702535) false = box19921_5_gram7_left := by decide +kernel

private def box19921_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_5_gram7_run0 0 0 3 11 (-81350567702535) true).map Grid.toRows)
private def box19921_5_gram7_right : Option (Grid 12) := box19921_5_gram7_rightRows.map Grid.ofRows
private theorem box19921_5_gram7_right_eq : splitChild? row19921Orientation.signs box19921_5_gram7_run0 0 0 3 11 (-81350567702535) true = box19921_5_gram7_right := by decide +kernel

private def box19921_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_5_gram7_left.bind (run row19921Orientation.signs 32 0x85a38073a253a15360b28471423142a681b543a5a8b387b3a5b372b3a1b385a3b073b253a25364b0b3a7a3b7b3a7a3b7b3a7a5b3b48061806120a3b7b3a760b260818471a3b7b3a781b561a4a8b3a1b385a38073b253a153615264b0a3b7b3a7a8b387b3a5b370b3b07365b260b2a3b7b3a7b073b2537253a3b7b3a772a3a3b7))).map Grid.toRows)
private def box19921_5_gram8_run0 : Option (Grid 12) := box19921_5_gram8_run0Rows.map Grid.ofRows
private theorem box19921_5_gram8_run0_eq : (box19921_5_gram7_left.bind (run row19921Orientation.signs 32 0x85a38073a253a15360b28471423142a681b543a5a8b387b3a5b372b3a1b385a3b073b253a25364b0b3a7a3b7b3a7a3b7b3a7a5b3b48061806120a3b7b3a760b260818471a3b7b3a781b561a4a8b3a1b385a38073b253a153615264b0a3b7b3a7a8b387b3a5b370b3b07365b260b2a3b7b3a7b073b2537253a3b7b3a772a3a3b7)) = box19921_5_gram8_run0 := by decide +kernel

private def box19921_5_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_5_gram8_run0.bind (run row19921Orientation.signs 32 0x85a38073a253a15360b28471423142a681b543a5a8b387b3a5b372b3a1b385a3b073b253a25364b0b3a7a3b7b3a7a3b7b3a7a5b3b48061806120a3b7b3a760b2))).map Grid.toRows)
private def box19921_5_gram8_run32 : Option (Grid 12) := box19921_5_gram8_run32Rows.map Grid.ofRows
private theorem box19921_5_gram8_run32_eq : (box19921_5_gram8_run0.bind (run row19921Orientation.signs 32 0x85a38073a253a15360b28471423142a681b543a5a8b387b3a5b372b3a1b385a3b073b253a25364b0b3a7a3b7b3a7a3b7b3a7a5b3b48061806120a3b7b3a760b2)) = box19921_5_gram8_run32 := by decide +kernel

private theorem box19921_5_gram8_run : box19921_5_gram7_left.bind (run row19921Orientation.signs 64 0x85a38073a253a15360b28471423142a681b543a5a8b387b3a5b372b3a1b385a3b073b253a25364b0b3a7a3b7b3a7a3b7b3a7a5b3b48061806120a3b7b3a760b260818471a3b7b3a781b561a4a8b3a1b385a38073b253a153615264b0a3b7b3a7a8b387b3a5b370b3b07365b260b2a3b7b3a7b073b2537253a3b7b3a772a3a3b7) = box19921_5_gram8_run32 :=
  run_from_eq row19921Orientation.signs 32 32 0x85a38073a253a15360b28471423142a681b543a5a8b387b3a5b372b3a1b385a3b073b253a25364b0b3a7a3b7b3a7a3b7b3a7a5b3b48061806120a3b7b3a760b260818471a3b7b3a781b561a4a8b3a1b385a38073b253a153615264b0a3b7b3a7a8b387b3a5b370b3b07365b260b2a3b7b3a7b073b2537253a3b7b3a772a3a3b7 box19921_5_gram8_run0_eq (box19921_5_gram8_run32_eq)

private def box19921_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_5_gram8_run32 0 0 1 11 (135871644451701) false).map Grid.toRows)
private def box19921_5_gram8_left : Option (Grid 12) := box19921_5_gram8_leftRows.map Grid.ofRows
private theorem box19921_5_gram8_left_eq : splitChild? row19921Orientation.signs box19921_5_gram8_run32 0 0 1 11 (135871644451701) false = box19921_5_gram8_left := by decide +kernel

private def box19921_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_5_gram8_run32 0 0 1 11 (135871644451701) true).map Grid.toRows)
private def box19921_5_gram8_right : Option (Grid 12) := box19921_5_gram8_rightRows.map Grid.ofRows
private theorem box19921_5_gram8_right_eq : splitChild? row19921Orientation.signs box19921_5_gram8_run32 0 0 1 11 (135871644451701) true = box19921_5_gram8_right := by decide +kernel

private def box19921_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_5_gram8_left.bind (run row19921Orientation.signs 32 0xa543543243212130321042a6217472b3b253a2537142647143714231742172402130321042a643a561a4217472b376a3b253a25363b261b271425432a1326471547142317421724021306320321042a643a561a4217472b376a3b253a25363b261b271425432a132608164714231724021306320321042a661a4217472b376a3b253a25363b261b2a1326081647186b0724021306320321086b942a6b98661a4217472b376a3b253a25363b261b260b2a1326081647186b0724021306320321086b942a6b98661a4217472b376a3b253a25363b261b260b2608186b064b0724021306320321042a6217472b3b253a25361b260b2608172402130321086b942a6b98661a4217472b3b253a25361b264b0b48072402130321086b942a6b9862174847186b064b0b480724042a681b570b3b05164b0b480))).map Grid.toRows)
private def box19921_5_gram9_run0 : Option (Grid 12) := box19921_5_gram9_run0Rows.map Grid.ofRows
private theorem box19921_5_gram9_run0_eq : (box19921_5_gram8_left.bind (run row19921Orientation.signs 32 0xa543543243212130321042a6217472b3b253a2537142647143714231742172402130321042a643a561a4217472b376a3b253a25363b261b271425432a1326471547142317421724021306320321042a643a561a4217472b376a3b253a25363b261b271425432a132608164714231724021306320321042a661a4217472b376a3b253a25363b261b2a1326081647186b0724021306320321086b942a6b98661a4217472b376a3b253a25363b261b260b2a1326081647186b0724021306320321086b942a6b98661a4217472b376a3b253a25363b261b260b2608186b064b0724021306320321042a6217472b3b253a25361b260b2608172402130321086b942a6b98661a4217472b3b253a25361b264b0b48072402130321086b942a6b9862174847186b064b0b480724042a681b570b3b05164b0b480)) = box19921_5_gram9_run0 := by decide +kernel

private def box19921_5_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_5_gram9_run0.bind (run row19921Orientation.signs 32 0xa543543243212130321042a6217472b3b253a2537142647143714231742172402130321042a643a561a4217472b376a3b253a25363b261b271425432a1326471547142317421724021306320321042a643a561a4217472b376a3b253a25363b261b271425432a132608164714231724021306320321042a661a4217472b376a3b253a25363b261b2a1326081647186b0724021306320321086b942a6b98661a4217472b376a3b253a25363b261b260b2a1326081647186b0724021306320321086b942a6b98661a4217472b376a3b253a25363b261b260b2608186b064b0724021306320321042a6217472b3b253a25361b260b26081))).map Grid.toRows)
private def box19921_5_gram9_run32 : Option (Grid 12) := box19921_5_gram9_run32Rows.map Grid.ofRows
private theorem box19921_5_gram9_run32_eq : (box19921_5_gram9_run0.bind (run row19921Orientation.signs 32 0xa543543243212130321042a6217472b3b253a2537142647143714231742172402130321042a643a561a4217472b376a3b253a25363b261b271425432a1326471547142317421724021306320321042a643a561a4217472b376a3b253a25363b261b271425432a132608164714231724021306320321042a661a4217472b376a3b253a25363b261b2a1326081647186b0724021306320321086b942a6b98661a4217472b376a3b253a25363b261b260b2a1326081647186b0724021306320321086b942a6b98661a4217472b376a3b253a25363b261b260b2608186b064b0724021306320321042a6217472b3b253a25361b260b26081)) = box19921_5_gram9_run32 := by decide +kernel

private def box19921_5_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_5_gram9_run32.bind (run row19921Orientation.signs 32 0xa543543243212130321042a6217472b3b253a2537142647143714231742172402130321042a643a561a4217472b376a3b253a25363b261b271425432a1326471547142317421724021306320321042a643a561a4217472b376a3b253a25363b261b271425432a132608164714231724021306320321042a661a4217472b376a3b253a25363b261b2a1326081647186b0724021306320321086b942a6b98661a4217472b376a3b253a25363b261b260b2a13260816471))).map Grid.toRows)
private def box19921_5_gram9_run64 : Option (Grid 12) := box19921_5_gram9_run64Rows.map Grid.ofRows
private theorem box19921_5_gram9_run64_eq : (box19921_5_gram9_run32.bind (run row19921Orientation.signs 32 0xa543543243212130321042a6217472b3b253a2537142647143714231742172402130321042a643a561a4217472b376a3b253a25363b261b271425432a1326471547142317421724021306320321042a643a561a4217472b376a3b253a25363b261b271425432a132608164714231724021306320321042a661a4217472b376a3b253a25363b261b2a1326081647186b0724021306320321086b942a6b98661a4217472b376a3b253a25363b261b260b2a13260816471)) = box19921_5_gram9_run64 := by decide +kernel

private def box19921_5_gram9_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_5_gram9_run64.bind (run row19921Orientation.signs 32 0xa543543243212130321042a6217472b3b253a2537142647143714231742172402130321042a643a561a4217472b376a3b253a25363b261b271425432a1326471547142317421724021306320321042a643a561a4217472b376a3b253a25363b261b271425432a1326081647142317240213063203210))).map Grid.toRows)
private def box19921_5_gram9_run96 : Option (Grid 12) := box19921_5_gram9_run96Rows.map Grid.ofRows
private theorem box19921_5_gram9_run96_eq : (box19921_5_gram9_run64.bind (run row19921Orientation.signs 32 0xa543543243212130321042a6217472b3b253a2537142647143714231742172402130321042a643a561a4217472b376a3b253a25363b261b271425432a1326471547142317421724021306320321042a643a561a4217472b376a3b253a25363b261b271425432a1326081647142317240213063203210)) = box19921_5_gram9_run96 := by decide +kernel

private def box19921_5_gram9_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_5_gram9_run96.bind (run row19921Orientation.signs 27 0xa543543243212130321042a6217472b3b253a2537142647143714231742172402130321042a643a561a4217472b376a3b253a25363b2))).map Grid.toRows)
private def box19921_5_gram9_run128 : Option (Grid 12) := box19921_5_gram9_run128Rows.map Grid.ofRows
private theorem box19921_5_gram9_run128_eq : (box19921_5_gram9_run96.bind (run row19921Orientation.signs 27 0xa543543243212130321042a6217472b3b253a2537142647143714231742172402130321042a643a561a4217472b376a3b253a25363b2)) = box19921_5_gram9_run128 := by decide +kernel

private theorem box19921_5_gram9_run : box19921_5_gram8_left.bind (run row19921Orientation.signs 155 0xa543543243212130321042a6217472b3b253a2537142647143714231742172402130321042a643a561a4217472b376a3b253a25363b261b271425432a1326471547142317421724021306320321042a643a561a4217472b376a3b253a25363b261b271425432a132608164714231724021306320321042a661a4217472b376a3b253a25363b261b2a1326081647186b0724021306320321086b942a6b98661a4217472b376a3b253a25363b261b260b2a1326081647186b0724021306320321086b942a6b98661a4217472b376a3b253a25363b261b260b2608186b064b0724021306320321042a6217472b3b253a25361b260b2608172402130321086b942a6b98661a4217472b3b253a25361b264b0b48072402130321086b942a6b9862174847186b064b0b480724042a681b570b3b05164b0b480) = box19921_5_gram9_run128 :=
  run_from_eq row19921Orientation.signs 32 123 0xa543543243212130321042a6217472b3b253a2537142647143714231742172402130321042a643a561a4217472b376a3b253a25363b261b271425432a1326471547142317421724021306320321042a643a561a4217472b376a3b253a25363b261b271425432a132608164714231724021306320321042a661a4217472b376a3b253a25363b261b2a1326081647186b0724021306320321086b942a6b98661a4217472b376a3b253a25363b261b260b2a1326081647186b0724021306320321086b942a6b98661a4217472b376a3b253a25363b261b260b2608186b064b0724021306320321042a6217472b3b253a25361b260b2608172402130321086b942a6b98661a4217472b3b253a25361b264b0b48072402130321086b942a6b9862174847186b064b0b480724042a681b570b3b05164b0b480 box19921_5_gram9_run0_eq (run_from_eq row19921Orientation.signs 32 91 0xa543543243212130321042a6217472b3b253a2537142647143714231742172402130321042a643a561a4217472b376a3b253a25363b261b271425432a1326471547142317421724021306320321042a643a561a4217472b376a3b253a25363b261b271425432a132608164714231724021306320321042a661a4217472b376a3b253a25363b261b2a1326081647186b0724021306320321086b942a6b98661a4217472b376a3b253a25363b261b260b2a1326081647186b0724021306320321086b942a6b98661a4217472b376a3b253a25363b261b260b2608186b064b0724021306320321042a6217472b3b253a25361b260b26081 box19921_5_gram9_run32_eq (run_from_eq row19921Orientation.signs 32 59 0xa543543243212130321042a6217472b3b253a2537142647143714231742172402130321042a643a561a4217472b376a3b253a25363b261b271425432a1326471547142317421724021306320321042a643a561a4217472b376a3b253a25363b261b271425432a132608164714231724021306320321042a661a4217472b376a3b253a25363b261b2a1326081647186b0724021306320321086b942a6b98661a4217472b376a3b253a25363b261b260b2a13260816471 box19921_5_gram9_run64_eq (run_from_eq row19921Orientation.signs 32 27 0xa543543243212130321042a6217472b3b253a2537142647143714231742172402130321042a643a561a4217472b376a3b253a25363b261b271425432a1326471547142317421724021306320321042a643a561a4217472b376a3b253a25363b261b271425432a1326081647142317240213063203210 box19921_5_gram9_run96_eq (box19921_5_gram9_run128_eq))))

def box19921_5_gram9 : Tree 12 := .close 155 0xa543543243212130321042a6217472b3b253a2537142647143714231742172402130321042a643a561a4217472b376a3b253a25363b261b271425432a1326471547142317421724021306320321042a643a561a4217472b376a3b253a25363b261b271425432a132608164714231724021306320321042a661a4217472b376a3b253a25363b261b2a1326081647186b0724021306320321086b942a6b98661a4217472b376a3b253a25363b261b260b2a1326081647186b0724021306320321086b942a6b98661a4217472b376a3b253a25363b261b260b2608186b064b0724021306320321042a6217472b3b253a25361b260b2608172402130321086b942a6b98661a4217472b3b253a25361b264b0b48072402130321086b942a6b9862174847186b064b0b480724042a681b570b3b05164b0b480
private theorem box19921_5_gram9_checked : box19921_5_gram9.checkToFrom row19921Orientation.signs (fun _ => false) box19921_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box19921_5_gram9_run (by decide +kernel)

private def box19921_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_5_gram8_right.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_5_gram10_run0 : Option (Grid 12) := box19921_5_gram10_run0Rows.map Grid.ofRows
private theorem box19921_5_gram10_run0_eq : (box19921_5_gram8_right.bind (run row19921Orientation.signs 1 0xb031)) = box19921_5_gram10_run0 := by decide +kernel

private theorem box19921_5_gram10_run : box19921_5_gram8_right.bind (run row19921Orientation.signs 1 0xb031) = box19921_5_gram10_run0 :=
  box19921_5_gram10_run0_eq

def box19921_5_gram10 : Tree 12 := .close 1 0xb031
private theorem box19921_5_gram10_checked : box19921_5_gram10.checkToFrom row19921Orientation.signs (fun _ => false) box19921_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box19921_5_gram10_run (by decide +kernel)

def box19921_5_gram8 : Tree 12 := .split 64 0x85a38073a253a15360b28471423142a681b543a5a8b387b3a5b372b3a1b385a3b073b253a25364b0b3a7a3b7b3a7a3b7b3a7a5b3b48061806120a3b7b3a760b260818471a3b7b3a781b561a4a8b3a1b385a38073b253a153615264b0a3b7b3a7a8b387b3a5b370b3b07365b260b2a3b7b3a7b073b2537253a3b7b3a772a3a3b7 1 11 (135871644451701) box19921_5_gram9 box19921_5_gram10
private theorem box19921_5_gram8_checked : box19921_5_gram8.checkToFrom row19921Orientation.signs (fun _ => false) box19921_5_gram7_left = true :=
  Tree.checkToFrom_split_eq box19921_5_gram8_run box19921_5_gram8_left_eq box19921_5_gram8_right_eq box19921_5_gram9_checked box19921_5_gram10_checked

private def box19921_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_5_gram7_right.bind (run row19921Orientation.signs 17 0xa15361806120a3b781b543a585a360b263b8b3a8a8b7a3b772b587b3a5b3b083b253))).map Grid.toRows)
private def box19921_5_gram11_run0 : Option (Grid 12) := box19921_5_gram11_run0Rows.map Grid.ofRows
private theorem box19921_5_gram11_run0_eq : (box19921_5_gram7_right.bind (run row19921Orientation.signs 17 0xa15361806120a3b781b543a585a360b263b8b3a8a8b7a3b772b587b3a5b3b083b253)) = box19921_5_gram11_run0 := by decide +kernel

private theorem box19921_5_gram11_run : box19921_5_gram7_right.bind (run row19921Orientation.signs 17 0xa15361806120a3b781b543a585a360b263b8b3a8a8b7a3b772b587b3a5b3b083b253) = box19921_5_gram11_run0 :=
  box19921_5_gram11_run0_eq

private def box19921_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_5_gram11_run0 0 0 1 11 (135871644451701) false).map Grid.toRows)
private def box19921_5_gram11_left : Option (Grid 12) := box19921_5_gram11_leftRows.map Grid.ofRows
private theorem box19921_5_gram11_left_eq : splitChild? row19921Orientation.signs box19921_5_gram11_run0 0 0 1 11 (135871644451701) false = box19921_5_gram11_left := by decide +kernel

private def box19921_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_5_gram11_run0 0 0 1 11 (135871644451701) true).map Grid.toRows)
private def box19921_5_gram11_right : Option (Grid 12) := box19921_5_gram11_rightRows.map Grid.ofRows
private theorem box19921_5_gram11_right_eq : splitChild? row19921Orientation.signs box19921_5_gram11_run0 0 0 1 11 (135871644451701) true = box19921_5_gram11_right := by decide +kernel

private def box19921_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_5_gram11_left.bind (run row19921Orientation.signs 32 0x42a661a476a3b253a25363b261b2647142312130321042a621b561a476a3b253a25363b261b264712130321021b561a476a3b25363b261b264712130321021b561a476a3b253213032102130321021b5b25363b2321021b5b25364b021303210a1b8a1b581b521b561b2b051))).map Grid.toRows)
private def box19921_5_gram12_run0 : Option (Grid 12) := box19921_5_gram12_run0Rows.map Grid.ofRows
private theorem box19921_5_gram12_run0_eq : (box19921_5_gram11_left.bind (run row19921Orientation.signs 32 0x42a661a476a3b253a25363b261b2647142312130321042a621b561a476a3b253a25363b261b264712130321021b561a476a3b25363b261b264712130321021b561a476a3b253213032102130321021b5b25363b2321021b5b25364b021303210a1b8a1b581b521b561b2b051)) = box19921_5_gram12_run0 := by decide +kernel

private def box19921_5_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_5_gram12_run0.bind (run row19921Orientation.signs 22 0x42a661a476a3b253a25363b261b2647142312130321042a621b561a476a3b253a25363b261b2647121303210))).map Grid.toRows)
private def box19921_5_gram12_run32 : Option (Grid 12) := box19921_5_gram12_run32Rows.map Grid.ofRows
private theorem box19921_5_gram12_run32_eq : (box19921_5_gram12_run0.bind (run row19921Orientation.signs 22 0x42a661a476a3b253a25363b261b2647142312130321042a621b561a476a3b253a25363b261b2647121303210)) = box19921_5_gram12_run32 := by decide +kernel

private theorem box19921_5_gram12_run : box19921_5_gram11_left.bind (run row19921Orientation.signs 54 0x42a661a476a3b253a25363b261b2647142312130321042a621b561a476a3b253a25363b261b264712130321021b561a476a3b25363b261b264712130321021b561a476a3b253213032102130321021b5b25363b2321021b5b25364b021303210a1b8a1b581b521b561b2b051) = box19921_5_gram12_run32 :=
  run_from_eq row19921Orientation.signs 32 22 0x42a661a476a3b253a25363b261b2647142312130321042a621b561a476a3b253a25363b261b264712130321021b561a476a3b25363b261b264712130321021b561a476a3b253213032102130321021b5b25363b2321021b5b25364b021303210a1b8a1b581b521b561b2b051 box19921_5_gram12_run0_eq (box19921_5_gram12_run32_eq)

private def box19921_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_5_gram12_run32 0 0 3 11 (-66573097486548) false).map Grid.toRows)
private def box19921_5_gram12_left : Option (Grid 12) := box19921_5_gram12_leftRows.map Grid.ofRows
private theorem box19921_5_gram12_left_eq : splitChild? row19921Orientation.signs box19921_5_gram12_run32 0 0 3 11 (-66573097486548) false = box19921_5_gram12_left := by decide +kernel

private def box19921_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_5_gram12_run32 0 0 3 11 (-66573097486548) true).map Grid.toRows)
private def box19921_5_gram12_right : Option (Grid 12) := box19921_5_gram12_rightRows.map Grid.ofRows
private theorem box19921_5_gram12_right_eq : splitChild? row19921Orientation.signs box19921_5_gram12_run32 0 0 3 11 (-66573097486548) true = box19921_5_gram12_right := by decide +kernel

private def box19921_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_5_gram12_left.bind (run row19921Orientation.signs 32 0xb672764264714271b26172414231742172402130321042a643a561a42174a2b372b376a3a173b253a25363b261b264714231724021303210a3b742a6a1b543a52174a5b3a2b372b370b376a3b073b25363b264713210))).map Grid.toRows)
private def box19921_5_gram13_run0 : Option (Grid 12) := box19921_5_gram13_run0Rows.map Grid.ofRows
private theorem box19921_5_gram13_run0_eq : (box19921_5_gram12_left.bind (run row19921Orientation.signs 32 0xb672764264714271b26172414231742172402130321042a643a561a42174a2b372b376a3a173b253a25363b261b264714231724021303210a3b742a6a1b543a52174a5b3a2b372b370b376a3b073b25363b264713210)) = box19921_5_gram13_run0 := by decide +kernel

private def box19921_5_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_5_gram13_run0.bind (run row19921Orientation.signs 11 0xb672764264714271b261724142317421724021303210))).map Grid.toRows)
private def box19921_5_gram13_run32 : Option (Grid 12) := box19921_5_gram13_run32Rows.map Grid.ofRows
private theorem box19921_5_gram13_run32_eq : (box19921_5_gram13_run0.bind (run row19921Orientation.signs 11 0xb672764264714271b261724142317421724021303210)) = box19921_5_gram13_run32 := by decide +kernel

private theorem box19921_5_gram13_run : box19921_5_gram12_left.bind (run row19921Orientation.signs 43 0xb672764264714271b26172414231742172402130321042a643a561a42174a2b372b376a3a173b253a25363b261b264714231724021303210a3b742a6a1b543a52174a5b3a2b372b370b376a3b073b25363b264713210) = box19921_5_gram13_run32 :=
  run_from_eq row19921Orientation.signs 32 11 0xb672764264714271b26172414231742172402130321042a643a561a42174a2b372b376a3a173b253a25363b261b264714231724021303210a3b742a6a1b543a52174a5b3a2b372b370b376a3b073b25363b264713210 box19921_5_gram13_run0_eq (box19921_5_gram13_run32_eq)

def box19921_5_gram13 : Tree 12 := .close 43 0xb672764264714271b26172414231742172402130321042a643a561a42174a2b372b376a3a173b253a25363b261b264714231724021303210a3b742a6a1b543a52174a5b3a2b372b370b376a3b073b25363b264713210
private theorem box19921_5_gram13_checked : box19921_5_gram13.checkToFrom row19921Orientation.signs (fun _ => false) box19921_5_gram12_left = true :=
  Tree.checkToFrom_close_eq box19921_5_gram13_run (by decide +kernel)

private def box19921_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_5_gram12_right.bind (run row19921Orientation.signs 22 0x21a6a29661a492b3a983a17393b261b2b942b4212130b4203210a3b892a642a6a1b521b5a5b3a2b3b073b253))).map Grid.toRows)
private def box19921_5_gram14_run0 : Option (Grid 12) := box19921_5_gram14_run0Rows.map Grid.ofRows
private theorem box19921_5_gram14_run0_eq : (box19921_5_gram12_right.bind (run row19921Orientation.signs 22 0x21a6a29661a492b3a983a17393b261b2b942b4212130b4203210a3b892a642a6a1b521b5a5b3a2b3b073b253)) = box19921_5_gram14_run0 := by decide +kernel

private theorem box19921_5_gram14_run : box19921_5_gram12_right.bind (run row19921Orientation.signs 22 0x21a6a29661a492b3a983a17393b261b2b942b4212130b4203210a3b892a642a6a1b521b5a5b3a2b3b073b253) = box19921_5_gram14_run0 :=
  box19921_5_gram14_run0_eq

def box19921_5_gram14 : Tree 12 := .close 22 0x21a6a29661a492b3a983a17393b261b2b942b4212130b4203210a3b892a642a6a1b521b5a5b3a2b3b073b253
private theorem box19921_5_gram14_checked : box19921_5_gram14.checkToFrom row19921Orientation.signs (fun _ => false) box19921_5_gram12_right = true :=
  Tree.checkToFrom_close_eq box19921_5_gram14_run (by decide +kernel)

def box19921_5_gram12 : Tree 12 := .split 54 0x42a661a476a3b253a25363b261b2647142312130321042a621b561a476a3b253a25363b261b264712130321021b561a476a3b25363b261b264712130321021b561a476a3b253213032102130321021b5b25363b2321021b5b25364b021303210a1b8a1b581b521b561b2b051 3 11 (-66573097486548) box19921_5_gram13 box19921_5_gram14
private theorem box19921_5_gram12_checked : box19921_5_gram12.checkToFrom row19921Orientation.signs (fun _ => false) box19921_5_gram11_left = true :=
  Tree.checkToFrom_split_eq box19921_5_gram12_run box19921_5_gram12_left_eq box19921_5_gram12_right_eq box19921_5_gram13_checked box19921_5_gram14_checked

private def box19921_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_5_gram11_right.bind (run row19921Orientation.signs 22 0xb162b65265b1b261b62161802130321086b921b6b98661a460b2b08186b064b0b460a1b881b560b2b081b051))).map Grid.toRows)
private def box19921_5_gram15_run0 : Option (Grid 12) := box19921_5_gram15_run0Rows.map Grid.ofRows
private theorem box19921_5_gram15_run0_eq : (box19921_5_gram11_right.bind (run row19921Orientation.signs 22 0xb162b65265b1b261b62161802130321086b921b6b98661a460b2b08186b064b0b460a1b881b560b2b081b051)) = box19921_5_gram15_run0 := by decide +kernel

private theorem box19921_5_gram15_run : box19921_5_gram11_right.bind (run row19921Orientation.signs 22 0xb162b65265b1b261b62161802130321086b921b6b98661a460b2b08186b064b0b460a1b881b560b2b081b051) = box19921_5_gram15_run0 :=
  box19921_5_gram15_run0_eq

def box19921_5_gram15 : Tree 12 := .close 22 0xb162b65265b1b261b62161802130321086b921b6b98661a460b2b08186b064b0b460a1b881b560b2b081b051
private theorem box19921_5_gram15_checked : box19921_5_gram15.checkToFrom row19921Orientation.signs (fun _ => false) box19921_5_gram11_right = true :=
  Tree.checkToFrom_close_eq box19921_5_gram15_run (by decide +kernel)

def box19921_5_gram11 : Tree 12 := .split 17 0xa15361806120a3b781b543a585a360b263b8b3a8a8b7a3b772b587b3a5b3b083b253 1 11 (135871644451701) box19921_5_gram12 box19921_5_gram15
private theorem box19921_5_gram11_checked : box19921_5_gram11.checkToFrom row19921Orientation.signs (fun _ => false) box19921_5_gram7_right = true :=
  Tree.checkToFrom_split_eq box19921_5_gram11_run box19921_5_gram11_left_eq box19921_5_gram11_right_eq box19921_5_gram12_checked box19921_5_gram15_checked

def box19921_5_gram7 : Tree 12 := .split 1 0xb051 3 11 (-81350567702535) box19921_5_gram8 box19921_5_gram11
private theorem box19921_5_gram7_checked : box19921_5_gram7.checkToFrom row19921Orientation.signs (fun _ => false) box19921_5_gram6_left = true :=
  Tree.checkToFrom_split_eq box19921_5_gram7_run box19921_5_gram7_left_eq box19921_5_gram7_right_eq box19921_5_gram8_checked box19921_5_gram11_checked

private def box19921_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_5_gram6_right.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_5_gram16_run0 : Option (Grid 12) := box19921_5_gram16_run0Rows.map Grid.ofRows
private theorem box19921_5_gram16_run0_eq : (box19921_5_gram6_right.bind (run row19921Orientation.signs 1 0xb031)) = box19921_5_gram16_run0 := by decide +kernel

private theorem box19921_5_gram16_run : box19921_5_gram6_right.bind (run row19921Orientation.signs 1 0xb031) = box19921_5_gram16_run0 :=
  box19921_5_gram16_run0_eq

def box19921_5_gram16 : Tree 12 := .close 1 0xb031
private theorem box19921_5_gram16_checked : box19921_5_gram16.checkToFrom row19921Orientation.signs (fun _ => false) box19921_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box19921_5_gram16_run (by decide +kernel)

def box19921_5_gram6 : Tree 12 := .split 15 0x321021532130321021536052502121303210215321303210215321303210 1 11 (159249262494504) box19921_5_gram7 box19921_5_gram16
private theorem box19921_5_gram6_checked : box19921_5_gram6.checkToFrom row19921Orientation.signs (fun _ => false) box19921_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box19921_5_gram6_run box19921_5_gram6_left_eq box19921_5_gram6_right_eq box19921_5_gram7_checked box19921_5_gram16_checked

def box19921_5_gram0 : Tree 12 := .split 18 0xb3a7a3b7b3a7a3b7b3a7b26521537051502121303210a3b721532130321086b9b3a85471 1 11 (112494026408898) box19921_5_gram1 box19921_5_gram6
private theorem box19921_5_gram0_checked : box19921_5_gram0.checkToFrom row19921Orientation.signs (fun _ => false) box19921_5_start = true :=
  Tree.checkToFrom_split_eq box19921_5_gram0_run box19921_5_gram0_left_eq box19921_5_gram0_right_eq box19921_5_gram1_checked box19921_5_gram6_checked

def box19921_5 : CoherenceTree 12 := .box box19921_5_gram0

theorem box19921_5_checked : box19921_5.withAngles row19921Pattern row19921Orientation.signs row19921Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19921Pattern) (s := row19921Orientation.signs) (cuts := row19921Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box19921_5_gram0)
    box19921_5_start_eq box19921_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
