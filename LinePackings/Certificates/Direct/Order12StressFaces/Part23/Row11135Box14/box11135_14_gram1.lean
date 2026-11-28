module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11135Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11135Box14.Bounds

/-! # Gram checks for row 11135 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11135_14_gram1_run : box11135_14_gram0_left.bind (run row11135Orientation.signs 0 0x0) = box11135_14_gram0_left :=
  run_from_zero row11135Orientation.signs 0 box11135_14_gram0_left

private def box11135_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_14_gram0_left 0 0 3 4 (105567968823889) false).map Grid.toRows)
private def box11135_14_gram1_left : Option (Grid 12) := box11135_14_gram1_leftRows.map Grid.ofRows
private theorem box11135_14_gram1_left_eq : splitChild? row11135Orientation.signs box11135_14_gram0_left 0 0 3 4 (105567968823889) false = box11135_14_gram1_left := by decide +kernel

private def box11135_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_14_gram0_left 0 0 3 4 (105567968823889) true).map Grid.toRows)
private def box11135_14_gram1_right : Option (Grid 12) := box11135_14_gram1_rightRows.map Grid.ofRows
private theorem box11135_14_gram1_right_eq : splitChild? row11135Orientation.signs box11135_14_gram0_left 0 0 3 4 (105567968823889) true = box11135_14_gram1_right := by decide +kernel

private def box11135_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_14_gram1_left.bind (run row11135Orientation.signs 2 0x32102140))).map Grid.toRows)
private def box11135_14_gram2_run0 : Option (Grid 12) := box11135_14_gram2_run0Rows.map Grid.ofRows
private theorem box11135_14_gram2_run0_eq : (box11135_14_gram1_left.bind (run row11135Orientation.signs 2 0x32102140)) = box11135_14_gram2_run0 := by decide +kernel

private theorem box11135_14_gram2_run : box11135_14_gram1_left.bind (run row11135Orientation.signs 2 0x32102140) = box11135_14_gram2_run0 :=
  box11135_14_gram2_run0_eq

private def box11135_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_14_gram2_run0 0 0 3 6 (73415297036049) false).map Grid.toRows)
private def box11135_14_gram2_left : Option (Grid 12) := box11135_14_gram2_leftRows.map Grid.ofRows
private theorem box11135_14_gram2_left_eq : splitChild? row11135Orientation.signs box11135_14_gram2_run0 0 0 3 6 (73415297036049) false = box11135_14_gram2_left := by decide +kernel

private def box11135_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_14_gram2_run0 0 0 3 6 (73415297036049) true).map Grid.toRows)
private def box11135_14_gram2_right : Option (Grid 12) := box11135_14_gram2_rightRows.map Grid.ofRows
private theorem box11135_14_gram2_right_eq : splitChild? row11135Orientation.signs box11135_14_gram2_run0 0 0 3 6 (73415297036049) true = box11135_14_gram2_right := by decide +kernel

private def box11135_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_14_gram2_left.bind (run row11135Orientation.signs 17 0x4320329663949243403132404396403193b8b9a74396ba6393b8b9a7b376a673ba63))).map Grid.toRows)
private def box11135_14_gram3_run0 : Option (Grid 12) := box11135_14_gram3_run0Rows.map Grid.ofRows
private theorem box11135_14_gram3_run0_eq : (box11135_14_gram2_left.bind (run row11135Orientation.signs 17 0x4320329663949243403132404396403193b8b9a74396ba6393b8b9a7b376a673ba63)) = box11135_14_gram3_run0 := by decide +kernel

private theorem box11135_14_gram3_run : box11135_14_gram2_left.bind (run row11135Orientation.signs 17 0x4320329663949243403132404396403193b8b9a74396ba6393b8b9a7b376a673ba63) = box11135_14_gram3_run0 :=
  box11135_14_gram3_run0_eq

def box11135_14_gram3 : Tree 12 := .close 17 0x4320329663949243403132404396403193b8b9a74396ba6393b8b9a7b376a673ba63
private theorem box11135_14_gram3_checked : box11135_14_gram3.checkToFrom row11135Orientation.signs (fun _ => false) box11135_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box11135_14_gram3_run (by decide +kernel)

private theorem box11135_14_gram4_run : box11135_14_gram2_right.bind (run row11135Orientation.signs 0 0x0) = box11135_14_gram2_right :=
  run_from_zero row11135Orientation.signs 0 box11135_14_gram2_right

private def box11135_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_14_gram2_right 0 0 3 4 (67173165541299) false).map Grid.toRows)
private def box11135_14_gram4_left : Option (Grid 12) := box11135_14_gram4_leftRows.map Grid.ofRows
private theorem box11135_14_gram4_left_eq : splitChild? row11135Orientation.signs box11135_14_gram2_right 0 0 3 4 (67173165541299) false = box11135_14_gram4_left := by decide +kernel

private def box11135_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_14_gram2_right 0 0 3 4 (67173165541299) true).map Grid.toRows)
private def box11135_14_gram4_right : Option (Grid 12) := box11135_14_gram4_rightRows.map Grid.ofRows
private theorem box11135_14_gram4_right_eq : splitChild? row11135Orientation.signs box11135_14_gram2_right 0 0 3 4 (67173165541299) true = box11135_14_gram4_right := by decide +kernel

private theorem box11135_14_gram5_run : box11135_14_gram4_left.bind (run row11135Orientation.signs 0 0x0) = box11135_14_gram4_left :=
  run_from_zero row11135Orientation.signs 0 box11135_14_gram4_left

private def box11135_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_14_gram4_left 0 0 3 6 (93764186138736) false).map Grid.toRows)
private def box11135_14_gram5_left : Option (Grid 12) := box11135_14_gram5_leftRows.map Grid.ofRows
private theorem box11135_14_gram5_left_eq : splitChild? row11135Orientation.signs box11135_14_gram4_left 0 0 3 6 (93764186138736) false = box11135_14_gram5_left := by decide +kernel

private def box11135_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_14_gram4_left 0 0 3 6 (93764186138736) true).map Grid.toRows)
private def box11135_14_gram5_right : Option (Grid 12) := box11135_14_gram5_rightRows.map Grid.ofRows
private theorem box11135_14_gram5_right_eq : splitChild? row11135Orientation.signs box11135_14_gram4_left 0 0 3 6 (93764186138736) true = box11135_14_gram5_right := by decide +kernel

private def box11135_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_14_gram5_left.bind (run row11135Orientation.signs 16 0x946393b8b9a7b376a964a6b3b6a3ba63b398b9a7b376a9649364a673ba63a643))).map Grid.toRows)
private def box11135_14_gram6_run0 : Option (Grid 12) := box11135_14_gram6_run0Rows.map Grid.ofRows
private theorem box11135_14_gram6_run0_eq : (box11135_14_gram5_left.bind (run row11135Orientation.signs 16 0x946393b8b9a7b376a964a6b3b6a3ba63b398b9a7b376a9649364a673ba63a643)) = box11135_14_gram6_run0 := by decide +kernel

private theorem box11135_14_gram6_run : box11135_14_gram5_left.bind (run row11135Orientation.signs 16 0x946393b8b9a7b376a964a6b3b6a3ba63b398b9a7b376a9649364a673ba63a643) = box11135_14_gram6_run0 :=
  box11135_14_gram6_run0_eq

def box11135_14_gram6 : Tree 12 := .close 16 0x946393b8b9a7b376a964a6b3b6a3ba63b398b9a7b376a9649364a673ba63a643
private theorem box11135_14_gram6_checked : box11135_14_gram6.checkToFrom row11135Orientation.signs (fun _ => false) box11135_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box11135_14_gram6_run (by decide +kernel)

private def box11135_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_14_gram5_right.bind (run row11135Orientation.signs 4 0xba63b3868763a643))).map Grid.toRows)
private def box11135_14_gram7_run0 : Option (Grid 12) := box11135_14_gram7_run0Rows.map Grid.ofRows
private theorem box11135_14_gram7_run0_eq : (box11135_14_gram5_right.bind (run row11135Orientation.signs 4 0xba63b3868763a643)) = box11135_14_gram7_run0 := by decide +kernel

private theorem box11135_14_gram7_run : box11135_14_gram5_right.bind (run row11135Orientation.signs 4 0xba63b3868763a643) = box11135_14_gram7_run0 :=
  box11135_14_gram7_run0_eq

private def box11135_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_14_gram7_run0 0 0 3 4 (47975763900004) false).map Grid.toRows)
private def box11135_14_gram7_left : Option (Grid 12) := box11135_14_gram7_leftRows.map Grid.ofRows
private theorem box11135_14_gram7_left_eq : splitChild? row11135Orientation.signs box11135_14_gram7_run0 0 0 3 4 (47975763900004) false = box11135_14_gram7_left := by decide +kernel

private def box11135_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_14_gram7_run0 0 0 3 4 (47975763900004) true).map Grid.toRows)
private def box11135_14_gram7_right : Option (Grid 12) := box11135_14_gram7_rightRows.map Grid.ofRows
private theorem box11135_14_gram7_right_eq : splitChild? row11135Orientation.signs box11135_14_gram7_run0 0 0 3 4 (47975763900004) true = box11135_14_gram7_right := by decide +kernel

private def box11135_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_14_gram7_left.bind (run row11135Orientation.signs 32 0x40b3b042403143bab398a3b7b3a6ba64b964a6b3b6a3b4a3ba63b463b063a643b243b398a3b7b9a7b6a7b4a7b3a6a964a6b3ba6374633240b398b9a774a6b3a6a9649364ba63a6434031))).map Grid.toRows)
private def box11135_14_gram8_run0 : Option (Grid 12) := box11135_14_gram8_run0Rows.map Grid.ofRows
private theorem box11135_14_gram8_run0_eq : (box11135_14_gram7_left.bind (run row11135Orientation.signs 32 0x40b3b042403143bab398a3b7b3a6ba64b964a6b3b6a3b4a3ba63b463b063a643b243b398a3b7b9a7b6a7b4a7b3a6a964a6b3ba6374633240b398b9a774a6b3a6a9649364ba63a6434031)) = box11135_14_gram8_run0 := by decide +kernel

private def box11135_14_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_14_gram8_run0.bind (run row11135Orientation.signs 5 0x40b3b042403143bab398))).map Grid.toRows)
private def box11135_14_gram8_run32 : Option (Grid 12) := box11135_14_gram8_run32Rows.map Grid.ofRows
private theorem box11135_14_gram8_run32_eq : (box11135_14_gram8_run0.bind (run row11135Orientation.signs 5 0x40b3b042403143bab398)) = box11135_14_gram8_run32 := by decide +kernel

private theorem box11135_14_gram8_run : box11135_14_gram7_left.bind (run row11135Orientation.signs 37 0x40b3b042403143bab398a3b7b3a6ba64b964a6b3b6a3b4a3ba63b463b063a643b243b398a3b7b9a7b6a7b4a7b3a6a964a6b3ba6374633240b398b9a774a6b3a6a9649364ba63a6434031) = box11135_14_gram8_run32 :=
  run_from_eq row11135Orientation.signs 32 5 0x40b3b042403143bab398a3b7b3a6ba64b964a6b3b6a3b4a3ba63b463b063a643b243b398a3b7b9a7b6a7b4a7b3a6a964a6b3ba6374633240b398b9a774a6b3a6a9649364ba63a6434031 box11135_14_gram8_run0_eq (box11135_14_gram8_run32_eq)

def box11135_14_gram8 : Tree 12 := .close 37 0x40b3b042403143bab398a3b7b3a6ba64b964a6b3b6a3b4a3ba63b463b063a643b243b398a3b7b9a7b6a7b4a7b3a6a964a6b3ba6374633240b398b9a774a6b3a6a9649364ba63a6434031
private theorem box11135_14_gram8_checked : box11135_14_gram8.checkToFrom row11135Orientation.signs (fun _ => false) box11135_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box11135_14_gram8_run (by decide +kernel)

private def box11135_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_14_gram7_right.bind (run row11135Orientation.signs 32 0xb2a5ba83a843a243a8b084b0ba908490b980b240b098a8b7a3b7b9a7a2b5ba64b4838043b342b04287908490b240b398b098b9a7b4a7ba64b483b0737063b04390438043b3428490a8409340b398b4a7936290626042743260323240849692647263426392433240a83086b9b9a7a964936432648463a643a0434031))).map Grid.toRows)
private def box11135_14_gram9_run0 : Option (Grid 12) := box11135_14_gram9_run0Rows.map Grid.ofRows
private theorem box11135_14_gram9_run0_eq : (box11135_14_gram7_right.bind (run row11135Orientation.signs 32 0xb2a5ba83a843a243a8b084b0ba908490b980b240b098a8b7a3b7b9a7a2b5ba64b4838043b342b04287908490b240b398b098b9a7b4a7ba64b483b0737063b04390438043b3428490a8409340b398b4a7936290626042743260323240849692647263426392433240a83086b9b9a7a964936432648463a643a0434031)) = box11135_14_gram9_run0 := by decide +kernel

private def box11135_14_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_14_gram9_run0.bind (run row11135Orientation.signs 30 0xb2a5ba83a843a243a8b084b0ba908490b980b240b098a8b7a3b7b9a7a2b5ba64b4838043b342b04287908490b240b398b098b9a7b4a7ba64b483b073))).map Grid.toRows)
private def box11135_14_gram9_run32 : Option (Grid 12) := box11135_14_gram9_run32Rows.map Grid.ofRows
private theorem box11135_14_gram9_run32_eq : (box11135_14_gram9_run0.bind (run row11135Orientation.signs 30 0xb2a5ba83a843a243a8b084b0ba908490b980b240b098a8b7a3b7b9a7a2b5ba64b4838043b342b04287908490b240b398b098b9a7b4a7ba64b483b073)) = box11135_14_gram9_run32 := by decide +kernel

private theorem box11135_14_gram9_run : box11135_14_gram7_right.bind (run row11135Orientation.signs 62 0xb2a5ba83a843a243a8b084b0ba908490b980b240b098a8b7a3b7b9a7a2b5ba64b4838043b342b04287908490b240b398b098b9a7b4a7ba64b483b0737063b04390438043b3428490a8409340b398b4a7936290626042743260323240849692647263426392433240a83086b9b9a7a964936432648463a643a0434031) = box11135_14_gram9_run32 :=
  run_from_eq row11135Orientation.signs 32 30 0xb2a5ba83a843a243a8b084b0ba908490b980b240b098a8b7a3b7b9a7a2b5ba64b4838043b342b04287908490b240b398b098b9a7b4a7ba64b483b0737063b04390438043b3428490a8409340b398b4a7936290626042743260323240849692647263426392433240a83086b9b9a7a964936432648463a643a0434031 box11135_14_gram9_run0_eq (box11135_14_gram9_run32_eq)

def box11135_14_gram9 : Tree 12 := .close 62 0xb2a5ba83a843a243a8b084b0ba908490b980b240b098a8b7a3b7b9a7a2b5ba64b4838043b342b04287908490b240b398b098b9a7b4a7ba64b483b0737063b04390438043b3428490a8409340b398b4a7936290626042743260323240849692647263426392433240a83086b9b9a7a964936432648463a643a0434031
private theorem box11135_14_gram9_checked : box11135_14_gram9.checkToFrom row11135Orientation.signs (fun _ => false) box11135_14_gram7_right = true :=
  Tree.checkToFrom_close_eq box11135_14_gram9_run (by decide +kernel)

def box11135_14_gram7 : Tree 12 := .split 4 0xba63b3868763a643 3 4 (47975763900004) box11135_14_gram8 box11135_14_gram9
private theorem box11135_14_gram7_checked : box11135_14_gram7.checkToFrom row11135Orientation.signs (fun _ => false) box11135_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box11135_14_gram7_run box11135_14_gram7_left_eq box11135_14_gram7_right_eq box11135_14_gram8_checked box11135_14_gram9_checked

def box11135_14_gram5 : Tree 12 := .split 0 0x0 3 6 (93764186138736) box11135_14_gram6 box11135_14_gram7
private theorem box11135_14_gram5_checked : box11135_14_gram5.checkToFrom row11135Orientation.signs (fun _ => false) box11135_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box11135_14_gram5_run box11135_14_gram5_left_eq box11135_14_gram5_right_eq box11135_14_gram6_checked box11135_14_gram7_checked

private def box11135_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_14_gram4_right.bind (run row11135Orientation.signs 8 0x92644263924332409364a263a6434031))).map Grid.toRows)
private def box11135_14_gram10_run0 : Option (Grid 12) := box11135_14_gram10_run0Rows.map Grid.ofRows
private theorem box11135_14_gram10_run0_eq : (box11135_14_gram4_right.bind (run row11135Orientation.signs 8 0x92644263924332409364a263a6434031)) = box11135_14_gram10_run0 := by decide +kernel

private theorem box11135_14_gram10_run : box11135_14_gram4_right.bind (run row11135Orientation.signs 8 0x92644263924332409364a263a6434031) = box11135_14_gram10_run0 :=
  box11135_14_gram10_run0_eq

private def box11135_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_14_gram10_run0 0 0 3 6 (93764186138736) false).map Grid.toRows)
private def box11135_14_gram10_left : Option (Grid 12) := box11135_14_gram10_leftRows.map Grid.ofRows
private theorem box11135_14_gram10_left_eq : splitChild? row11135Orientation.signs box11135_14_gram10_run0 0 0 3 6 (93764186138736) false = box11135_14_gram10_left := by decide +kernel

private def box11135_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_14_gram10_run0 0 0 3 6 (93764186138736) true).map Grid.toRows)
private def box11135_14_gram10_right : Option (Grid 12) := box11135_14_gram10_rightRows.map Grid.ofRows
private theorem box11135_14_gram10_right_eq : splitChild? row11135Orientation.signs box11135_14_gram10_run0 0 0 3 6 (93764186138736) true = box11135_14_gram10_right := by decide +kernel

private def box11135_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_14_gram10_left.bind (run row11135Orientation.signs 32 0x4231324042302130432032a993b8a3b7b9a7a2b5b265a964b2a3a673b3a2ba32a6326532324053b8b398a3b7b9a74296a2b5b265a964b2a3a67392639243b3a29362ba32a6326532324093b853b8b398a3b7b9a7b376a2b5b265a964ba63b2634263924393625362a632653293b853b8b398a3b7b9a7b6a7b376a2b5a964ba63b263924393625362a632324093b8b398b9a7b6a7a9649264ba63a26342639362a6323240b398b9a7b376a9649264ba63a26342639362a632))).map Grid.toRows)
private def box11135_14_gram11_run0 : Option (Grid 12) := box11135_14_gram11_run0Rows.map Grid.ofRows
private theorem box11135_14_gram11_run0_eq : (box11135_14_gram10_left.bind (run row11135Orientation.signs 32 0x4231324042302130432032a993b8a3b7b9a7a2b5b265a964b2a3a673b3a2ba32a6326532324053b8b398a3b7b9a74296a2b5b265a964b2a3a67392639243b3a29362ba32a6326532324093b853b8b398a3b7b9a7b376a2b5b265a964ba63b2634263924393625362a632653293b853b8b398a3b7b9a7b6a7b376a2b5a964ba63b263924393625362a632324093b8b398b9a7b6a7a9649264ba63a26342639362a6323240b398b9a7b376a9649264ba63a26342639362a632)) = box11135_14_gram11_run0 := by decide +kernel

private def box11135_14_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_14_gram11_run0.bind (run row11135Orientation.signs 32 0x4231324042302130432032a993b8a3b7b9a7a2b5b265a964b2a3a673b3a2ba32a6326532324053b8b398a3b7b9a74296a2b5b265a964b2a3a67392639243b3a29362ba32a6326532324093b853b8b398a3b7b9a7b376a2b5b265a964ba63b2634263924393625362a632653293b853b8b398a3b7b9a7b6a7))).map Grid.toRows)
private def box11135_14_gram11_run32 : Option (Grid 12) := box11135_14_gram11_run32Rows.map Grid.ofRows
private theorem box11135_14_gram11_run32_eq : (box11135_14_gram11_run0.bind (run row11135Orientation.signs 32 0x4231324042302130432032a993b8a3b7b9a7a2b5b265a964b2a3a673b3a2ba32a6326532324053b8b398a3b7b9a74296a2b5b265a964b2a3a67392639243b3a29362ba32a6326532324093b853b8b398a3b7b9a7b376a2b5b265a964ba63b2634263924393625362a632653293b853b8b398a3b7b9a7b6a7)) = box11135_14_gram11_run32 := by decide +kernel

private def box11135_14_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_14_gram11_run32.bind (run row11135Orientation.signs 28 0x4231324042302130432032a993b8a3b7b9a7a2b5b265a964b2a3a673b3a2ba32a6326532324053b8b398a3b7b9a74296a2b5b265a964b2a3))).map Grid.toRows)
private def box11135_14_gram11_run64 : Option (Grid 12) := box11135_14_gram11_run64Rows.map Grid.ofRows
private theorem box11135_14_gram11_run64_eq : (box11135_14_gram11_run32.bind (run row11135Orientation.signs 28 0x4231324042302130432032a993b8a3b7b9a7a2b5b265a964b2a3a673b3a2ba32a6326532324053b8b398a3b7b9a74296a2b5b265a964b2a3)) = box11135_14_gram11_run64 := by decide +kernel

private theorem box11135_14_gram11_run : box11135_14_gram10_left.bind (run row11135Orientation.signs 92 0x4231324042302130432032a993b8a3b7b9a7a2b5b265a964b2a3a673b3a2ba32a6326532324053b8b398a3b7b9a74296a2b5b265a964b2a3a67392639243b3a29362ba32a6326532324093b853b8b398a3b7b9a7b376a2b5b265a964ba63b2634263924393625362a632653293b853b8b398a3b7b9a7b6a7b376a2b5a964ba63b263924393625362a632324093b8b398b9a7b6a7a9649264ba63a26342639362a6323240b398b9a7b376a9649264ba63a26342639362a632) = box11135_14_gram11_run64 :=
  run_from_eq row11135Orientation.signs 32 60 0x4231324042302130432032a993b8a3b7b9a7a2b5b265a964b2a3a673b3a2ba32a6326532324053b8b398a3b7b9a74296a2b5b265a964b2a3a67392639243b3a29362ba32a6326532324093b853b8b398a3b7b9a7b376a2b5b265a964ba63b2634263924393625362a632653293b853b8b398a3b7b9a7b6a7b376a2b5a964ba63b263924393625362a632324093b8b398b9a7b6a7a9649264ba63a26342639362a6323240b398b9a7b376a9649264ba63a26342639362a632 box11135_14_gram11_run0_eq (run_from_eq row11135Orientation.signs 32 28 0x4231324042302130432032a993b8a3b7b9a7a2b5b265a964b2a3a673b3a2ba32a6326532324053b8b398a3b7b9a74296a2b5b265a964b2a3a67392639243b3a29362ba32a6326532324093b853b8b398a3b7b9a7b376a2b5b265a964ba63b2634263924393625362a632653293b853b8b398a3b7b9a7b6a7 box11135_14_gram11_run32_eq (box11135_14_gram11_run64_eq))

def box11135_14_gram11 : Tree 12 := .close 92 0x4231324042302130432032a993b8a3b7b9a7a2b5b265a964b2a3a673b3a2ba32a6326532324053b8b398a3b7b9a74296a2b5b265a964b2a3a67392639243b3a29362ba32a6326532324093b853b8b398a3b7b9a7b376a2b5b265a964ba63b2634263924393625362a632653293b853b8b398a3b7b9a7b6a7b376a2b5a964ba63b263924393625362a632324093b8b398b9a7b6a7a9649264ba63a26342639362a6323240b398b9a7b376a9649264ba63a26342639362a632
private theorem box11135_14_gram11_checked : box11135_14_gram11.checkToFrom row11135Orientation.signs (fun _ => false) box11135_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box11135_14_gram11_run (by decide +kernel)

private def box11135_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_14_gram10_right.bind (run row11135Orientation.signs 4 0x3120326421434362))).map Grid.toRows)
private def box11135_14_gram12_run0 : Option (Grid 12) := box11135_14_gram12_run0Rows.map Grid.ofRows
private theorem box11135_14_gram12_run0_eq : (box11135_14_gram10_right.bind (run row11135Orientation.signs 4 0x3120326421434362)) = box11135_14_gram12_run0 := by decide +kernel

private theorem box11135_14_gram12_run : box11135_14_gram10_right.bind (run row11135Orientation.signs 4 0x3120326421434362) = box11135_14_gram12_run0 :=
  box11135_14_gram12_run0_eq

def box11135_14_gram12 : Tree 12 := .close 4 0x3120326421434362
private theorem box11135_14_gram12_checked : box11135_14_gram12.checkToFrom row11135Orientation.signs (fun _ => false) box11135_14_gram10_right = true :=
  Tree.checkToFrom_close_eq box11135_14_gram12_run (by decide +kernel)

def box11135_14_gram10 : Tree 12 := .split 8 0x92644263924332409364a263a6434031 3 6 (93764186138736) box11135_14_gram11 box11135_14_gram12
private theorem box11135_14_gram10_checked : box11135_14_gram10.checkToFrom row11135Orientation.signs (fun _ => false) box11135_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box11135_14_gram10_run box11135_14_gram10_left_eq box11135_14_gram10_right_eq box11135_14_gram11_checked box11135_14_gram12_checked

def box11135_14_gram4 : Tree 12 := .split 0 0x0 3 4 (67173165541299) box11135_14_gram5 box11135_14_gram10
private theorem box11135_14_gram4_checked : box11135_14_gram4.checkToFrom row11135Orientation.signs (fun _ => false) box11135_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box11135_14_gram4_run box11135_14_gram4_left_eq box11135_14_gram4_right_eq box11135_14_gram5_checked box11135_14_gram10_checked

def box11135_14_gram2 : Tree 12 := .split 2 0x32102140 3 6 (73415297036049) box11135_14_gram3 box11135_14_gram4
private theorem box11135_14_gram2_checked : box11135_14_gram2.checkToFrom row11135Orientation.signs (fun _ => false) box11135_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box11135_14_gram2_run box11135_14_gram2_left_eq box11135_14_gram2_right_eq box11135_14_gram3_checked box11135_14_gram4_checked

private def box11135_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_14_gram1_right.bind (run row11135Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11135_14_gram13_run0 : Option (Grid 12) := box11135_14_gram13_run0Rows.map Grid.ofRows
private theorem box11135_14_gram13_run0_eq : (box11135_14_gram1_right.bind (run row11135Orientation.signs 1 0x3041)) = box11135_14_gram13_run0 := by decide +kernel

private theorem box11135_14_gram13_run : box11135_14_gram1_right.bind (run row11135Orientation.signs 1 0x3041) = box11135_14_gram13_run0 :=
  box11135_14_gram13_run0_eq

def box11135_14_gram13 : Tree 12 := .close 1 0x3041
private theorem box11135_14_gram13_checked : box11135_14_gram13.checkToFrom row11135Orientation.signs (fun _ => false) box11135_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box11135_14_gram13_run (by decide +kernel)

def box11135_14_gram1 : Tree 12 := .split 0 0x0 3 4 (105567968823889) box11135_14_gram2 box11135_14_gram13
theorem box11135_14_gram1_checked : box11135_14_gram1.checkToFrom row11135Orientation.signs (fun _ => false) box11135_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box11135_14_gram1_run box11135_14_gram1_left_eq box11135_14_gram1_right_eq box11135_14_gram2_checked box11135_14_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
