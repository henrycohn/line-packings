module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11135Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11135Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11135 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11135_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11135Pattern row11135Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box11135_13_start : Option (Grid 12) := box11135_13_startRows.map Grid.ofRows
private theorem box11135_13_start_eq : (some (angleStart row11135Pattern row11135Cuts (208590549928640, 208959985835573))) = box11135_13_start := by decide +kernel

private def box11135_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_13_start.bind (run row11135Orientation.signs 4 0x85b6b26565b2a042))).map Grid.toRows)
private def box11135_13_gram0_run0 : Option (Grid 12) := box11135_13_gram0_run0Rows.map Grid.ofRows
private theorem box11135_13_gram0_run0_eq : (box11135_13_start.bind (run row11135Orientation.signs 4 0x85b6b26565b2a042)) = box11135_13_gram0_run0 := by decide +kernel

private theorem box11135_13_gram0_run : box11135_13_start.bind (run row11135Orientation.signs 4 0x85b6b26565b2a042) = box11135_13_gram0_run0 :=
  box11135_13_gram0_run0_eq

private def box11135_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_13_gram0_run0 0 0 3 6 (114440235237648) false).map Grid.toRows)
private def box11135_13_gram0_left : Option (Grid 12) := box11135_13_gram0_leftRows.map Grid.ofRows
private theorem box11135_13_gram0_left_eq : splitChild? row11135Orientation.signs box11135_13_gram0_run0 0 0 3 6 (114440235237648) false = box11135_13_gram0_left := by decide +kernel

private def box11135_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_13_gram0_run0 0 0 3 6 (114440235237648) true).map Grid.toRows)
private def box11135_13_gram0_right : Option (Grid 12) := box11135_13_gram0_rightRows.map Grid.ofRows
private theorem box11135_13_gram0_right_eq : splitChild? row11135Orientation.signs box11135_13_gram0_run0 0 0 3 6 (114440235237648) true = box11135_13_gram0_right := by decide +kernel

private def box11135_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_13_gram0_left.bind (run row11135Orientation.signs 1 0xb376))).map Grid.toRows)
private def box11135_13_gram1_run0 : Option (Grid 12) := box11135_13_gram1_run0Rows.map Grid.ofRows
private theorem box11135_13_gram1_run0_eq : (box11135_13_gram0_left.bind (run row11135Orientation.signs 1 0xb376)) = box11135_13_gram1_run0 := by decide +kernel

private theorem box11135_13_gram1_run : box11135_13_gram0_left.bind (run row11135Orientation.signs 1 0xb376) = box11135_13_gram1_run0 :=
  box11135_13_gram1_run0_eq

private def box11135_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_13_gram1_run0 0 0 3 4 (105097415515507) false).map Grid.toRows)
private def box11135_13_gram1_left : Option (Grid 12) := box11135_13_gram1_leftRows.map Grid.ofRows
private theorem box11135_13_gram1_left_eq : splitChild? row11135Orientation.signs box11135_13_gram1_run0 0 0 3 4 (105097415515507) false = box11135_13_gram1_left := by decide +kernel

private def box11135_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_13_gram1_run0 0 0 3 4 (105097415515507) true).map Grid.toRows)
private def box11135_13_gram1_right : Option (Grid 12) := box11135_13_gram1_rightRows.map Grid.ofRows
private theorem box11135_13_gram1_right_eq : splitChild? row11135Orientation.signs box11135_13_gram1_run0 0 0 3 4 (105097415515507) true = box11135_13_gram1_right := by decide +kernel

private def box11135_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_13_gram1_left.bind (run row11135Orientation.signs 1 0x3210))).map Grid.toRows)
private def box11135_13_gram2_run0 : Option (Grid 12) := box11135_13_gram2_run0Rows.map Grid.ofRows
private theorem box11135_13_gram2_run0_eq : (box11135_13_gram1_left.bind (run row11135Orientation.signs 1 0x3210)) = box11135_13_gram2_run0 := by decide +kernel

private theorem box11135_13_gram2_run : box11135_13_gram1_left.bind (run row11135Orientation.signs 1 0x3210) = box11135_13_gram2_run0 :=
  box11135_13_gram2_run0_eq

private def box11135_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_13_gram2_run0 0 0 3 6 (73061998689858) false).map Grid.toRows)
private def box11135_13_gram2_left : Option (Grid 12) := box11135_13_gram2_leftRows.map Grid.ofRows
private theorem box11135_13_gram2_left_eq : splitChild? row11135Orientation.signs box11135_13_gram2_run0 0 0 3 6 (73061998689858) false = box11135_13_gram2_left := by decide +kernel

private def box11135_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_13_gram2_run0 0 0 3 6 (73061998689858) true).map Grid.toRows)
private def box11135_13_gram2_right : Option (Grid 12) := box11135_13_gram2_rightRows.map Grid.ofRows
private theorem box11135_13_gram2_right_eq : splitChild? row11135Orientation.signs box11135_13_gram2_run0 0 0 3 6 (73061998689858) true = box11135_13_gram2_right := by decide +kernel

private def box11135_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_13_gram2_left.bind (run row11135Orientation.signs 23 0x92639243324093b8b398b9a74396b37663949364ba63403193b8b398b9a74396ba6393b8b9a7b3769364a673ba63))).map Grid.toRows)
private def box11135_13_gram3_run0 : Option (Grid 12) := box11135_13_gram3_run0Rows.map Grid.ofRows
private theorem box11135_13_gram3_run0_eq : (box11135_13_gram2_left.bind (run row11135Orientation.signs 23 0x92639243324093b8b398b9a74396b37663949364ba63403193b8b398b9a74396ba6393b8b9a7b3769364a673ba63)) = box11135_13_gram3_run0 := by decide +kernel

private theorem box11135_13_gram3_run : box11135_13_gram2_left.bind (run row11135Orientation.signs 23 0x92639243324093b8b398b9a74396b37663949364ba63403193b8b398b9a74396ba6393b8b9a7b3769364a673ba63) = box11135_13_gram3_run0 :=
  box11135_13_gram3_run0_eq

def box11135_13_gram3 : Tree 12 := .close 23 0x92639243324093b8b398b9a74396b37663949364ba63403193b8b398b9a74396ba6393b8b9a7b3769364a673ba63
private theorem box11135_13_gram3_checked : box11135_13_gram3.checkToFrom row11135Orientation.signs (fun _ => false) box11135_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box11135_13_gram3_run (by decide +kernel)

private theorem box11135_13_gram4_run : box11135_13_gram2_right.bind (run row11135Orientation.signs 0 0x0) = box11135_13_gram2_right :=
  run_from_zero row11135Orientation.signs 0 box11135_13_gram2_right

private def box11135_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_13_gram2_right 0 0 3 4 (66389853808917) false).map Grid.toRows)
private def box11135_13_gram4_left : Option (Grid 12) := box11135_13_gram4_leftRows.map Grid.ofRows
private theorem box11135_13_gram4_left_eq : splitChild? row11135Orientation.signs box11135_13_gram2_right 0 0 3 4 (66389853808917) false = box11135_13_gram4_left := by decide +kernel

private def box11135_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_13_gram2_right 0 0 3 4 (66389853808917) true).map Grid.toRows)
private def box11135_13_gram4_right : Option (Grid 12) := box11135_13_gram4_rightRows.map Grid.ofRows
private theorem box11135_13_gram4_right_eq : splitChild? row11135Orientation.signs box11135_13_gram2_right 0 0 3 4 (66389853808917) true = box11135_13_gram4_right := by decide +kernel

private theorem box11135_13_gram5_run : box11135_13_gram4_left.bind (run row11135Orientation.signs 0 0x0) = box11135_13_gram4_left :=
  run_from_zero row11135Orientation.signs 0 box11135_13_gram4_left

private def box11135_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_13_gram4_left 0 0 3 6 (93751116963753) false).map Grid.toRows)
private def box11135_13_gram5_left : Option (Grid 12) := box11135_13_gram5_leftRows.map Grid.ofRows
private theorem box11135_13_gram5_left_eq : splitChild? row11135Orientation.signs box11135_13_gram4_left 0 0 3 6 (93751116963753) false = box11135_13_gram5_left := by decide +kernel

private def box11135_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_13_gram4_left 0 0 3 6 (93751116963753) true).map Grid.toRows)
private def box11135_13_gram5_right : Option (Grid 12) := box11135_13_gram5_rightRows.map Grid.ofRows
private theorem box11135_13_gram5_right_eq : splitChild? row11135Orientation.signs box11135_13_gram4_left 0 0 3 6 (93751116963753) true = box11135_13_gram5_right := by decide +kernel

private def box11135_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_13_gram5_left.bind (run row11135Orientation.signs 15 0xb3a7b376a364a6b3b6a3b673ba63b398b9a7b376a9649364a673ba63a643))).map Grid.toRows)
private def box11135_13_gram6_run0 : Option (Grid 12) := box11135_13_gram6_run0Rows.map Grid.ofRows
private theorem box11135_13_gram6_run0_eq : (box11135_13_gram5_left.bind (run row11135Orientation.signs 15 0xb3a7b376a364a6b3b6a3b673ba63b398b9a7b376a9649364a673ba63a643)) = box11135_13_gram6_run0 := by decide +kernel

private theorem box11135_13_gram6_run : box11135_13_gram5_left.bind (run row11135Orientation.signs 15 0xb3a7b376a364a6b3b6a3b673ba63b398b9a7b376a9649364a673ba63a643) = box11135_13_gram6_run0 :=
  box11135_13_gram6_run0_eq

def box11135_13_gram6 : Tree 12 := .close 15 0xb3a7b376a364a6b3b6a3b673ba63b398b9a7b376a9649364a673ba63a643
private theorem box11135_13_gram6_checked : box11135_13_gram6.checkToFrom row11135Orientation.signs (fun _ => false) box11135_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box11135_13_gram6_run (by decide +kernel)

private def box11135_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_13_gram5_right.bind (run row11135Orientation.signs 2 0xba63a643))).map Grid.toRows)
private def box11135_13_gram7_run0 : Option (Grid 12) := box11135_13_gram7_run0Rows.map Grid.ofRows
private theorem box11135_13_gram7_run0_eq : (box11135_13_gram5_right.bind (run row11135Orientation.signs 2 0xba63a643)) = box11135_13_gram7_run0 := by decide +kernel

private theorem box11135_13_gram7_run : box11135_13_gram5_right.bind (run row11135Orientation.signs 2 0xba63a643) = box11135_13_gram7_run0 :=
  box11135_13_gram7_run0_eq

private def box11135_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_13_gram7_run0 0 0 3 4 (47036072955622) false).map Grid.toRows)
private def box11135_13_gram7_left : Option (Grid 12) := box11135_13_gram7_leftRows.map Grid.ofRows
private theorem box11135_13_gram7_left_eq : splitChild? row11135Orientation.signs box11135_13_gram7_run0 0 0 3 4 (47036072955622) false = box11135_13_gram7_left := by decide +kernel

private def box11135_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_13_gram7_run0 0 0 3 4 (47036072955622) true).map Grid.toRows)
private def box11135_13_gram7_right : Option (Grid 12) := box11135_13_gram7_rightRows.map Grid.ofRows
private theorem box11135_13_gram7_right_eq : splitChild? row11135Orientation.signs box11135_13_gram7_run0 0 0 3 4 (47036072955622) true = box11135_13_gram7_right := by decide +kernel

private def box11135_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_13_gram7_left.bind (run row11135Orientation.signs 23 0xba64a6b3b6a3b4a3ba63b463a643b398a3b7b9a7b6a7b3a6a964a6b3b4a3ba63b398b9a7b3a6a9649364ba63a643))).map Grid.toRows)
private def box11135_13_gram8_run0 : Option (Grid 12) := box11135_13_gram8_run0Rows.map Grid.ofRows
private theorem box11135_13_gram8_run0_eq : (box11135_13_gram7_left.bind (run row11135Orientation.signs 23 0xba64a6b3b6a3b4a3ba63b463a643b398a3b7b9a7b6a7b3a6a964a6b3b4a3ba63b398b9a7b3a6a9649364ba63a643)) = box11135_13_gram8_run0 := by decide +kernel

private theorem box11135_13_gram8_run : box11135_13_gram7_left.bind (run row11135Orientation.signs 23 0xba64a6b3b6a3b4a3ba63b463a643b398a3b7b9a7b6a7b3a6a964a6b3b4a3ba63b398b9a7b3a6a9649364ba63a643) = box11135_13_gram8_run0 :=
  box11135_13_gram8_run0_eq

def box11135_13_gram8 : Tree 12 := .close 23 0xba64a6b3b6a3b4a3ba63b463a643b398a3b7b9a7b6a7b3a6a964a6b3b4a3ba63b398b9a7b3a6a9649364ba63a643
private theorem box11135_13_gram8_checked : box11135_13_gram8.checkToFrom row11135Orientation.signs (fun _ => false) box11135_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box11135_13_gram8_run (by decide +kernel)

private def box11135_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_13_gram7_right.bind (run row11135Orientation.signs 32 0x32a553b4b4a354a3a2435362b398a3b7ba64b483b34284909340b398b9a7b4a7b265ba6365b2906293426042743260323240b398b9a79264ba6354637263426392439043536290413240b398b9a7a964936453643264a6434031))).map Grid.toRows)
private def box11135_13_gram9_run0 : Option (Grid 12) := box11135_13_gram9_run0Rows.map Grid.ofRows
private theorem box11135_13_gram9_run0_eq : (box11135_13_gram7_right.bind (run row11135Orientation.signs 32 0x32a553b4b4a354a3a2435362b398a3b7ba64b483b34284909340b398b9a7b4a7b265ba6365b2906293426042743260323240b398b9a79264ba6354637263426392439043536290413240b398b9a7a964936453643264a6434031)) = box11135_13_gram9_run0 := by decide +kernel

private def box11135_13_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_13_gram9_run0.bind (run row11135Orientation.signs 13 0x32a553b4b4a354a3a2435362b398a3b7ba64b483b34284909340))).map Grid.toRows)
private def box11135_13_gram9_run32 : Option (Grid 12) := box11135_13_gram9_run32Rows.map Grid.ofRows
private theorem box11135_13_gram9_run32_eq : (box11135_13_gram9_run0.bind (run row11135Orientation.signs 13 0x32a553b4b4a354a3a2435362b398a3b7ba64b483b34284909340)) = box11135_13_gram9_run32 := by decide +kernel

private theorem box11135_13_gram9_run : box11135_13_gram7_right.bind (run row11135Orientation.signs 45 0x32a553b4b4a354a3a2435362b398a3b7ba64b483b34284909340b398b9a7b4a7b265ba6365b2906293426042743260323240b398b9a79264ba6354637263426392439043536290413240b398b9a7a964936453643264a6434031) = box11135_13_gram9_run32 :=
  run_from_eq row11135Orientation.signs 32 13 0x32a553b4b4a354a3a2435362b398a3b7ba64b483b34284909340b398b9a7b4a7b265ba6365b2906293426042743260323240b398b9a79264ba6354637263426392439043536290413240b398b9a7a964936453643264a6434031 box11135_13_gram9_run0_eq (box11135_13_gram9_run32_eq)

def box11135_13_gram9 : Tree 12 := .close 45 0x32a553b4b4a354a3a2435362b398a3b7ba64b483b34284909340b398b9a7b4a7b265ba6365b2906293426042743260323240b398b9a79264ba6354637263426392439043536290413240b398b9a7a964936453643264a6434031
private theorem box11135_13_gram9_checked : box11135_13_gram9.checkToFrom row11135Orientation.signs (fun _ => false) box11135_13_gram7_right = true :=
  Tree.checkToFrom_close_eq box11135_13_gram9_run (by decide +kernel)

def box11135_13_gram7 : Tree 12 := .split 2 0xba63a643 3 4 (47036072955622) box11135_13_gram8 box11135_13_gram9
private theorem box11135_13_gram7_checked : box11135_13_gram7.checkToFrom row11135Orientation.signs (fun _ => false) box11135_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box11135_13_gram7_run box11135_13_gram7_left_eq box11135_13_gram7_right_eq box11135_13_gram8_checked box11135_13_gram9_checked

def box11135_13_gram5 : Tree 12 := .split 0 0x0 3 6 (93751116963753) box11135_13_gram6 box11135_13_gram7
private theorem box11135_13_gram5_checked : box11135_13_gram5.checkToFrom row11135Orientation.signs (fun _ => false) box11135_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box11135_13_gram5_run box11135_13_gram5_left_eq box11135_13_gram5_right_eq box11135_13_gram6_checked box11135_13_gram7_checked

private def box11135_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_13_gram4_right.bind (run row11135Orientation.signs 7 0x92644263924332409364a6434031))).map Grid.toRows)
private def box11135_13_gram10_run0 : Option (Grid 12) := box11135_13_gram10_run0Rows.map Grid.ofRows
private theorem box11135_13_gram10_run0_eq : (box11135_13_gram4_right.bind (run row11135Orientation.signs 7 0x92644263924332409364a6434031)) = box11135_13_gram10_run0 := by decide +kernel

private theorem box11135_13_gram10_run : box11135_13_gram4_right.bind (run row11135Orientation.signs 7 0x92644263924332409364a6434031) = box11135_13_gram10_run0 :=
  box11135_13_gram10_run0_eq

private def box11135_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_13_gram10_run0 0 0 3 6 (93751116963753) false).map Grid.toRows)
private def box11135_13_gram10_left : Option (Grid 12) := box11135_13_gram10_leftRows.map Grid.ofRows
private theorem box11135_13_gram10_left_eq : splitChild? row11135Orientation.signs box11135_13_gram10_run0 0 0 3 6 (93751116963753) false = box11135_13_gram10_left := by decide +kernel

private def box11135_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_13_gram10_run0 0 0 3 6 (93751116963753) true).map Grid.toRows)
private def box11135_13_gram10_right : Option (Grid 12) := box11135_13_gram10_rightRows.map Grid.ofRows
private theorem box11135_13_gram10_right_eq : splitChild? row11135Orientation.signs box11135_13_gram10_run0 0 0 3 6 (93751116963753) true = box11135_13_gram10_right := by decide +kernel

private def box11135_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_13_gram10_left.bind (run row11135Orientation.signs 32 0x32a993b8a3b7b9a7a2b5b3a553b4a964b4a354a3b2a3a673b4a254a2b3a25362ba32a632653253b8b398a3b7b9a7a2b5b265a964b2a3b3a29362ba32a6326532b43253b8b398a3b7b4a7b376a2b5b265ba63b2639243936265323240743093b853b8b398b9a7b6a7a9649264ba634263746293625362a6323240b398b9a7b3769264ba63a263726342639362))).map Grid.toRows)
private def box11135_13_gram11_run0 : Option (Grid 12) := box11135_13_gram11_run0Rows.map Grid.ofRows
private theorem box11135_13_gram11_run0_eq : (box11135_13_gram10_left.bind (run row11135Orientation.signs 32 0x32a993b8a3b7b9a7a2b5b3a553b4a964b4a354a3b2a3a673b4a254a2b3a25362ba32a632653253b8b398a3b7b9a7a2b5b265a964b2a3b3a29362ba32a6326532b43253b8b398a3b7b4a7b376a2b5b265ba63b2639243936265323240743093b853b8b398b9a7b6a7a9649264ba634263746293625362a6323240b398b9a7b3769264ba63a263726342639362)) = box11135_13_gram11_run0 := by decide +kernel

private def box11135_13_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_13_gram11_run0.bind (run row11135Orientation.signs 32 0x32a993b8a3b7b9a7a2b5b3a553b4a964b4a354a3b2a3a673b4a254a2b3a25362ba32a632653253b8b398a3b7b9a7a2b5b265a964b2a3b3a29362ba32a6326532b43253b8b398a3b7b4a7b376))).map Grid.toRows)
private def box11135_13_gram11_run32 : Option (Grid 12) := box11135_13_gram11_run32Rows.map Grid.ofRows
private theorem box11135_13_gram11_run32_eq : (box11135_13_gram11_run0.bind (run row11135Orientation.signs 32 0x32a993b8a3b7b9a7a2b5b3a553b4a964b4a354a3b2a3a673b4a254a2b3a25362ba32a632653253b8b398a3b7b9a7a2b5b265a964b2a3b3a29362ba32a6326532b43253b8b398a3b7b4a7b376)) = box11135_13_gram11_run32 := by decide +kernel

private def box11135_13_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_13_gram11_run32.bind (run row11135Orientation.signs 6 0x32a993b8a3b7b9a7a2b5b3a5))).map Grid.toRows)
private def box11135_13_gram11_run64 : Option (Grid 12) := box11135_13_gram11_run64Rows.map Grid.ofRows
private theorem box11135_13_gram11_run64_eq : (box11135_13_gram11_run32.bind (run row11135Orientation.signs 6 0x32a993b8a3b7b9a7a2b5b3a5)) = box11135_13_gram11_run64 := by decide +kernel

private theorem box11135_13_gram11_run : box11135_13_gram10_left.bind (run row11135Orientation.signs 70 0x32a993b8a3b7b9a7a2b5b3a553b4a964b4a354a3b2a3a673b4a254a2b3a25362ba32a632653253b8b398a3b7b9a7a2b5b265a964b2a3b3a29362ba32a6326532b43253b8b398a3b7b4a7b376a2b5b265ba63b2639243936265323240743093b853b8b398b9a7b6a7a9649264ba634263746293625362a6323240b398b9a7b3769264ba63a263726342639362) = box11135_13_gram11_run64 :=
  run_from_eq row11135Orientation.signs 32 38 0x32a993b8a3b7b9a7a2b5b3a553b4a964b4a354a3b2a3a673b4a254a2b3a25362ba32a632653253b8b398a3b7b9a7a2b5b265a964b2a3b3a29362ba32a6326532b43253b8b398a3b7b4a7b376a2b5b265ba63b2639243936265323240743093b853b8b398b9a7b6a7a9649264ba634263746293625362a6323240b398b9a7b3769264ba63a263726342639362 box11135_13_gram11_run0_eq (run_from_eq row11135Orientation.signs 32 6 0x32a993b8a3b7b9a7a2b5b3a553b4a964b4a354a3b2a3a673b4a254a2b3a25362ba32a632653253b8b398a3b7b9a7a2b5b265a964b2a3b3a29362ba32a6326532b43253b8b398a3b7b4a7b376 box11135_13_gram11_run32_eq (box11135_13_gram11_run64_eq))

def box11135_13_gram11 : Tree 12 := .close 70 0x32a993b8a3b7b9a7a2b5b3a553b4a964b4a354a3b2a3a673b4a254a2b3a25362ba32a632653253b8b398a3b7b9a7a2b5b265a964b2a3b3a29362ba32a6326532b43253b8b398a3b7b4a7b376a2b5b265ba63b2639243936265323240743093b853b8b398b9a7b6a7a9649264ba634263746293625362a6323240b398b9a7b3769264ba63a263726342639362
private theorem box11135_13_gram11_checked : box11135_13_gram11.checkToFrom row11135Orientation.signs (fun _ => false) box11135_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box11135_13_gram11_run (by decide +kernel)

private def box11135_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_13_gram10_right.bind (run row11135Orientation.signs 4 0x3120326421434362))).map Grid.toRows)
private def box11135_13_gram12_run0 : Option (Grid 12) := box11135_13_gram12_run0Rows.map Grid.ofRows
private theorem box11135_13_gram12_run0_eq : (box11135_13_gram10_right.bind (run row11135Orientation.signs 4 0x3120326421434362)) = box11135_13_gram12_run0 := by decide +kernel

private theorem box11135_13_gram12_run : box11135_13_gram10_right.bind (run row11135Orientation.signs 4 0x3120326421434362) = box11135_13_gram12_run0 :=
  box11135_13_gram12_run0_eq

def box11135_13_gram12 : Tree 12 := .close 4 0x3120326421434362
private theorem box11135_13_gram12_checked : box11135_13_gram12.checkToFrom row11135Orientation.signs (fun _ => false) box11135_13_gram10_right = true :=
  Tree.checkToFrom_close_eq box11135_13_gram12_run (by decide +kernel)

def box11135_13_gram10 : Tree 12 := .split 7 0x92644263924332409364a6434031 3 6 (93751116963753) box11135_13_gram11 box11135_13_gram12
private theorem box11135_13_gram10_checked : box11135_13_gram10.checkToFrom row11135Orientation.signs (fun _ => false) box11135_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box11135_13_gram10_run box11135_13_gram10_left_eq box11135_13_gram10_right_eq box11135_13_gram11_checked box11135_13_gram12_checked

def box11135_13_gram4 : Tree 12 := .split 0 0x0 3 4 (66389853808917) box11135_13_gram5 box11135_13_gram10
private theorem box11135_13_gram4_checked : box11135_13_gram4.checkToFrom row11135Orientation.signs (fun _ => false) box11135_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box11135_13_gram4_run box11135_13_gram4_left_eq box11135_13_gram4_right_eq box11135_13_gram5_checked box11135_13_gram10_checked

def box11135_13_gram2 : Tree 12 := .split 1 0x3210 3 6 (73061998689858) box11135_13_gram3 box11135_13_gram4
private theorem box11135_13_gram2_checked : box11135_13_gram2.checkToFrom row11135Orientation.signs (fun _ => false) box11135_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box11135_13_gram2_run box11135_13_gram2_left_eq box11135_13_gram2_right_eq box11135_13_gram3_checked box11135_13_gram4_checked

private def box11135_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_13_gram1_right.bind (run row11135Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11135_13_gram13_run0 : Option (Grid 12) := box11135_13_gram13_run0Rows.map Grid.ofRows
private theorem box11135_13_gram13_run0_eq : (box11135_13_gram1_right.bind (run row11135Orientation.signs 1 0x3041)) = box11135_13_gram13_run0 := by decide +kernel

private theorem box11135_13_gram13_run : box11135_13_gram1_right.bind (run row11135Orientation.signs 1 0x3041) = box11135_13_gram13_run0 :=
  box11135_13_gram13_run0_eq

def box11135_13_gram13 : Tree 12 := .close 1 0x3041
private theorem box11135_13_gram13_checked : box11135_13_gram13.checkToFrom row11135Orientation.signs (fun _ => false) box11135_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box11135_13_gram13_run (by decide +kernel)

def box11135_13_gram1 : Tree 12 := .split 1 0xb376 3 4 (105097415515507) box11135_13_gram2 box11135_13_gram13
private theorem box11135_13_gram1_checked : box11135_13_gram1.checkToFrom row11135Orientation.signs (fun _ => false) box11135_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box11135_13_gram1_run box11135_13_gram1_left_eq box11135_13_gram1_right_eq box11135_13_gram2_checked box11135_13_gram13_checked

private def box11135_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_13_gram0_right.bind (run row11135Orientation.signs 5 0x8496b386536443618631))).map Grid.toRows)
private def box11135_13_gram14_run0 : Option (Grid 12) := box11135_13_gram14_run0Rows.map Grid.ofRows
private theorem box11135_13_gram14_run0_eq : (box11135_13_gram0_right.bind (run row11135Orientation.signs 5 0x8496b386536443618631)) = box11135_13_gram14_run0 := by decide +kernel

private theorem box11135_13_gram14_run : box11135_13_gram0_right.bind (run row11135Orientation.signs 5 0x8496b386536443618631) = box11135_13_gram14_run0 :=
  box11135_13_gram14_run0_eq

private def box11135_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_13_gram14_run0 0 0 3 4 (70470894838660) false).map Grid.toRows)
private def box11135_13_gram14_left : Option (Grid 12) := box11135_13_gram14_leftRows.map Grid.ofRows
private theorem box11135_13_gram14_left_eq : splitChild? row11135Orientation.signs box11135_13_gram14_run0 0 0 3 4 (70470894838660) false = box11135_13_gram14_left := by decide +kernel

private def box11135_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_13_gram14_run0 0 0 3 4 (70470894838660) true).map Grid.toRows)
private def box11135_13_gram14_right : Option (Grid 12) := box11135_13_gram14_rightRows.map Grid.ofRows
private theorem box11135_13_gram14_right_eq : splitChild? row11135Orientation.signs box11135_13_gram14_run0 0 0 3 4 (70470894838660) true = box11135_13_gram14_right := by decide +kernel

private def box11135_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_13_gram14_left.bind (run row11135Orientation.signs 7 0x2130321090837261213093643264))).map Grid.toRows)
private def box11135_13_gram15_run0 : Option (Grid 12) := box11135_13_gram15_run0Rows.map Grid.ofRows
private theorem box11135_13_gram15_run0_eq : (box11135_13_gram14_left.bind (run row11135Orientation.signs 7 0x2130321090837261213093643264)) = box11135_13_gram15_run0 := by decide +kernel

private theorem box11135_13_gram15_run : box11135_13_gram14_left.bind (run row11135Orientation.signs 7 0x2130321090837261213093643264) = box11135_13_gram15_run0 :=
  box11135_13_gram15_run0_eq

private def box11135_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_13_gram15_run0 0 0 3 6 (137918456617915) false).map Grid.toRows)
private def box11135_13_gram15_left : Option (Grid 12) := box11135_13_gram15_leftRows.map Grid.ofRows
private theorem box11135_13_gram15_left_eq : splitChild? row11135Orientation.signs box11135_13_gram15_run0 0 0 3 6 (137918456617915) false = box11135_13_gram15_left := by decide +kernel

private def box11135_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_13_gram15_run0 0 0 3 6 (137918456617915) true).map Grid.toRows)
private def box11135_13_gram15_right : Option (Grid 12) := box11135_13_gram15_rightRows.map Grid.ofRows
private theorem box11135_13_gram15_right_eq : splitChild? row11135Orientation.signs box11135_13_gram15_run0 0 0 3 6 (137918456617915) true = box11135_13_gram15_right := by decide +kernel

private def box11135_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_13_gram15_left.bind (run row11135Orientation.signs 3 0xb07370636031))).map Grid.toRows)
private def box11135_13_gram16_run0 : Option (Grid 12) := box11135_13_gram16_run0Rows.map Grid.ofRows
private theorem box11135_13_gram16_run0_eq : (box11135_13_gram15_left.bind (run row11135Orientation.signs 3 0xb07370636031)) = box11135_13_gram16_run0 := by decide +kernel

private theorem box11135_13_gram16_run : box11135_13_gram15_left.bind (run row11135Orientation.signs 3 0xb07370636031) = box11135_13_gram16_run0 :=
  box11135_13_gram16_run0_eq

private def box11135_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_13_gram16_run0 0 0 3 4 (49076593470494) false).map Grid.toRows)
private def box11135_13_gram16_left : Option (Grid 12) := box11135_13_gram16_leftRows.map Grid.ofRows
private theorem box11135_13_gram16_left_eq : splitChild? row11135Orientation.signs box11135_13_gram16_run0 0 0 3 4 (49076593470494) false = box11135_13_gram16_left := by decide +kernel

private def box11135_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_13_gram16_run0 0 0 3 4 (49076593470494) true).map Grid.toRows)
private def box11135_13_gram16_right : Option (Grid 12) := box11135_13_gram16_rightRows.map Grid.ofRows
private theorem box11135_13_gram16_right_eq : splitChild? row11135Orientation.signs box11135_13_gram16_run0 0 0 3 4 (49076593470494) true = box11135_13_gram16_right := by decide +kernel

private def box11135_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_13_gram16_left.bind (run row11135Orientation.signs 9 0x536274323210726392432130321021303264))).map Grid.toRows)
private def box11135_13_gram17_run0 : Option (Grid 12) := box11135_13_gram17_run0Rows.map Grid.ofRows
private theorem box11135_13_gram17_run0_eq : (box11135_13_gram16_left.bind (run row11135Orientation.signs 9 0x536274323210726392432130321021303264)) = box11135_13_gram17_run0 := by decide +kernel

private theorem box11135_13_gram17_run : box11135_13_gram16_left.bind (run row11135Orientation.signs 9 0x536274323210726392432130321021303264) = box11135_13_gram17_run0 :=
  box11135_13_gram17_run0_eq

private def box11135_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_13_gram17_run0 0 0 3 6 (126179345927781) false).map Grid.toRows)
private def box11135_13_gram17_left : Option (Grid 12) := box11135_13_gram17_leftRows.map Grid.ofRows
private theorem box11135_13_gram17_left_eq : splitChild? row11135Orientation.signs box11135_13_gram17_run0 0 0 3 6 (126179345927781) false = box11135_13_gram17_left := by decide +kernel

private def box11135_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_13_gram17_run0 0 0 3 6 (126179345927781) true).map Grid.toRows)
private def box11135_13_gram17_right : Option (Grid 12) := box11135_13_gram17_rightRows.map Grid.ofRows
private theorem box11135_13_gram17_right_eq : splitChild? row11135Orientation.signs box11135_13_gram17_run0 0 0 3 6 (126179345927781) true = box11135_13_gram17_right := by decide +kernel

private def box11135_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_13_gram17_left.bind (run row11135Orientation.signs 5 0x54b6b4a7ba637463a643))).map Grid.toRows)
private def box11135_13_gram18_run0 : Option (Grid 12) := box11135_13_gram18_run0Rows.map Grid.ofRows
private theorem box11135_13_gram18_run0_eq : (box11135_13_gram17_left.bind (run row11135Orientation.signs 5 0x54b6b4a7ba637463a643)) = box11135_13_gram18_run0 := by decide +kernel

private theorem box11135_13_gram18_run : box11135_13_gram17_left.bind (run row11135Orientation.signs 5 0x54b6b4a7ba637463a643) = box11135_13_gram18_run0 :=
  box11135_13_gram18_run0_eq

private def box11135_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_13_gram18_run0 0 0 3 4 (38379442786411) false).map Grid.toRows)
private def box11135_13_gram18_left : Option (Grid 12) := box11135_13_gram18_leftRows.map Grid.ofRows
private theorem box11135_13_gram18_left_eq : splitChild? row11135Orientation.signs box11135_13_gram18_run0 0 0 3 4 (38379442786411) false = box11135_13_gram18_left := by decide +kernel

private def box11135_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_13_gram18_run0 0 0 3 4 (38379442786411) true).map Grid.toRows)
private def box11135_13_gram18_right : Option (Grid 12) := box11135_13_gram18_rightRows.map Grid.ofRows
private theorem box11135_13_gram18_right_eq : splitChild? row11135Orientation.signs box11135_13_gram18_run0 0 0 3 4 (38379442786411) true = box11135_13_gram18_right := by decide +kernel

private def box11135_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_13_gram18_left.bind (run row11135Orientation.signs 32 0xb254b4a354a342a3b463b2435432532032a993b8b398a3b7a2b553b450b4ba64b964a964b364a6b3b463b063b643b2435042b698b398b9a7b4a7a9649764936454a3b483ba637463a64384314031))).map Grid.toRows)
private def box11135_13_gram19_run0 : Option (Grid 12) := box11135_13_gram19_run0Rows.map Grid.ofRows
private theorem box11135_13_gram19_run0_eq : (box11135_13_gram18_left.bind (run row11135Orientation.signs 32 0xb254b4a354a342a3b463b2435432532032a993b8b398a3b7a2b553b450b4ba64b964a964b364a6b3b463b063b643b2435042b698b398b9a7b4a7a9649764936454a3b483ba637463a64384314031)) = box11135_13_gram19_run0 := by decide +kernel

private def box11135_13_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_13_gram19_run0.bind (run row11135Orientation.signs 7 0xb254b4a354a342a3b463b2435432))).map Grid.toRows)
private def box11135_13_gram19_run32 : Option (Grid 12) := box11135_13_gram19_run32Rows.map Grid.ofRows
private theorem box11135_13_gram19_run32_eq : (box11135_13_gram19_run0.bind (run row11135Orientation.signs 7 0xb254b4a354a342a3b463b2435432)) = box11135_13_gram19_run32 := by decide +kernel

private theorem box11135_13_gram19_run : box11135_13_gram18_left.bind (run row11135Orientation.signs 39 0xb254b4a354a342a3b463b2435432532032a993b8b398a3b7a2b553b450b4ba64b964a964b364a6b3b463b063b643b2435042b698b398b9a7b4a7a9649764936454a3b483ba637463a64384314031) = box11135_13_gram19_run32 :=
  run_from_eq row11135Orientation.signs 32 7 0xb254b4a354a342a3b463b2435432532032a993b8b398a3b7a2b553b450b4ba64b964a964b364a6b3b463b063b643b2435042b698b398b9a7b4a7a9649764936454a3b483ba637463a64384314031 box11135_13_gram19_run0_eq (box11135_13_gram19_run32_eq)

def box11135_13_gram19 : Tree 12 := .close 39 0xb254b4a354a342a3b463b2435432532032a993b8b398a3b7a2b553b450b4ba64b964a964b364a6b3b463b063b643b2435042b698b398b9a7b4a7a9649764936454a3b483ba637463a64384314031
private theorem box11135_13_gram19_checked : box11135_13_gram19.checkToFrom row11135Orientation.signs (fun _ => false) box11135_13_gram18_left = true :=
  Tree.checkToFrom_close_eq box11135_13_gram19_run (by decide +kernel)

private def box11135_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_13_gram18_right.bind (run row11135Orientation.signs 25 0xb25454a3b493b983b27372635362b342934263426532324042304320b398b9a7b4a7a96497649364536432647463a6434031))).map Grid.toRows)
private def box11135_13_gram20_run0 : Option (Grid 12) := box11135_13_gram20_run0Rows.map Grid.ofRows
private theorem box11135_13_gram20_run0_eq : (box11135_13_gram18_right.bind (run row11135Orientation.signs 25 0xb25454a3b493b983b27372635362b342934263426532324042304320b398b9a7b4a7a96497649364536432647463a6434031)) = box11135_13_gram20_run0 := by decide +kernel

private theorem box11135_13_gram20_run : box11135_13_gram18_right.bind (run row11135Orientation.signs 25 0xb25454a3b493b983b27372635362b342934263426532324042304320b398b9a7b4a7a96497649364536432647463a6434031) = box11135_13_gram20_run0 :=
  box11135_13_gram20_run0_eq

def box11135_13_gram20 : Tree 12 := .close 25 0xb25454a3b493b983b27372635362b342934263426532324042304320b398b9a7b4a7a96497649364536432647463a6434031
private theorem box11135_13_gram20_checked : box11135_13_gram20.checkToFrom row11135Orientation.signs (fun _ => false) box11135_13_gram18_right = true :=
  Tree.checkToFrom_close_eq box11135_13_gram20_run (by decide +kernel)

def box11135_13_gram18 : Tree 12 := .split 5 0x54b6b4a7ba637463a643 3 4 (38379442786411) box11135_13_gram19 box11135_13_gram20
private theorem box11135_13_gram18_checked : box11135_13_gram18.checkToFrom row11135Orientation.signs (fun _ => false) box11135_13_gram17_left = true :=
  Tree.checkToFrom_split_eq box11135_13_gram18_run box11135_13_gram18_left_eq box11135_13_gram18_right_eq box11135_13_gram19_checked box11135_13_gram20_checked

private def box11135_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_13_gram17_right.bind (run row11135Orientation.signs 32 0xb498b6a78496b986b1868694ba649072b142b498b6a78496b9868694ba647263426370633210b498b9a7b6a7b4a78496b9868694ba647132603221303210b498b9a78496b9868694ba6421303210b498b9a7b4a78496b9868694ba83a843924321303210a8b784968694ba8372634263a84387308496869484968694ba6470636032b42121303210b4a784968694a864b483b183708374637421a8302130a0978496b386ba658694a96493645364326487638463546381637063a643906260326031))).map Grid.toRows)
private def box11135_13_gram21_run0 : Option (Grid 12) := box11135_13_gram21_run0Rows.map Grid.ofRows
private theorem box11135_13_gram21_run0_eq : (box11135_13_gram17_right.bind (run row11135Orientation.signs 32 0xb498b6a78496b986b1868694ba649072b142b498b6a78496b9868694ba647263426370633210b498b9a7b6a7b4a78496b9868694ba647132603221303210b498b9a78496b9868694ba6421303210b498b9a7b4a78496b9868694ba83a843924321303210a8b784968694ba8372634263a84387308496869484968694ba6470636032b42121303210b4a784968694a864b483b183708374637421a8302130a0978496b386ba658694a96493645364326487638463546381637063a643906260326031)) = box11135_13_gram21_run0 := by decide +kernel

private def box11135_13_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_13_gram21_run0.bind (run row11135Orientation.signs 32 0xb498b6a78496b986b1868694ba649072b142b498b6a78496b9868694ba647263426370633210b498b9a7b6a7b4a78496b9868694ba647132603221303210b498b9a78496b9868694ba6421303210b498b9a7b4a78496b9868694ba83a843924321303210a8b784968694ba8372634263a84387308496869484968694ba6470636032))).map Grid.toRows)
private def box11135_13_gram21_run32 : Option (Grid 12) := box11135_13_gram21_run32Rows.map Grid.ofRows
private theorem box11135_13_gram21_run32_eq : (box11135_13_gram21_run0.bind (run row11135Orientation.signs 32 0xb498b6a78496b986b1868694ba649072b142b498b6a78496b9868694ba647263426370633210b498b9a7b6a7b4a78496b9868694ba647132603221303210b498b9a78496b9868694ba6421303210b498b9a7b4a78496b9868694ba83a843924321303210a8b784968694ba8372634263a84387308496869484968694ba6470636032)) = box11135_13_gram21_run32 := by decide +kernel

private def box11135_13_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_13_gram21_run32.bind (run row11135Orientation.signs 32 0xb498b6a78496b986b1868694ba649072b142b498b6a78496b9868694ba647263426370633210b498b9a7b6a7b4a78496b9868694ba647132603221303210b498b9a7))).map Grid.toRows)
private def box11135_13_gram21_run64 : Option (Grid 12) := box11135_13_gram21_run64Rows.map Grid.ofRows
private theorem box11135_13_gram21_run64_eq : (box11135_13_gram21_run32.bind (run row11135Orientation.signs 32 0xb498b6a78496b986b1868694ba649072b142b498b6a78496b9868694ba647263426370633210b498b9a7b6a7b4a78496b9868694ba647132603221303210b498b9a7)) = box11135_13_gram21_run64 := by decide +kernel

private def box11135_13_gram21_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_13_gram21_run64.bind (run row11135Orientation.signs 1 0xb498))).map Grid.toRows)
private def box11135_13_gram21_run96 : Option (Grid 12) := box11135_13_gram21_run96Rows.map Grid.ofRows
private theorem box11135_13_gram21_run96_eq : (box11135_13_gram21_run64.bind (run row11135Orientation.signs 1 0xb498)) = box11135_13_gram21_run96 := by decide +kernel

private theorem box11135_13_gram21_run : box11135_13_gram17_right.bind (run row11135Orientation.signs 97 0xb498b6a78496b986b1868694ba649072b142b498b6a78496b9868694ba647263426370633210b498b9a7b6a7b4a78496b9868694ba647132603221303210b498b9a78496b9868694ba6421303210b498b9a7b4a78496b9868694ba83a843924321303210a8b784968694ba8372634263a84387308496869484968694ba6470636032b42121303210b4a784968694a864b483b183708374637421a8302130a0978496b386ba658694a96493645364326487638463546381637063a643906260326031) = box11135_13_gram21_run96 :=
  run_from_eq row11135Orientation.signs 32 65 0xb498b6a78496b986b1868694ba649072b142b498b6a78496b9868694ba647263426370633210b498b9a7b6a7b4a78496b9868694ba647132603221303210b498b9a78496b9868694ba6421303210b498b9a7b4a78496b9868694ba83a843924321303210a8b784968694ba8372634263a84387308496869484968694ba6470636032b42121303210b4a784968694a864b483b183708374637421a8302130a0978496b386ba658694a96493645364326487638463546381637063a643906260326031 box11135_13_gram21_run0_eq (run_from_eq row11135Orientation.signs 32 33 0xb498b6a78496b986b1868694ba649072b142b498b6a78496b9868694ba647263426370633210b498b9a7b6a7b4a78496b9868694ba647132603221303210b498b9a78496b9868694ba6421303210b498b9a7b4a78496b9868694ba83a843924321303210a8b784968694ba8372634263a84387308496869484968694ba6470636032 box11135_13_gram21_run32_eq (run_from_eq row11135Orientation.signs 32 1 0xb498b6a78496b986b1868694ba649072b142b498b6a78496b9868694ba647263426370633210b498b9a7b6a7b4a78496b9868694ba647132603221303210b498b9a7 box11135_13_gram21_run64_eq (box11135_13_gram21_run96_eq)))

private def box11135_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_13_gram21_run96 0 0 3 4 (38379442786411) false).map Grid.toRows)
private def box11135_13_gram21_left : Option (Grid 12) := box11135_13_gram21_leftRows.map Grid.ofRows
private theorem box11135_13_gram21_left_eq : splitChild? row11135Orientation.signs box11135_13_gram21_run96 0 0 3 4 (38379442786411) false = box11135_13_gram21_left := by decide +kernel

private def box11135_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_13_gram21_run96 0 0 3 4 (38379442786411) true).map Grid.toRows)
private def box11135_13_gram21_right : Option (Grid 12) := box11135_13_gram21_rightRows.map Grid.ofRows
private theorem box11135_13_gram21_right_eq : splitChild? row11135Orientation.signs box11135_13_gram21_run96 0 0 3 4 (38379442786411) true = box11135_13_gram21_right := by decide +kernel

private def box11135_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_13_gram21_left.bind (run row11135Orientation.signs 32 0xb25454a342a354b2b452a3425342b271b4212130321072a932a993b8b398b198b9a7b3a7a397a2b5a9649764b25454a3a673a6439243914374a2b152a34253425142b271ba21b421542193b8b198a1b7b9a751b6b186a2b5a9649764b354b25454a37263a64374a29162b152a3425342a14251427132b271ba216521b42121303210a1b7b6a7b4a751b6b186a2b5b26553b4869454a372634263a24374a25342b142a14251427132b271ba216521b42121303210b198a1b7b6a751b68496a2b5b265869454a37263a24391625342b142a14251427132b271ba21652121303210b198a1b7b6a751b68496a2b5b2658694ba6454a372634263a24365b29162b142a14251427132b271b421213053203210b198b6a78496a2b5b26550b48694ba6454a3726365b29162b1427132b271b421213053203210b198b098b6a78496b26550b486946194ba6454a37263914365b291629062b142b04271326032b27121305320b498b098b9a7b6a7b4a78496b986b186b26586946194ba64a964976493649264326474634263a6439143904365b2b0525042b2714031))).map Grid.toRows)
private def box11135_13_gram22_run0 : Option (Grid 12) := box11135_13_gram22_run0Rows.map Grid.ofRows
private theorem box11135_13_gram22_run0_eq : (box11135_13_gram21_left.bind (run row11135Orientation.signs 32 0xb25454a342a354b2b452a3425342b271b4212130321072a932a993b8b398b198b9a7b3a7a397a2b5a9649764b25454a3a673a6439243914374a2b152a34253425142b271ba21b421542193b8b198a1b7b9a751b6b186a2b5a9649764b354b25454a37263a64374a29162b152a3425342a14251427132b271ba216521b42121303210a1b7b6a7b4a751b6b186a2b5b26553b4869454a372634263a24374a25342b142a14251427132b271ba216521b42121303210b198a1b7b6a751b68496a2b5b265869454a37263a24391625342b142a14251427132b271ba21652121303210b198a1b7b6a751b68496a2b5b2658694ba6454a372634263a24365b29162b142a14251427132b271b421213053203210b198b6a78496a2b5b26550b48694ba6454a3726365b29162b1427132b271b421213053203210b198b098b6a78496b26550b486946194ba6454a37263914365b291629062b142b04271326032b27121305320b498b098b9a7b6a7b4a78496b986b186b26586946194ba64a964976493649264326474634263a6439143904365b2b0525042b2714031)) = box11135_13_gram22_run0 := by decide +kernel

private def box11135_13_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_13_gram22_run0.bind (run row11135Orientation.signs 32 0xb25454a342a354b2b452a3425342b271b4212130321072a932a993b8b398b198b9a7b3a7a397a2b5a9649764b25454a3a673a6439243914374a2b152a34253425142b271ba21b421542193b8b198a1b7b9a751b6b186a2b5a9649764b354b25454a37263a64374a29162b152a3425342a14251427132b271ba216521b42121303210a1b7b6a7b4a751b6b186a2b5b26553b4869454a372634263a24374a25342b142a14251427132b271ba216521b42121303210b198a1b7b6a751b68496a2b5b265869454a37263a24391625342b142a14251427132b271ba21652121303210b198a1b7b6a751b68496a2b5b2658694ba6454a372634263a24365b29162b142a14251427132b271b421213053203210b198b6a78496a2b5b26550b48694ba6454a3726365b29162b1427132b271b421213053203210b198b098b6a78496b26550b486946194ba6454a37263914365b291629062b142b042))).map Grid.toRows)
private def box11135_13_gram22_run32 : Option (Grid 12) := box11135_13_gram22_run32Rows.map Grid.ofRows
private theorem box11135_13_gram22_run32_eq : (box11135_13_gram22_run0.bind (run row11135Orientation.signs 32 0xb25454a342a354b2b452a3425342b271b4212130321072a932a993b8b398b198b9a7b3a7a397a2b5a9649764b25454a3a673a6439243914374a2b152a34253425142b271ba21b421542193b8b198a1b7b9a751b6b186a2b5a9649764b354b25454a37263a64374a29162b152a3425342a14251427132b271ba216521b42121303210a1b7b6a7b4a751b6b186a2b5b26553b4869454a372634263a24374a25342b142a14251427132b271ba216521b42121303210b198a1b7b6a751b68496a2b5b265869454a37263a24391625342b142a14251427132b271ba21652121303210b198a1b7b6a751b68496a2b5b2658694ba6454a372634263a24365b29162b142a14251427132b271b421213053203210b198b6a78496a2b5b26550b48694ba6454a3726365b29162b1427132b271b421213053203210b198b098b6a78496b26550b486946194ba6454a37263914365b291629062b142b042)) = box11135_13_gram22_run32 := by decide +kernel

private def box11135_13_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_13_gram22_run32.bind (run row11135Orientation.signs 32 0xb25454a342a354b2b452a3425342b271b4212130321072a932a993b8b398b198b9a7b3a7a397a2b5a9649764b25454a3a673a6439243914374a2b152a34253425142b271ba21b421542193b8b198a1b7b9a751b6b186a2b5a9649764b354b25454a37263a64374a29162b152a3425342a14251427132b271ba216521b42121303210a1b7b6a7b4a751b6b186a2b5b26553b4869454a372634263a24374a25342b142a14251427132b271ba216521b42121303210b198a1b7b6a751b68496a2b5b265869454a37263a24391625342b142a14251427132b271ba21652121303210b198a1b7b6a751b68496a2b5b2658694ba6454a372634263a24365b29162b142a14251427132b271b421213053203210b198b6a78496a2b5))).map Grid.toRows)
private def box11135_13_gram22_run64 : Option (Grid 12) := box11135_13_gram22_run64Rows.map Grid.ofRows
private theorem box11135_13_gram22_run64_eq : (box11135_13_gram22_run32.bind (run row11135Orientation.signs 32 0xb25454a342a354b2b452a3425342b271b4212130321072a932a993b8b398b198b9a7b3a7a397a2b5a9649764b25454a3a673a6439243914374a2b152a34253425142b271ba21b421542193b8b198a1b7b9a751b6b186a2b5a9649764b354b25454a37263a64374a29162b152a3425342a14251427132b271ba216521b42121303210a1b7b6a7b4a751b6b186a2b5b26553b4869454a372634263a24374a25342b142a14251427132b271ba216521b42121303210b198a1b7b6a751b68496a2b5b265869454a37263a24391625342b142a14251427132b271ba21652121303210b198a1b7b6a751b68496a2b5b2658694ba6454a372634263a24365b29162b142a14251427132b271b421213053203210b198b6a78496a2b5)) = box11135_13_gram22_run64 := by decide +kernel

private def box11135_13_gram22_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_13_gram22_run64.bind (run row11135Orientation.signs 32 0xb25454a342a354b2b452a3425342b271b4212130321072a932a993b8b398b198b9a7b3a7a397a2b5a9649764b25454a3a673a6439243914374a2b152a34253425142b271ba21b421542193b8b198a1b7b9a751b6b186a2b5a9649764b354b25454a37263a64374a29162b152a3425342a14251427132b271ba216521b42121303210a1b7b6a7b4a751b6b186a2b5b26553b4869454a372634263a24374a25342b142a14251427132b271ba216521b42121303210b198a1b7b6a751b68496a2b5b265869454a37263a24391625342b142a14251427132b271))).map Grid.toRows)
private def box11135_13_gram22_run96 : Option (Grid 12) := box11135_13_gram22_run96Rows.map Grid.ofRows
private theorem box11135_13_gram22_run96_eq : (box11135_13_gram22_run64.bind (run row11135Orientation.signs 32 0xb25454a342a354b2b452a3425342b271b4212130321072a932a993b8b398b198b9a7b3a7a397a2b5a9649764b25454a3a673a6439243914374a2b152a34253425142b271ba21b421542193b8b198a1b7b9a751b6b186a2b5a9649764b354b25454a37263a64374a29162b152a3425342a14251427132b271ba216521b42121303210a1b7b6a7b4a751b6b186a2b5b26553b4869454a372634263a24374a25342b142a14251427132b271ba216521b42121303210b198a1b7b6a751b68496a2b5b265869454a37263a24391625342b142a14251427132b271)) = box11135_13_gram22_run96 := by decide +kernel

private def box11135_13_gram22_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_13_gram22_run96.bind (run row11135Orientation.signs 32 0xb25454a342a354b2b452a3425342b271b4212130321072a932a993b8b398b198b9a7b3a7a397a2b5a9649764b25454a3a673a6439243914374a2b152a34253425142b271ba21b421542193b8b198a1b7b9a751b6b186a2b5a9649764b354b25454a37263a64374a29162b152a3425342a14251427132b271ba216521b42121303210a1b7b6a7b4a751b6b186a2b5b26553b4869454a37263))).map Grid.toRows)
private def box11135_13_gram22_run128 : Option (Grid 12) := box11135_13_gram22_run128Rows.map Grid.ofRows
private theorem box11135_13_gram22_run128_eq : (box11135_13_gram22_run96.bind (run row11135Orientation.signs 32 0xb25454a342a354b2b452a3425342b271b4212130321072a932a993b8b398b198b9a7b3a7a397a2b5a9649764b25454a3a673a6439243914374a2b152a34253425142b271ba21b421542193b8b198a1b7b9a751b6b186a2b5a9649764b354b25454a37263a64374a29162b152a3425342a14251427132b271ba216521b42121303210a1b7b6a7b4a751b6b186a2b5b26553b4869454a37263)) = box11135_13_gram22_run128 := by decide +kernel

private def box11135_13_gram22_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_13_gram22_run128.bind (run row11135Orientation.signs 32 0xb25454a342a354b2b452a3425342b271b4212130321072a932a993b8b398b198b9a7b3a7a397a2b5a9649764b25454a3a673a6439243914374a2b152a34253425142b271ba21b421542193b8b198a1b7b9a751b6b186a2b5))).map Grid.toRows)
private def box11135_13_gram22_run160 : Option (Grid 12) := box11135_13_gram22_run160Rows.map Grid.ofRows
private theorem box11135_13_gram22_run160_eq : (box11135_13_gram22_run128.bind (run row11135Orientation.signs 32 0xb25454a342a354b2b452a3425342b271b4212130321072a932a993b8b398b198b9a7b3a7a397a2b5a9649764b25454a3a673a6439243914374a2b152a34253425142b271ba21b421542193b8b198a1b7b9a751b6b186a2b5)) = box11135_13_gram22_run160 := by decide +kernel

private def box11135_13_gram22_run192Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_13_gram22_run160.bind (run row11135Orientation.signs 12 0xb25454a342a354b2b452a3425342b271b4212130321072a9))).map Grid.toRows)
private def box11135_13_gram22_run192 : Option (Grid 12) := box11135_13_gram22_run192Rows.map Grid.ofRows
private theorem box11135_13_gram22_run192_eq : (box11135_13_gram22_run160.bind (run row11135Orientation.signs 12 0xb25454a342a354b2b452a3425342b271b4212130321072a9)) = box11135_13_gram22_run192 := by decide +kernel

private theorem box11135_13_gram22_run : box11135_13_gram21_left.bind (run row11135Orientation.signs 204 0xb25454a342a354b2b452a3425342b271b4212130321072a932a993b8b398b198b9a7b3a7a397a2b5a9649764b25454a3a673a6439243914374a2b152a34253425142b271ba21b421542193b8b198a1b7b9a751b6b186a2b5a9649764b354b25454a37263a64374a29162b152a3425342a14251427132b271ba216521b42121303210a1b7b6a7b4a751b6b186a2b5b26553b4869454a372634263a24374a25342b142a14251427132b271ba216521b42121303210b198a1b7b6a751b68496a2b5b265869454a37263a24391625342b142a14251427132b271ba21652121303210b198a1b7b6a751b68496a2b5b2658694ba6454a372634263a24365b29162b142a14251427132b271b421213053203210b198b6a78496a2b5b26550b48694ba6454a3726365b29162b1427132b271b421213053203210b198b098b6a78496b26550b486946194ba6454a37263914365b291629062b142b04271326032b27121305320b498b098b9a7b6a7b4a78496b986b186b26586946194ba64a964976493649264326474634263a6439143904365b2b0525042b2714031) = box11135_13_gram22_run192 :=
  run_from_eq row11135Orientation.signs 32 172 0xb25454a342a354b2b452a3425342b271b4212130321072a932a993b8b398b198b9a7b3a7a397a2b5a9649764b25454a3a673a6439243914374a2b152a34253425142b271ba21b421542193b8b198a1b7b9a751b6b186a2b5a9649764b354b25454a37263a64374a29162b152a3425342a14251427132b271ba216521b42121303210a1b7b6a7b4a751b6b186a2b5b26553b4869454a372634263a24374a25342b142a14251427132b271ba216521b42121303210b198a1b7b6a751b68496a2b5b265869454a37263a24391625342b142a14251427132b271ba21652121303210b198a1b7b6a751b68496a2b5b2658694ba6454a372634263a24365b29162b142a14251427132b271b421213053203210b198b6a78496a2b5b26550b48694ba6454a3726365b29162b1427132b271b421213053203210b198b098b6a78496b26550b486946194ba6454a37263914365b291629062b142b04271326032b27121305320b498b098b9a7b6a7b4a78496b986b186b26586946194ba64a964976493649264326474634263a6439143904365b2b0525042b2714031 box11135_13_gram22_run0_eq (run_from_eq row11135Orientation.signs 32 140 0xb25454a342a354b2b452a3425342b271b4212130321072a932a993b8b398b198b9a7b3a7a397a2b5a9649764b25454a3a673a6439243914374a2b152a34253425142b271ba21b421542193b8b198a1b7b9a751b6b186a2b5a9649764b354b25454a37263a64374a29162b152a3425342a14251427132b271ba216521b42121303210a1b7b6a7b4a751b6b186a2b5b26553b4869454a372634263a24374a25342b142a14251427132b271ba216521b42121303210b198a1b7b6a751b68496a2b5b265869454a37263a24391625342b142a14251427132b271ba21652121303210b198a1b7b6a751b68496a2b5b2658694ba6454a372634263a24365b29162b142a14251427132b271b421213053203210b198b6a78496a2b5b26550b48694ba6454a3726365b29162b1427132b271b421213053203210b198b098b6a78496b26550b486946194ba6454a37263914365b291629062b142b042 box11135_13_gram22_run32_eq (run_from_eq row11135Orientation.signs 32 108 0xb25454a342a354b2b452a3425342b271b4212130321072a932a993b8b398b198b9a7b3a7a397a2b5a9649764b25454a3a673a6439243914374a2b152a34253425142b271ba21b421542193b8b198a1b7b9a751b6b186a2b5a9649764b354b25454a37263a64374a29162b152a3425342a14251427132b271ba216521b42121303210a1b7b6a7b4a751b6b186a2b5b26553b4869454a372634263a24374a25342b142a14251427132b271ba216521b42121303210b198a1b7b6a751b68496a2b5b265869454a37263a24391625342b142a14251427132b271ba21652121303210b198a1b7b6a751b68496a2b5b2658694ba6454a372634263a24365b29162b142a14251427132b271b421213053203210b198b6a78496a2b5 box11135_13_gram22_run64_eq (run_from_eq row11135Orientation.signs 32 76 0xb25454a342a354b2b452a3425342b271b4212130321072a932a993b8b398b198b9a7b3a7a397a2b5a9649764b25454a3a673a6439243914374a2b152a34253425142b271ba21b421542193b8b198a1b7b9a751b6b186a2b5a9649764b354b25454a37263a64374a29162b152a3425342a14251427132b271ba216521b42121303210a1b7b6a7b4a751b6b186a2b5b26553b4869454a372634263a24374a25342b142a14251427132b271ba216521b42121303210b198a1b7b6a751b68496a2b5b265869454a37263a24391625342b142a14251427132b271 box11135_13_gram22_run96_eq (run_from_eq row11135Orientation.signs 32 44 0xb25454a342a354b2b452a3425342b271b4212130321072a932a993b8b398b198b9a7b3a7a397a2b5a9649764b25454a3a673a6439243914374a2b152a34253425142b271ba21b421542193b8b198a1b7b9a751b6b186a2b5a9649764b354b25454a37263a64374a29162b152a3425342a14251427132b271ba216521b42121303210a1b7b6a7b4a751b6b186a2b5b26553b4869454a37263 box11135_13_gram22_run128_eq (run_from_eq row11135Orientation.signs 32 12 0xb25454a342a354b2b452a3425342b271b4212130321072a932a993b8b398b198b9a7b3a7a397a2b5a9649764b25454a3a673a6439243914374a2b152a34253425142b271ba21b421542193b8b198a1b7b9a751b6b186a2b5 box11135_13_gram22_run160_eq (box11135_13_gram22_run192_eq))))))

def box11135_13_gram22 : Tree 12 := .close 204 0xb25454a342a354b2b452a3425342b271b4212130321072a932a993b8b398b198b9a7b3a7a397a2b5a9649764b25454a3a673a6439243914374a2b152a34253425142b271ba21b421542193b8b198a1b7b9a751b6b186a2b5a9649764b354b25454a37263a64374a29162b152a3425342a14251427132b271ba216521b42121303210a1b7b6a7b4a751b6b186a2b5b26553b4869454a372634263a24374a25342b142a14251427132b271ba216521b42121303210b198a1b7b6a751b68496a2b5b265869454a37263a24391625342b142a14251427132b271ba21652121303210b198a1b7b6a751b68496a2b5b2658694ba6454a372634263a24365b29162b142a14251427132b271b421213053203210b198b6a78496a2b5b26550b48694ba6454a3726365b29162b1427132b271b421213053203210b198b098b6a78496b26550b486946194ba6454a37263914365b291629062b142b04271326032b27121305320b498b098b9a7b6a7b4a78496b986b186b26586946194ba64a964976493649264326474634263a6439143904365b2b0525042b2714031
private theorem box11135_13_gram22_checked : box11135_13_gram22.checkToFrom row11135Orientation.signs (fun _ => false) box11135_13_gram21_left = true :=
  Tree.checkToFrom_close_eq box11135_13_gram22_run (by decide +kernel)

private def box11135_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_13_gram21_right.bind (run row11135Orientation.signs 3 0x426343623241))).map Grid.toRows)
private def box11135_13_gram23_run0 : Option (Grid 12) := box11135_13_gram23_run0Rows.map Grid.ofRows
private theorem box11135_13_gram23_run0_eq : (box11135_13_gram21_right.bind (run row11135Orientation.signs 3 0x426343623241)) = box11135_13_gram23_run0 := by decide +kernel

private theorem box11135_13_gram23_run : box11135_13_gram21_right.bind (run row11135Orientation.signs 3 0x426343623241) = box11135_13_gram23_run0 :=
  box11135_13_gram23_run0_eq

def box11135_13_gram23 : Tree 12 := .close 3 0x426343623241
private theorem box11135_13_gram23_checked : box11135_13_gram23.checkToFrom row11135Orientation.signs (fun _ => false) box11135_13_gram21_right = true :=
  Tree.checkToFrom_close_eq box11135_13_gram23_run (by decide +kernel)

def box11135_13_gram21 : Tree 12 := .split 97 0xb498b6a78496b986b1868694ba649072b142b498b6a78496b9868694ba647263426370633210b498b9a7b6a7b4a78496b9868694ba647132603221303210b498b9a78496b9868694ba6421303210b498b9a7b4a78496b9868694ba83a843924321303210a8b784968694ba8372634263a84387308496869484968694ba6470636032b42121303210b4a784968694a864b483b183708374637421a8302130a0978496b386ba658694a96493645364326487638463546381637063a643906260326031 3 4 (38379442786411) box11135_13_gram22 box11135_13_gram23
private theorem box11135_13_gram21_checked : box11135_13_gram21.checkToFrom row11135Orientation.signs (fun _ => false) box11135_13_gram17_right = true :=
  Tree.checkToFrom_split_eq box11135_13_gram21_run box11135_13_gram21_left_eq box11135_13_gram21_right_eq box11135_13_gram22_checked box11135_13_gram23_checked

def box11135_13_gram17 : Tree 12 := .split 9 0x536274323210726392432130321021303264 3 6 (126179345927781) box11135_13_gram18 box11135_13_gram21
private theorem box11135_13_gram17_checked : box11135_13_gram17.checkToFrom row11135Orientation.signs (fun _ => false) box11135_13_gram16_left = true :=
  Tree.checkToFrom_split_eq box11135_13_gram17_run box11135_13_gram17_left_eq box11135_13_gram17_right_eq box11135_13_gram18_checked box11135_13_gram21_checked

private def box11135_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_13_gram16_right.bind (run row11135Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11135_13_gram24_run0 : Option (Grid 12) := box11135_13_gram24_run0Rows.map Grid.ofRows
private theorem box11135_13_gram24_run0_eq : (box11135_13_gram16_right.bind (run row11135Orientation.signs 3 0x432032644031)) = box11135_13_gram24_run0 := by decide +kernel

private theorem box11135_13_gram24_run : box11135_13_gram16_right.bind (run row11135Orientation.signs 3 0x432032644031) = box11135_13_gram24_run0 :=
  box11135_13_gram24_run0_eq

def box11135_13_gram24 : Tree 12 := .close 3 0x432032644031
private theorem box11135_13_gram24_checked : box11135_13_gram24.checkToFrom row11135Orientation.signs (fun _ => false) box11135_13_gram16_right = true :=
  Tree.checkToFrom_close_eq box11135_13_gram24_run (by decide +kernel)

def box11135_13_gram16 : Tree 12 := .split 3 0xb07370636031 3 4 (49076593470494) box11135_13_gram17 box11135_13_gram24
private theorem box11135_13_gram16_checked : box11135_13_gram16.checkToFrom row11135Orientation.signs (fun _ => false) box11135_13_gram15_left = true :=
  Tree.checkToFrom_split_eq box11135_13_gram16_run box11135_13_gram16_left_eq box11135_13_gram16_right_eq box11135_13_gram17_checked box11135_13_gram24_checked

private def box11135_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_13_gram15_right.bind (run row11135Orientation.signs 32 0xb1a2ba82ba52a142b2717261a241824121303210a1b7b186a2b5869461949184ba64a86432644362916271326132b2618231b42121303210b4988496b986b4864286b186869461949184326472639162a841924182414321213032108496869463943264b183846391638163a643))).map Grid.toRows)
private def box11135_13_gram25_run0 : Option (Grid 12) := box11135_13_gram25_run0Rows.map Grid.ofRows
private theorem box11135_13_gram25_run0_eq : (box11135_13_gram15_right.bind (run row11135Orientation.signs 32 0xb1a2ba82ba52a142b2717261a241824121303210a1b7b186a2b5869461949184ba64a86432644362916271326132b2618231b42121303210b4988496b986b4864286b186869461949184326472639162a841924182414321213032108496869463943264b183846391638163a643)) = box11135_13_gram25_run0 := by decide +kernel

private def box11135_13_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_13_gram25_run0.bind (run row11135Orientation.signs 23 0xb1a2ba82ba52a142b2717261a241824121303210a1b7b186a2b5869461949184ba64a86432644362916271326132))).map Grid.toRows)
private def box11135_13_gram25_run32 : Option (Grid 12) := box11135_13_gram25_run32Rows.map Grid.ofRows
private theorem box11135_13_gram25_run32_eq : (box11135_13_gram25_run0.bind (run row11135Orientation.signs 23 0xb1a2ba82ba52a142b2717261a241824121303210a1b7b186a2b5869461949184ba64a86432644362916271326132)) = box11135_13_gram25_run32 := by decide +kernel

private theorem box11135_13_gram25_run : box11135_13_gram15_right.bind (run row11135Orientation.signs 55 0xb1a2ba82ba52a142b2717261a241824121303210a1b7b186a2b5869461949184ba64a86432644362916271326132b2618231b42121303210b4988496b986b4864286b186869461949184326472639162a841924182414321213032108496869463943264b183846391638163a643) = box11135_13_gram25_run32 :=
  run_from_eq row11135Orientation.signs 32 23 0xb1a2ba82ba52a142b2717261a241824121303210a1b7b186a2b5869461949184ba64a86432644362916271326132b2618231b42121303210b4988496b986b4864286b186869461949184326472639162a841924182414321213032108496869463943264b183846391638163a643 box11135_13_gram25_run0_eq (box11135_13_gram25_run32_eq)

def box11135_13_gram25 : Tree 12 := .close 55 0xb1a2ba82ba52a142b2717261a241824121303210a1b7b186a2b5869461949184ba64a86432644362916271326132b2618231b42121303210b4988496b986b4864286b186869461949184326472639162a841924182414321213032108496869463943264b183846391638163a643
private theorem box11135_13_gram25_checked : box11135_13_gram25.checkToFrom row11135Orientation.signs (fun _ => false) box11135_13_gram15_right = true :=
  Tree.checkToFrom_close_eq box11135_13_gram25_run (by decide +kernel)

def box11135_13_gram15 : Tree 12 := .split 7 0x2130321090837261213093643264 3 6 (137918456617915) box11135_13_gram16 box11135_13_gram25
private theorem box11135_13_gram15_checked : box11135_13_gram15.checkToFrom row11135Orientation.signs (fun _ => false) box11135_13_gram14_left = true :=
  Tree.checkToFrom_split_eq box11135_13_gram15_run box11135_13_gram15_left_eq box11135_13_gram15_right_eq box11135_13_gram16_checked box11135_13_gram25_checked

private def box11135_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_13_gram14_right.bind (run row11135Orientation.signs 2 0x31203264))).map Grid.toRows)
private def box11135_13_gram26_run0 : Option (Grid 12) := box11135_13_gram26_run0Rows.map Grid.ofRows
private theorem box11135_13_gram26_run0_eq : (box11135_13_gram14_right.bind (run row11135Orientation.signs 2 0x31203264)) = box11135_13_gram26_run0 := by decide +kernel

private theorem box11135_13_gram26_run : box11135_13_gram14_right.bind (run row11135Orientation.signs 2 0x31203264) = box11135_13_gram26_run0 :=
  box11135_13_gram26_run0_eq

def box11135_13_gram26 : Tree 12 := .close 2 0x31203264
private theorem box11135_13_gram26_checked : box11135_13_gram26.checkToFrom row11135Orientation.signs (fun _ => false) box11135_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box11135_13_gram26_run (by decide +kernel)

def box11135_13_gram14 : Tree 12 := .split 5 0x8496b386536443618631 3 4 (70470894838660) box11135_13_gram15 box11135_13_gram26
private theorem box11135_13_gram14_checked : box11135_13_gram14.checkToFrom row11135Orientation.signs (fun _ => false) box11135_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box11135_13_gram14_run box11135_13_gram14_left_eq box11135_13_gram14_right_eq box11135_13_gram15_checked box11135_13_gram26_checked

def box11135_13_gram0 : Tree 12 := .split 4 0x85b6b26565b2a042 3 6 (114440235237648) box11135_13_gram1 box11135_13_gram14
private theorem box11135_13_gram0_checked : box11135_13_gram0.checkToFrom row11135Orientation.signs (fun _ => false) box11135_13_start = true :=
  Tree.checkToFrom_split_eq box11135_13_gram0_run box11135_13_gram0_left_eq box11135_13_gram0_right_eq box11135_13_gram1_checked box11135_13_gram14_checked

def box11135_13 : CoherenceTree 12 := .box box11135_13_gram0

theorem box11135_13_checked : box11135_13.withAngles row11135Pattern row11135Orientation.signs row11135Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11135Pattern) (s := row11135Orientation.signs) (cuts := row11135Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box11135_13_gram0)
    box11135_13_start_eq box11135_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
