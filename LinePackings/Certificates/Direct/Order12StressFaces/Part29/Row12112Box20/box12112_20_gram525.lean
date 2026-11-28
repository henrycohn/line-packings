module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.Bounds

/-! # Gram checks for row 12112 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_20_gram525_run : box12112_20_gram524_left.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram524_left :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram524_left

private def box12112_20_gram525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram524_left 0 0 3 6 (41347146304805) false).map Grid.toRows)
private def box12112_20_gram525_left : Option (Grid 12) := box12112_20_gram525_leftRows.map Grid.ofRows
private theorem box12112_20_gram525_left_eq : splitChild? row12112Orientation.signs box12112_20_gram524_left 0 0 3 6 (41347146304805) false = box12112_20_gram525_left := by decide +kernel

private def box12112_20_gram525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram524_left 0 0 3 6 (41347146304805) true).map Grid.toRows)
private def box12112_20_gram525_right : Option (Grid 12) := box12112_20_gram525_rightRows.map Grid.ofRows
private theorem box12112_20_gram525_right_eq : splitChild? row12112Orientation.signs box12112_20_gram524_left 0 0 3 6 (41347146304805) true = box12112_20_gram525_right := by decide +kernel

private theorem box12112_20_gram526_run : box12112_20_gram525_left.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram525_left :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram525_left

private def box12112_20_gram526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram525_left 0 0 2 3 (47574847511677) false).map Grid.toRows)
private def box12112_20_gram526_left : Option (Grid 12) := box12112_20_gram526_leftRows.map Grid.ofRows
private theorem box12112_20_gram526_left_eq : splitChild? row12112Orientation.signs box12112_20_gram525_left 0 0 2 3 (47574847511677) false = box12112_20_gram526_left := by decide +kernel

private def box12112_20_gram526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram525_left 0 0 2 3 (47574847511677) true).map Grid.toRows)
private def box12112_20_gram526_right : Option (Grid 12) := box12112_20_gram526_rightRows.map Grid.ofRows
private theorem box12112_20_gram526_right_eq : splitChild? row12112Orientation.signs box12112_20_gram525_left 0 0 2 3 (47574847511677) true = box12112_20_gram526_right := by decide +kernel

private def box12112_20_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram526_left.bind (run row12112Orientation.signs 4 0x5162653261322130))).map Grid.toRows)
private def box12112_20_gram527_run0 : Option (Grid 12) := box12112_20_gram527_run0Rows.map Grid.ofRows
private theorem box12112_20_gram527_run0_eq : (box12112_20_gram526_left.bind (run row12112Orientation.signs 4 0x5162653261322130)) = box12112_20_gram527_run0 := by decide +kernel

private theorem box12112_20_gram527_run : box12112_20_gram526_left.bind (run row12112Orientation.signs 4 0x5162653261322130) = box12112_20_gram527_run0 :=
  box12112_20_gram527_run0_eq

private def box12112_20_gram527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram527_run0 0 0 2 8 (-184759304999175) false).map Grid.toRows)
private def box12112_20_gram527_left : Option (Grid 12) := box12112_20_gram527_leftRows.map Grid.ofRows
private theorem box12112_20_gram527_left_eq : splitChild? row12112Orientation.signs box12112_20_gram527_run0 0 0 2 8 (-184759304999175) false = box12112_20_gram527_left := by decide +kernel

private def box12112_20_gram527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram527_run0 0 0 2 8 (-184759304999175) true).map Grid.toRows)
private def box12112_20_gram527_right : Option (Grid 12) := box12112_20_gram527_rightRows.map Grid.ofRows
private theorem box12112_20_gram527_right_eq : splitChild? row12112Orientation.signs box12112_20_gram527_run0 0 0 2 8 (-184759304999175) true = box12112_20_gram527_right := by decide +kernel

private def box12112_20_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram527_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_20_gram528_run0 : Option (Grid 12) := box12112_20_gram528_run0Rows.map Grid.ofRows
private theorem box12112_20_gram528_run0_eq : (box12112_20_gram527_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_20_gram528_run0 := by decide +kernel

private theorem box12112_20_gram528_run : box12112_20_gram527_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_20_gram528_run0 :=
  box12112_20_gram528_run0_eq

def box12112_20_gram528 : Tree 12 := .close 1 0x8120
private theorem box12112_20_gram528_checked : box12112_20_gram528.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram527_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram528_run (by decide +kernel)

private def box12112_20_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram527_right.bind (run row12112Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12112_20_gram529_run0 : Option (Grid 12) := box12112_20_gram529_run0Rows.map Grid.ofRows
private theorem box12112_20_gram529_run0_eq : (box12112_20_gram527_right.bind (run row12112Orientation.signs 1 0x8632)) = box12112_20_gram529_run0 := by decide +kernel

private theorem box12112_20_gram529_run : box12112_20_gram527_right.bind (run row12112Orientation.signs 1 0x8632) = box12112_20_gram529_run0 :=
  box12112_20_gram529_run0_eq

private def box12112_20_gram529_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram529_run0 0 0 3 6 (29467159600769) false).map Grid.toRows)
private def box12112_20_gram529_left : Option (Grid 12) := box12112_20_gram529_leftRows.map Grid.ofRows
private theorem box12112_20_gram529_left_eq : splitChild? row12112Orientation.signs box12112_20_gram529_run0 0 0 3 6 (29467159600769) false = box12112_20_gram529_left := by decide +kernel

private def box12112_20_gram529_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram529_run0 0 0 3 6 (29467159600769) true).map Grid.toRows)
private def box12112_20_gram529_right : Option (Grid 12) := box12112_20_gram529_rightRows.map Grid.ofRows
private theorem box12112_20_gram529_right_eq : splitChild? row12112Orientation.signs box12112_20_gram529_run0 0 0 3 6 (29467159600769) true = box12112_20_gram529_right := by decide +kernel

private def box12112_20_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram529_left.bind (run row12112Orientation.signs 5 0x7285b165756376835163))).map Grid.toRows)
private def box12112_20_gram530_run0 : Option (Grid 12) := box12112_20_gram530_run0Rows.map Grid.ofRows
private theorem box12112_20_gram530_run0_eq : (box12112_20_gram529_left.bind (run row12112Orientation.signs 5 0x7285b165756376835163)) = box12112_20_gram530_run0 := by decide +kernel

private theorem box12112_20_gram530_run : box12112_20_gram529_left.bind (run row12112Orientation.signs 5 0x7285b165756376835163) = box12112_20_gram530_run0 :=
  box12112_20_gram530_run0_eq

private def box12112_20_gram530_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram530_run0 0 0 2 3 (35990283187963) false).map Grid.toRows)
private def box12112_20_gram530_left : Option (Grid 12) := box12112_20_gram530_leftRows.map Grid.ofRows
private theorem box12112_20_gram530_left_eq : splitChild? row12112Orientation.signs box12112_20_gram530_run0 0 0 2 3 (35990283187963) false = box12112_20_gram530_left := by decide +kernel

private def box12112_20_gram530_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram530_run0 0 0 2 3 (35990283187963) true).map Grid.toRows)
private def box12112_20_gram530_right : Option (Grid 12) := box12112_20_gram530_rightRows.map Grid.ofRows
private theorem box12112_20_gram530_right_eq : splitChild? row12112Orientation.signs box12112_20_gram530_run0 0 0 2 3 (35990283187963) true = box12112_20_gram530_right := by decide +kernel

private def box12112_20_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram530_left.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b37272857563b2634210768372835062863265326132513260322130))).map Grid.toRows)
private def box12112_20_gram531_run0 : Option (Grid 12) := box12112_20_gram531_run0Rows.map Grid.ofRows
private theorem box12112_20_gram531_run0_eq : (box12112_20_gram530_left.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b37272857563b2634210768372835062863265326132513260322130)) = box12112_20_gram531_run0 := by decide +kernel

private theorem box12112_20_gram531_run : box12112_20_gram530_left.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b37272857563b2634210768372835062863265326132513260322130) = box12112_20_gram531_run0 :=
  box12112_20_gram531_run0_eq

private def box12112_20_gram531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram531_run0 0 0 2 8 (-173305477418109) false).map Grid.toRows)
private def box12112_20_gram531_left : Option (Grid 12) := box12112_20_gram531_leftRows.map Grid.ofRows
private theorem box12112_20_gram531_left_eq : splitChild? row12112Orientation.signs box12112_20_gram531_run0 0 0 2 8 (-173305477418109) false = box12112_20_gram531_left := by decide +kernel

private def box12112_20_gram531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram531_run0 0 0 2 8 (-173305477418109) true).map Grid.toRows)
private def box12112_20_gram531_right : Option (Grid 12) := box12112_20_gram531_rightRows.map Grid.ofRows
private theorem box12112_20_gram531_right_eq : splitChild? row12112Orientation.signs box12112_20_gram531_run0 0 0 2 8 (-173305477418109) true = box12112_20_gram531_right := by decide +kernel

private def box12112_20_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram531_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_20_gram532_run0 : Option (Grid 12) := box12112_20_gram532_run0Rows.map Grid.ofRows
private theorem box12112_20_gram532_run0_eq : (box12112_20_gram531_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_20_gram532_run0 := by decide +kernel

private theorem box12112_20_gram532_run : box12112_20_gram531_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_20_gram532_run0 :=
  box12112_20_gram532_run0_eq

def box12112_20_gram532 : Tree 12 := .close 1 0x8120
private theorem box12112_20_gram532_checked : box12112_20_gram532.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram531_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram532_run (by decide +kernel)

private def box12112_20_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram531_right.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1324231431054ba429643b2b4326431423140316450431054ba43b2b372b43242514051431054ba72859265b563b263b3727532b43242514051431054ba95868673b563b263b372405154ba7285b563b263b372763275327285b263516353825082b372))).map Grid.toRows)
private def box12112_20_gram533_run0 : Option (Grid 12) := box12112_20_gram533_run0Rows.map Grid.ofRows
private theorem box12112_20_gram533_run0_eq : (box12112_20_gram531_right.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1324231431054ba429643b2b4326431423140316450431054ba43b2b372b43242514051431054ba72859265b563b263b3727532b43242514051431054ba95868673b563b263b372405154ba7285b563b263b372763275327285b263516353825082b372)) = box12112_20_gram533_run0 := by decide +kernel

private def box12112_20_gram533_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram533_run0.bind (run row12112Orientation.signs 21 0xb1a4a154b432b1324231431054ba429643b2b4326431423140316450431054ba43b2b372b43242514051))).map Grid.toRows)
private def box12112_20_gram533_run32 : Option (Grid 12) := box12112_20_gram533_run32Rows.map Grid.ofRows
private theorem box12112_20_gram533_run32_eq : (box12112_20_gram533_run0.bind (run row12112Orientation.signs 21 0xb1a4a154b432b1324231431054ba429643b2b4326431423140316450431054ba43b2b372b43242514051)) = box12112_20_gram533_run32 := by decide +kernel

private theorem box12112_20_gram533_run : box12112_20_gram531_right.bind (run row12112Orientation.signs 53 0xb1a4a154b432b1324231431054ba429643b2b4326431423140316450431054ba43b2b372b43242514051431054ba72859265b563b263b3727532b43242514051431054ba95868673b563b263b372405154ba7285b563b263b372763275327285b263516353825082b372) = box12112_20_gram533_run32 :=
  run_from_eq row12112Orientation.signs 32 21 0xb1a4a154b432b1324231431054ba429643b2b4326431423140316450431054ba43b2b372b43242514051431054ba72859265b563b263b3727532b43242514051431054ba95868673b563b263b372405154ba7285b563b263b372763275327285b263516353825082b372 box12112_20_gram533_run0_eq (box12112_20_gram533_run32_eq)

def box12112_20_gram533 : Tree 12 := .close 53 0xb1a4a154b432b1324231431054ba429643b2b4326431423140316450431054ba43b2b372b43242514051431054ba72859265b563b263b3727532b43242514051431054ba95868673b563b263b372405154ba7285b563b263b372763275327285b263516353825082b372
private theorem box12112_20_gram533_checked : box12112_20_gram533.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram531_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram533_run (by decide +kernel)

def box12112_20_gram531 : Tree 12 := .split 21 0xb263b372b263b372b263b372b263b37272857563b2634210768372835062863265326132513260322130 2 8 (-173305477418109) box12112_20_gram532 box12112_20_gram533
private theorem box12112_20_gram531_checked : box12112_20_gram531.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram530_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram531_run box12112_20_gram531_left_eq box12112_20_gram531_right_eq box12112_20_gram532_checked box12112_20_gram533_checked

private def box12112_20_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram530_right.bind (run row12112Orientation.signs 9 0x819691838653936286328132613292712130))).map Grid.toRows)
private def box12112_20_gram534_run0 : Option (Grid 12) := box12112_20_gram534_run0Rows.map Grid.ofRows
private theorem box12112_20_gram534_run0_eq : (box12112_20_gram530_right.bind (run row12112Orientation.signs 9 0x819691838653936286328132613292712130)) = box12112_20_gram534_run0 := by decide +kernel

private theorem box12112_20_gram534_run : box12112_20_gram530_right.bind (run row12112Orientation.signs 9 0x819691838653936286328132613292712130) = box12112_20_gram534_run0 :=
  box12112_20_gram534_run0_eq

def box12112_20_gram534 : Tree 12 := .close 9 0x819691838653936286328132613292712130
private theorem box12112_20_gram534_checked : box12112_20_gram534.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram530_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram534_run (by decide +kernel)

def box12112_20_gram530 : Tree 12 := .split 5 0x7285b165756376835163 2 3 (35990283187963) box12112_20_gram531 box12112_20_gram534
private theorem box12112_20_gram530_checked : box12112_20_gram530.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram529_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram530_run box12112_20_gram530_left_eq box12112_20_gram530_right_eq box12112_20_gram531_checked box12112_20_gram534_checked

private def box12112_20_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram529_right.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37272857563b263b1657683516365326132))).map Grid.toRows)
private def box12112_20_gram535_run0 : Option (Grid 12) := box12112_20_gram535_run0Rows.map Grid.ofRows
private theorem box12112_20_gram535_run0_eq : (box12112_20_gram529_right.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37272857563b263b1657683516365326132)) = box12112_20_gram535_run0 := by decide +kernel

private theorem box12112_20_gram535_run : box12112_20_gram529_right.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37272857563b263b1657683516365326132) = box12112_20_gram535_run0 :=
  box12112_20_gram535_run0_eq

private def box12112_20_gram535_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram535_run0 0 0 2 3 (35990283187963) false).map Grid.toRows)
private def box12112_20_gram535_left : Option (Grid 12) := box12112_20_gram535_leftRows.map Grid.ofRows
private theorem box12112_20_gram535_left_eq : splitChild? row12112Orientation.signs box12112_20_gram535_run0 0 0 2 3 (35990283187963) false = box12112_20_gram535_left := by decide +kernel

private def box12112_20_gram535_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram535_run0 0 0 2 3 (35990283187963) true).map Grid.toRows)
private def box12112_20_gram535_right : Option (Grid 12) := box12112_20_gram535_rightRows.map Grid.ofRows
private theorem box12112_20_gram535_right_eq : splitChild? row12112Orientation.signs box12112_20_gram535_run0 0 0 2 3 (35990283187963) true = box12112_20_gram535_right := by decide +kernel

private def box12112_20_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram535_left.bind (run row12112Orientation.signs 4 0x4210613251322130))).map Grid.toRows)
private def box12112_20_gram536_run0 : Option (Grid 12) := box12112_20_gram536_run0Rows.map Grid.ofRows
private theorem box12112_20_gram536_run0_eq : (box12112_20_gram535_left.bind (run row12112Orientation.signs 4 0x4210613251322130)) = box12112_20_gram536_run0 := by decide +kernel

private theorem box12112_20_gram536_run : box12112_20_gram535_left.bind (run row12112Orientation.signs 4 0x4210613251322130) = box12112_20_gram536_run0 :=
  box12112_20_gram536_run0_eq

private def box12112_20_gram536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram536_run0 0 0 2 8 (-173305477418109) false).map Grid.toRows)
private def box12112_20_gram536_left : Option (Grid 12) := box12112_20_gram536_leftRows.map Grid.ofRows
private theorem box12112_20_gram536_left_eq : splitChild? row12112Orientation.signs box12112_20_gram536_run0 0 0 2 8 (-173305477418109) false = box12112_20_gram536_left := by decide +kernel

private def box12112_20_gram536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram536_run0 0 0 2 8 (-173305477418109) true).map Grid.toRows)
private def box12112_20_gram536_right : Option (Grid 12) := box12112_20_gram536_rightRows.map Grid.ofRows
private theorem box12112_20_gram536_right_eq : splitChild? row12112Orientation.signs box12112_20_gram536_run0 0 0 2 8 (-173305477418109) true = box12112_20_gram536_right := by decide +kernel

private def box12112_20_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram536_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_20_gram537_run0 : Option (Grid 12) := box12112_20_gram537_run0Rows.map Grid.ofRows
private theorem box12112_20_gram537_run0_eq : (box12112_20_gram536_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_20_gram537_run0 := by decide +kernel

private theorem box12112_20_gram537_run : box12112_20_gram536_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_20_gram537_run0 :=
  box12112_20_gram537_run0_eq

def box12112_20_gram537 : Tree 12 := .close 1 0x8120
private theorem box12112_20_gram537_checked : box12112_20_gram537.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram536_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram537_run (by decide +kernel)

private def box12112_20_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram536_right.bind (run row12112Orientation.signs 32 0xb1a4a154b432b132431054ba4296b432643142314031431043b2b37264514251405154bab43243109265b563b2639582b3724251405154bab563b263b372506265327285b26351635082b372))).map Grid.toRows)
private def box12112_20_gram538_run0 : Option (Grid 12) := box12112_20_gram538_run0Rows.map Grid.ofRows
private theorem box12112_20_gram538_run0_eq : (box12112_20_gram536_right.bind (run row12112Orientation.signs 32 0xb1a4a154b432b132431054ba4296b432643142314031431043b2b37264514251405154bab43243109265b563b2639582b3724251405154bab563b263b372506265327285b26351635082b372)) = box12112_20_gram538_run0 := by decide +kernel

private def box12112_20_gram538_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram538_run0.bind (run row12112Orientation.signs 6 0xb1a4a154b432b132431054ba))).map Grid.toRows)
private def box12112_20_gram538_run32 : Option (Grid 12) := box12112_20_gram538_run32Rows.map Grid.ofRows
private theorem box12112_20_gram538_run32_eq : (box12112_20_gram538_run0.bind (run row12112Orientation.signs 6 0xb1a4a154b432b132431054ba)) = box12112_20_gram538_run32 := by decide +kernel

private theorem box12112_20_gram538_run : box12112_20_gram536_right.bind (run row12112Orientation.signs 38 0xb1a4a154b432b132431054ba4296b432643142314031431043b2b37264514251405154bab43243109265b563b2639582b3724251405154bab563b263b372506265327285b26351635082b372) = box12112_20_gram538_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xb1a4a154b432b132431054ba4296b432643142314031431043b2b37264514251405154bab43243109265b563b2639582b3724251405154bab563b263b372506265327285b26351635082b372 box12112_20_gram538_run0_eq (box12112_20_gram538_run32_eq)

def box12112_20_gram538 : Tree 12 := .close 38 0xb1a4a154b432b132431054ba4296b432643142314031431043b2b37264514251405154bab43243109265b563b2639582b3724251405154bab563b263b372506265327285b26351635082b372
private theorem box12112_20_gram538_checked : box12112_20_gram538.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram536_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram538_run (by decide +kernel)

def box12112_20_gram536 : Tree 12 := .split 4 0x4210613251322130 2 8 (-173305477418109) box12112_20_gram537 box12112_20_gram538
private theorem box12112_20_gram536_checked : box12112_20_gram536.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram535_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram536_run box12112_20_gram536_left_eq box12112_20_gram536_right_eq box12112_20_gram537_checked box12112_20_gram538_checked

private def box12112_20_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram535_right.bind (run row12112Orientation.signs 23 0x51baa1b88196a8b5b1a5a19491835183b5638653b3825382b3729362b83286326532b13281326132513292712130))).map Grid.toRows)
private def box12112_20_gram539_run0 : Option (Grid 12) := box12112_20_gram539_run0Rows.map Grid.ofRows
private theorem box12112_20_gram539_run0_eq : (box12112_20_gram535_right.bind (run row12112Orientation.signs 23 0x51baa1b88196a8b5b1a5a19491835183b5638653b3825382b3729362b83286326532b13281326132513292712130)) = box12112_20_gram539_run0 := by decide +kernel

private theorem box12112_20_gram539_run : box12112_20_gram535_right.bind (run row12112Orientation.signs 23 0x51baa1b88196a8b5b1a5a19491835183b5638653b3825382b3729362b83286326532b13281326132513292712130) = box12112_20_gram539_run0 :=
  box12112_20_gram539_run0_eq

def box12112_20_gram539 : Tree 12 := .close 23 0x51baa1b88196a8b5b1a5a19491835183b5638653b3825382b3729362b83286326532b13281326132513292712130
private theorem box12112_20_gram539_checked : box12112_20_gram539.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram535_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram539_run (by decide +kernel)

def box12112_20_gram535 : Tree 12 := .split 24 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37272857563b263b1657683516365326132 2 3 (35990283187963) box12112_20_gram536 box12112_20_gram539
private theorem box12112_20_gram535_checked : box12112_20_gram535.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram529_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram535_run box12112_20_gram535_left_eq box12112_20_gram535_right_eq box12112_20_gram536_checked box12112_20_gram539_checked

def box12112_20_gram529 : Tree 12 := .split 1 0x8632 3 6 (29467159600769) box12112_20_gram530 box12112_20_gram535
private theorem box12112_20_gram529_checked : box12112_20_gram529.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram527_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram529_run box12112_20_gram529_left_eq box12112_20_gram529_right_eq box12112_20_gram530_checked box12112_20_gram535_checked

def box12112_20_gram527 : Tree 12 := .split 4 0x5162653261322130 2 8 (-184759304999175) box12112_20_gram528 box12112_20_gram529
private theorem box12112_20_gram527_checked : box12112_20_gram527.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram526_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram527_run box12112_20_gram527_left_eq box12112_20_gram527_right_eq box12112_20_gram528_checked box12112_20_gram529_checked

private def box12112_20_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram526_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_20_gram540_run0 : Option (Grid 12) := box12112_20_gram540_run0Rows.map Grid.ofRows
private theorem box12112_20_gram540_run0_eq : (box12112_20_gram526_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_20_gram540_run0 := by decide +kernel

private theorem box12112_20_gram540_run : box12112_20_gram526_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_20_gram540_run0 :=
  box12112_20_gram540_run0_eq

def box12112_20_gram540 : Tree 12 := .close 1 0x8032
private theorem box12112_20_gram540_checked : box12112_20_gram540.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram526_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram540_run (by decide +kernel)

def box12112_20_gram526 : Tree 12 := .split 0 0x0 2 3 (47574847511677) box12112_20_gram527 box12112_20_gram540
private theorem box12112_20_gram526_checked : box12112_20_gram526.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram525_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram526_run box12112_20_gram526_left_eq box12112_20_gram526_right_eq box12112_20_gram527_checked box12112_20_gram540_checked

private theorem box12112_20_gram541_run : box12112_20_gram525_right.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram525_right :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram525_right

private def box12112_20_gram541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram525_right 0 0 2 3 (47574847511677) false).map Grid.toRows)
private def box12112_20_gram541_left : Option (Grid 12) := box12112_20_gram541_leftRows.map Grid.ofRows
private theorem box12112_20_gram541_left_eq : splitChild? row12112Orientation.signs box12112_20_gram525_right 0 0 2 3 (47574847511677) false = box12112_20_gram541_left := by decide +kernel

private def box12112_20_gram541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram525_right 0 0 2 3 (47574847511677) true).map Grid.toRows)
private def box12112_20_gram541_right : Option (Grid 12) := box12112_20_gram541_rightRows.map Grid.ofRows
private theorem box12112_20_gram541_right_eq : splitChild? row12112Orientation.signs box12112_20_gram525_right 0 0 2 3 (47574847511677) true = box12112_20_gram541_right := by decide +kernel

private def box12112_20_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram541_left.bind (run row12112Orientation.signs 5 0x72835162653261322130))).map Grid.toRows)
private def box12112_20_gram542_run0 : Option (Grid 12) := box12112_20_gram542_run0Rows.map Grid.ofRows
private theorem box12112_20_gram542_run0_eq : (box12112_20_gram541_left.bind (run row12112Orientation.signs 5 0x72835162653261322130)) = box12112_20_gram542_run0 := by decide +kernel

private theorem box12112_20_gram542_run : box12112_20_gram541_left.bind (run row12112Orientation.signs 5 0x72835162653261322130) = box12112_20_gram542_run0 :=
  box12112_20_gram542_run0_eq

private def box12112_20_gram542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram542_run0 0 0 2 8 (-184759304999175) false).map Grid.toRows)
private def box12112_20_gram542_left : Option (Grid 12) := box12112_20_gram542_leftRows.map Grid.ofRows
private theorem box12112_20_gram542_left_eq : splitChild? row12112Orientation.signs box12112_20_gram542_run0 0 0 2 8 (-184759304999175) false = box12112_20_gram542_left := by decide +kernel

private def box12112_20_gram542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram542_run0 0 0 2 8 (-184759304999175) true).map Grid.toRows)
private def box12112_20_gram542_right : Option (Grid 12) := box12112_20_gram542_rightRows.map Grid.ofRows
private theorem box12112_20_gram542_right_eq : splitChild? row12112Orientation.signs box12112_20_gram542_run0 0 0 2 8 (-184759304999175) true = box12112_20_gram542_right := by decide +kernel

private def box12112_20_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram542_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_20_gram543_run0 : Option (Grid 12) := box12112_20_gram543_run0Rows.map Grid.ofRows
private theorem box12112_20_gram543_run0_eq : (box12112_20_gram542_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_20_gram543_run0 := by decide +kernel

private theorem box12112_20_gram543_run : box12112_20_gram542_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_20_gram543_run0 :=
  box12112_20_gram543_run0_eq

def box12112_20_gram543 : Tree 12 := .close 1 0x8120
private theorem box12112_20_gram543_checked : box12112_20_gram543.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram542_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram543_run (by decide +kernel)

private def box12112_20_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram542_right.bind (run row12112Orientation.signs 2 0xb1735082))).map Grid.toRows)
private def box12112_20_gram544_run0 : Option (Grid 12) := box12112_20_gram544_run0Rows.map Grid.ofRows
private theorem box12112_20_gram544_run0_eq : (box12112_20_gram542_right.bind (run row12112Orientation.signs 2 0xb1735082)) = box12112_20_gram544_run0 := by decide +kernel

private theorem box12112_20_gram544_run : box12112_20_gram542_right.bind (run row12112Orientation.signs 2 0xb1735082) = box12112_20_gram544_run0 :=
  box12112_20_gram544_run0_eq

private def box12112_20_gram544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram544_run0 0 0 3 6 (53227133008841) false).map Grid.toRows)
private def box12112_20_gram544_left : Option (Grid 12) := box12112_20_gram544_leftRows.map Grid.ofRows
private theorem box12112_20_gram544_left_eq : splitChild? row12112Orientation.signs box12112_20_gram544_run0 0 0 3 6 (53227133008841) false = box12112_20_gram544_left := by decide +kernel

private def box12112_20_gram544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram544_run0 0 0 3 6 (53227133008841) true).map Grid.toRows)
private def box12112_20_gram544_right : Option (Grid 12) := box12112_20_gram544_rightRows.map Grid.ofRows
private theorem box12112_20_gram544_right_eq : splitChild? row12112Orientation.signs box12112_20_gram544_run0 0 0 3 6 (53227133008841) true = box12112_20_gram544_right := by decide +kernel

private def box12112_20_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram544_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b37272857563b263768351638632))).map Grid.toRows)
private def box12112_20_gram545_run0 : Option (Grid 12) := box12112_20_gram545_run0Rows.map Grid.ofRows
private theorem box12112_20_gram545_run0_eq : (box12112_20_gram544_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b37272857563b263768351638632)) = box12112_20_gram545_run0 := by decide +kernel

private theorem box12112_20_gram545_run : box12112_20_gram544_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b37272857563b263768351638632) = box12112_20_gram545_run0 :=
  box12112_20_gram545_run0_eq

private def box12112_20_gram545_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram545_run0 0 0 2 3 (35990283187963) false).map Grid.toRows)
private def box12112_20_gram545_left : Option (Grid 12) := box12112_20_gram545_leftRows.map Grid.ofRows
private theorem box12112_20_gram545_left_eq : splitChild? row12112Orientation.signs box12112_20_gram545_run0 0 0 2 3 (35990283187963) false = box12112_20_gram545_left := by decide +kernel

private def box12112_20_gram545_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram545_run0 0 0 2 3 (35990283187963) true).map Grid.toRows)
private def box12112_20_gram545_right : Option (Grid 12) := box12112_20_gram545_rightRows.map Grid.ofRows
private theorem box12112_20_gram545_right_eq : splitChild? row12112Orientation.signs box12112_20_gram545_run0 0 0 2 3 (35990283187963) true = box12112_20_gram545_right := by decide +kernel

private def box12112_20_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram545_left.bind (run row12112Orientation.signs 23 0x72857563b26376b2b37272857563b26376b2b37272857563b26376b2b37242107283b263b3726532613251322130))).map Grid.toRows)
private def box12112_20_gram546_run0 : Option (Grid 12) := box12112_20_gram546_run0Rows.map Grid.ofRows
private theorem box12112_20_gram546_run0_eq : (box12112_20_gram545_left.bind (run row12112Orientation.signs 23 0x72857563b26376b2b37272857563b26376b2b37272857563b26376b2b37242107283b263b3726532613251322130)) = box12112_20_gram546_run0 := by decide +kernel

private theorem box12112_20_gram546_run : box12112_20_gram545_left.bind (run row12112Orientation.signs 23 0x72857563b26376b2b37272857563b26376b2b37272857563b26376b2b37242107283b263b3726532613251322130) = box12112_20_gram546_run0 :=
  box12112_20_gram546_run0_eq

private def box12112_20_gram546_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram546_run0 0 0 2 8 (-173305477418109) false).map Grid.toRows)
private def box12112_20_gram546_left : Option (Grid 12) := box12112_20_gram546_leftRows.map Grid.ofRows
private theorem box12112_20_gram546_left_eq : splitChild? row12112Orientation.signs box12112_20_gram546_run0 0 0 2 8 (-173305477418109) false = box12112_20_gram546_left := by decide +kernel

private def box12112_20_gram546_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram546_run0 0 0 2 8 (-173305477418109) true).map Grid.toRows)
private def box12112_20_gram546_right : Option (Grid 12) := box12112_20_gram546_rightRows.map Grid.ofRows
private theorem box12112_20_gram546_right_eq : splitChild? row12112Orientation.signs box12112_20_gram546_run0 0 0 2 8 (-173305477418109) true = box12112_20_gram546_right := by decide +kernel

private def box12112_20_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram546_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_20_gram547_run0 : Option (Grid 12) := box12112_20_gram547_run0Rows.map Grid.ofRows
private theorem box12112_20_gram547_run0_eq : (box12112_20_gram546_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_20_gram547_run0 := by decide +kernel

private theorem box12112_20_gram547_run : box12112_20_gram546_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_20_gram547_run0 :=
  box12112_20_gram547_run0_eq

def box12112_20_gram547 : Tree 12 := .close 1 0x8120
private theorem box12112_20_gram547_checked : box12112_20_gram547.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram546_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram547_run (by decide +kernel)

private def box12112_20_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram546_right.bind (run row12112Orientation.signs 32 0xb1a4a154b4324231431054ba429643b2b432b1326431423140314310b26343b2b37264514251405154ba72859265b5637563b26376b29582b372b4324251431054bab563b263b372405154ba72859265b5637563b2635163506376b253825082b372))).map Grid.toRows)
private def box12112_20_gram548_run0 : Option (Grid 12) := box12112_20_gram548_run0Rows.map Grid.ofRows
private theorem box12112_20_gram548_run0_eq : (box12112_20_gram546_right.bind (run row12112Orientation.signs 32 0xb1a4a154b4324231431054ba429643b2b432b1326431423140314310b26343b2b37264514251405154ba72859265b5637563b26376b29582b372b4324251431054bab563b263b372405154ba72859265b5637563b2635163506376b253825082b372)) = box12112_20_gram548_run0 := by decide +kernel

private def box12112_20_gram548_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram548_run0.bind (run row12112Orientation.signs 17 0xb1a4a154b4324231431054ba429643b2b432b1326431423140314310b26343b2b372))).map Grid.toRows)
private def box12112_20_gram548_run32 : Option (Grid 12) := box12112_20_gram548_run32Rows.map Grid.ofRows
private theorem box12112_20_gram548_run32_eq : (box12112_20_gram548_run0.bind (run row12112Orientation.signs 17 0xb1a4a154b4324231431054ba429643b2b432b1326431423140314310b26343b2b372)) = box12112_20_gram548_run32 := by decide +kernel

private theorem box12112_20_gram548_run : box12112_20_gram546_right.bind (run row12112Orientation.signs 49 0xb1a4a154b4324231431054ba429643b2b432b1326431423140314310b26343b2b37264514251405154ba72859265b5637563b26376b29582b372b4324251431054bab563b263b372405154ba72859265b5637563b2635163506376b253825082b372) = box12112_20_gram548_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0xb1a4a154b4324231431054ba429643b2b432b1326431423140314310b26343b2b37264514251405154ba72859265b5637563b26376b29582b372b4324251431054bab563b263b372405154ba72859265b5637563b2635163506376b253825082b372 box12112_20_gram548_run0_eq (box12112_20_gram548_run32_eq)

def box12112_20_gram548 : Tree 12 := .close 49 0xb1a4a154b4324231431054ba429643b2b432b1326431423140314310b26343b2b37264514251405154ba72859265b5637563b26376b29582b372b4324251431054bab563b263b372405154ba72859265b5637563b2635163506376b253825082b372
private theorem box12112_20_gram548_checked : box12112_20_gram548.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram546_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram548_run (by decide +kernel)

def box12112_20_gram546 : Tree 12 := .split 23 0x72857563b26376b2b37272857563b26376b2b37272857563b26376b2b37242107283b263b3726532613251322130 2 8 (-173305477418109) box12112_20_gram547 box12112_20_gram548
private theorem box12112_20_gram546_checked : box12112_20_gram546.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram545_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram546_run box12112_20_gram546_left_eq box12112_20_gram546_right_eq box12112_20_gram547_checked box12112_20_gram548_checked

private def box12112_20_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram545_right.bind (run row12112Orientation.signs 20 0x532151ba5386b1a5a19491835183b5638653b3825382b372936286326532b1328132513292712130))).map Grid.toRows)
private def box12112_20_gram549_run0 : Option (Grid 12) := box12112_20_gram549_run0Rows.map Grid.ofRows
private theorem box12112_20_gram549_run0_eq : (box12112_20_gram545_right.bind (run row12112Orientation.signs 20 0x532151ba5386b1a5a19491835183b5638653b3825382b372936286326532b1328132513292712130)) = box12112_20_gram549_run0 := by decide +kernel

private theorem box12112_20_gram549_run : box12112_20_gram545_right.bind (run row12112Orientation.signs 20 0x532151ba5386b1a5a19491835183b5638653b3825382b372936286326532b1328132513292712130) = box12112_20_gram549_run0 :=
  box12112_20_gram549_run0_eq

def box12112_20_gram549 : Tree 12 := .close 20 0x532151ba5386b1a5a19491835183b5638653b3825382b372936286326532b1328132513292712130
private theorem box12112_20_gram549_checked : box12112_20_gram549.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram545_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram549_run (by decide +kernel)

def box12112_20_gram545 : Tree 12 := .split 16 0xb263b372b263b372b263b372b263b372b263b37272857563b263768351638632 2 3 (35990283187963) box12112_20_gram546 box12112_20_gram549
private theorem box12112_20_gram545_checked : box12112_20_gram545.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram544_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram545_run box12112_20_gram545_left_eq box12112_20_gram545_right_eq box12112_20_gram546_checked box12112_20_gram549_checked

private def box12112_20_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram544_right.bind (run row12112Orientation.signs 32 0x72857563b26376b2b37272857563b26376b2b37272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b37272857563b26376b2b372b36272857563b26376b2b372b263b37272857563b263b372763272857563b2635163865376326532))).map Grid.toRows)
private def box12112_20_gram550_run0 : Option (Grid 12) := box12112_20_gram550_run0Rows.map Grid.ofRows
private theorem box12112_20_gram550_run0_eq : (box12112_20_gram544_right.bind (run row12112Orientation.signs 32 0x72857563b26376b2b37272857563b26376b2b37272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b37272857563b26376b2b372b36272857563b26376b2b372b263b37272857563b263b372763272857563b2635163865376326532)) = box12112_20_gram550_run0 := by decide +kernel

private def box12112_20_gram550_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram550_run0.bind (run row12112Orientation.signs 20 0x72857563b26376b2b37272857563b26376b2b37272857563b26376b2b372b36272857563b26376b2))).map Grid.toRows)
private def box12112_20_gram550_run32 : Option (Grid 12) := box12112_20_gram550_run32Rows.map Grid.ofRows
private theorem box12112_20_gram550_run32_eq : (box12112_20_gram550_run0.bind (run row12112Orientation.signs 20 0x72857563b26376b2b37272857563b26376b2b37272857563b26376b2b372b36272857563b26376b2)) = box12112_20_gram550_run32 := by decide +kernel

private theorem box12112_20_gram550_run : box12112_20_gram544_right.bind (run row12112Orientation.signs 52 0x72857563b26376b2b37272857563b26376b2b37272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b37272857563b26376b2b372b36272857563b26376b2b372b263b37272857563b263b372763272857563b2635163865376326532) = box12112_20_gram550_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0x72857563b26376b2b37272857563b26376b2b37272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b37272857563b26376b2b372b36272857563b26376b2b372b263b37272857563b263b372763272857563b2635163865376326532 box12112_20_gram550_run0_eq (box12112_20_gram550_run32_eq)

private def box12112_20_gram550_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram550_run32 0 0 2 3 (35990283187963) false).map Grid.toRows)
private def box12112_20_gram550_left : Option (Grid 12) := box12112_20_gram550_leftRows.map Grid.ofRows
private theorem box12112_20_gram550_left_eq : splitChild? row12112Orientation.signs box12112_20_gram550_run32 0 0 2 3 (35990283187963) false = box12112_20_gram550_left := by decide +kernel

private def box12112_20_gram550_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram550_run32 0 0 2 3 (35990283187963) true).map Grid.toRows)
private def box12112_20_gram550_right : Option (Grid 12) := box12112_20_gram550_rightRows.map Grid.ofRows
private theorem box12112_20_gram550_right_eq : splitChild? row12112Orientation.signs box12112_20_gram550_run32 0 0 2 3 (35990283187963) true = box12112_20_gram550_right := by decide +kernel

private def box12112_20_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram550_left.bind (run row12112Orientation.signs 11 0x72857563b26376b2b372421072836532613251322130))).map Grid.toRows)
private def box12112_20_gram551_run0 : Option (Grid 12) := box12112_20_gram551_run0Rows.map Grid.ofRows
private theorem box12112_20_gram551_run0_eq : (box12112_20_gram550_left.bind (run row12112Orientation.signs 11 0x72857563b26376b2b372421072836532613251322130)) = box12112_20_gram551_run0 := by decide +kernel

private theorem box12112_20_gram551_run : box12112_20_gram550_left.bind (run row12112Orientation.signs 11 0x72857563b26376b2b372421072836532613251322130) = box12112_20_gram551_run0 :=
  box12112_20_gram551_run0_eq

private def box12112_20_gram551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram551_run0 0 0 2 8 (-173305477418109) false).map Grid.toRows)
private def box12112_20_gram551_left : Option (Grid 12) := box12112_20_gram551_leftRows.map Grid.ofRows
private theorem box12112_20_gram551_left_eq : splitChild? row12112Orientation.signs box12112_20_gram551_run0 0 0 2 8 (-173305477418109) false = box12112_20_gram551_left := by decide +kernel

private def box12112_20_gram551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram551_run0 0 0 2 8 (-173305477418109) true).map Grid.toRows)
private def box12112_20_gram551_right : Option (Grid 12) := box12112_20_gram551_rightRows.map Grid.ofRows
private theorem box12112_20_gram551_right_eq : splitChild? row12112Orientation.signs box12112_20_gram551_run0 0 0 2 8 (-173305477418109) true = box12112_20_gram551_right := by decide +kernel

private def box12112_20_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram551_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_20_gram552_run0 : Option (Grid 12) := box12112_20_gram552_run0Rows.map Grid.ofRows
private theorem box12112_20_gram552_run0_eq : (box12112_20_gram551_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_20_gram552_run0 := by decide +kernel

private theorem box12112_20_gram552_run : box12112_20_gram551_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_20_gram552_run0 :=
  box12112_20_gram552_run0_eq

def box12112_20_gram552 : Tree 12 := .close 1 0x8120
private theorem box12112_20_gram552_checked : box12112_20_gram552.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram551_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram552_run (by decide +kernel)

private def box12112_20_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram551_right.bind (run row12112Orientation.signs 32 0x51bab1a4b563b432b132a1324251431054baa3b842a5a3b2b372b362b43242514051431054baa3b8a2b8a3b6a8b5a2857285b873b5637563b26376b2b372a152405154baa2b8a8b57285b873b5637563b26351635063a6b276b253825082b372b362))).map Grid.toRows)
private def box12112_20_gram553_run0 : Option (Grid 12) := box12112_20_gram553_run0Rows.map Grid.ofRows
private theorem box12112_20_gram553_run0_eq : (box12112_20_gram551_right.bind (run row12112Orientation.signs 32 0x51bab1a4b563b432b132a1324251431054baa3b842a5a3b2b372b362b43242514051431054baa3b8a2b8a3b6a8b5a2857285b873b5637563b26376b2b372a152405154baa2b8a8b57285b873b5637563b26351635063a6b276b253825082b372b362)) = box12112_20_gram553_run0 := by decide +kernel

private def box12112_20_gram553_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram553_run0.bind (run row12112Orientation.signs 17 0x51bab1a4b563b432b132a1324251431054baa3b842a5a3b2b372b362b43242514051))).map Grid.toRows)
private def box12112_20_gram553_run32 : Option (Grid 12) := box12112_20_gram553_run32Rows.map Grid.ofRows
private theorem box12112_20_gram553_run32_eq : (box12112_20_gram553_run0.bind (run row12112Orientation.signs 17 0x51bab1a4b563b432b132a1324251431054baa3b842a5a3b2b372b362b43242514051)) = box12112_20_gram553_run32 := by decide +kernel

private theorem box12112_20_gram553_run : box12112_20_gram551_right.bind (run row12112Orientation.signs 49 0x51bab1a4b563b432b132a1324251431054baa3b842a5a3b2b372b362b43242514051431054baa3b8a2b8a3b6a8b5a2857285b873b5637563b26376b2b372a152405154baa2b8a8b57285b873b5637563b26351635063a6b276b253825082b372b362) = box12112_20_gram553_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0x51bab1a4b563b432b132a1324251431054baa3b842a5a3b2b372b362b43242514051431054baa3b8a2b8a3b6a8b5a2857285b873b5637563b26376b2b372a152405154baa2b8a8b57285b873b5637563b26351635063a6b276b253825082b372b362 box12112_20_gram553_run0_eq (box12112_20_gram553_run32_eq)

def box12112_20_gram553 : Tree 12 := .close 49 0x51bab1a4b563b432b132a1324251431054baa3b842a5a3b2b372b362b43242514051431054baa3b8a2b8a3b6a8b5a2857285b873b5637563b26376b2b372a152405154baa2b8a8b57285b873b5637563b26351635063a6b276b253825082b372b362
private theorem box12112_20_gram553_checked : box12112_20_gram553.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram551_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram553_run (by decide +kernel)

def box12112_20_gram551 : Tree 12 := .split 11 0x72857563b26376b2b372421072836532613251322130 2 8 (-173305477418109) box12112_20_gram552 box12112_20_gram553
private theorem box12112_20_gram551_checked : box12112_20_gram551.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram550_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram551_run box12112_20_gram551_left_eq box12112_20_gram551_right_eq box12112_20_gram552_checked box12112_20_gram553_checked

private def box12112_20_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram550_right.bind (run row12112Orientation.signs 20 0x851051bab1a5a19491835183b5635063b3825382b372936280626532b13281325132603292712130))).map Grid.toRows)
private def box12112_20_gram554_run0 : Option (Grid 12) := box12112_20_gram554_run0Rows.map Grid.ofRows
private theorem box12112_20_gram554_run0_eq : (box12112_20_gram550_right.bind (run row12112Orientation.signs 20 0x851051bab1a5a19491835183b5635063b3825382b372936280626532b13281325132603292712130)) = box12112_20_gram554_run0 := by decide +kernel

private theorem box12112_20_gram554_run : box12112_20_gram550_right.bind (run row12112Orientation.signs 20 0x851051bab1a5a19491835183b5635063b3825382b372936280626532b13281325132603292712130) = box12112_20_gram554_run0 :=
  box12112_20_gram554_run0_eq

def box12112_20_gram554 : Tree 12 := .close 20 0x851051bab1a5a19491835183b5635063b3825382b372936280626532b13281325132603292712130
private theorem box12112_20_gram554_checked : box12112_20_gram554.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram550_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram554_run (by decide +kernel)

def box12112_20_gram550 : Tree 12 := .split 52 0x72857563b26376b2b37272857563b26376b2b37272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b37272857563b26376b2b372b36272857563b26376b2b372b263b37272857563b263b372763272857563b2635163865376326532 2 3 (35990283187963) box12112_20_gram551 box12112_20_gram554
private theorem box12112_20_gram550_checked : box12112_20_gram550.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram544_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram550_run box12112_20_gram550_left_eq box12112_20_gram550_right_eq box12112_20_gram551_checked box12112_20_gram554_checked

def box12112_20_gram544 : Tree 12 := .split 2 0xb1735082 3 6 (53227133008841) box12112_20_gram545 box12112_20_gram550
private theorem box12112_20_gram544_checked : box12112_20_gram544.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram542_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram544_run box12112_20_gram544_left_eq box12112_20_gram544_right_eq box12112_20_gram545_checked box12112_20_gram550_checked

def box12112_20_gram542 : Tree 12 := .split 5 0x72835162653261322130 2 8 (-184759304999175) box12112_20_gram543 box12112_20_gram544
private theorem box12112_20_gram542_checked : box12112_20_gram542.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram541_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram542_run box12112_20_gram542_left_eq box12112_20_gram542_right_eq box12112_20_gram543_checked box12112_20_gram544_checked

private def box12112_20_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram541_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_20_gram555_run0 : Option (Grid 12) := box12112_20_gram555_run0Rows.map Grid.ofRows
private theorem box12112_20_gram555_run0_eq : (box12112_20_gram541_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_20_gram555_run0 := by decide +kernel

private theorem box12112_20_gram555_run : box12112_20_gram541_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_20_gram555_run0 :=
  box12112_20_gram555_run0_eq

def box12112_20_gram555 : Tree 12 := .close 1 0x8032
private theorem box12112_20_gram555_checked : box12112_20_gram555.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram541_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram555_run (by decide +kernel)

def box12112_20_gram541 : Tree 12 := .split 0 0x0 2 3 (47574847511677) box12112_20_gram542 box12112_20_gram555
private theorem box12112_20_gram541_checked : box12112_20_gram541.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram525_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram541_run box12112_20_gram541_left_eq box12112_20_gram541_right_eq box12112_20_gram542_checked box12112_20_gram555_checked

def box12112_20_gram525 : Tree 12 := .split 0 0x0 3 6 (41347146304805) box12112_20_gram526 box12112_20_gram541
theorem box12112_20_gram525_checked : box12112_20_gram525.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram524_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram525_run box12112_20_gram525_left_eq box12112_20_gram525_right_eq box12112_20_gram526_checked box12112_20_gram541_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
