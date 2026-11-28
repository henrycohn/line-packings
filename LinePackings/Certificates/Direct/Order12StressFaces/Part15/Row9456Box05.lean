module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9456Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9456Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9456 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9456_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9456Pattern row9456Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box9456_5_start : Option (Grid 12) := box9456_5_startRows.map Grid.ofRows
private theorem box9456_5_start_eq : (some (angleStart row9456Pattern row9456Cuts (206004498580110, 206373934487043))) = box9456_5_start := by decide +kernel

private def box9456_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_5_start.bind (run row9456Orientation.signs 6 0x321072949674908390422140))).map Grid.toRows)
private def box9456_5_gram0_run0 : Option (Grid 12) := box9456_5_gram0_run0Rows.map Grid.ofRows
private theorem box9456_5_gram0_run0_eq : (box9456_5_start.bind (run row9456Orientation.signs 6 0x321072949674908390422140)) = box9456_5_gram0_run0 := by decide +kernel

private theorem box9456_5_gram0_run : box9456_5_start.bind (run row9456Orientation.signs 6 0x321072949674908390422140) = box9456_5_gram0_run0 :=
  box9456_5_gram0_run0_eq

private def box9456_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_5_gram0_run0 0 0 5 6 (113065928756824) false).map Grid.toRows)
private def box9456_5_gram0_left : Option (Grid 12) := box9456_5_gram0_leftRows.map Grid.ofRows
private theorem box9456_5_gram0_left_eq : splitChild? row9456Orientation.signs box9456_5_gram0_run0 0 0 5 6 (113065928756824) false = box9456_5_gram0_left := by decide +kernel

private def box9456_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_5_gram0_run0 0 0 5 6 (113065928756824) true).map Grid.toRows)
private def box9456_5_gram0_right : Option (Grid 12) := box9456_5_gram0_rightRows.map Grid.ofRows
private theorem box9456_5_gram0_right_eq : splitChild? row9456Orientation.signs box9456_5_gram0_run0 0 0 5 6 (113065928756824) true = box9456_5_gram0_right := by decide +kernel

private def box9456_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_5_gram0_left.bind (run row9456Orientation.signs 24 0x3240431076b9814340314380431040314380431040314380431040314380431040314380431040314380431040314380))).map Grid.toRows)
private def box9456_5_gram1_run0 : Option (Grid 12) := box9456_5_gram1_run0Rows.map Grid.ofRows
private theorem box9456_5_gram1_run0_eq : (box9456_5_gram0_left.bind (run row9456Orientation.signs 24 0x3240431076b9814340314380431040314380431040314380431040314380431040314380431040314380431040314380)) = box9456_5_gram1_run0 := by decide +kernel

private theorem box9456_5_gram1_run : box9456_5_gram0_left.bind (run row9456Orientation.signs 24 0x3240431076b9814340314380431040314380431040314380431040314380431040314380431040314380431040314380) = box9456_5_gram1_run0 :=
  box9456_5_gram1_run0_eq

private def box9456_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_5_gram1_run0 0 0 6 9 (-112579532586387) false).map Grid.toRows)
private def box9456_5_gram1_left : Option (Grid 12) := box9456_5_gram1_leftRows.map Grid.ofRows
private theorem box9456_5_gram1_left_eq : splitChild? row9456Orientation.signs box9456_5_gram1_run0 0 0 6 9 (-112579532586387) false = box9456_5_gram1_left := by decide +kernel

private def box9456_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_5_gram1_run0 0 0 6 9 (-112579532586387) true).map Grid.toRows)
private def box9456_5_gram1_right : Option (Grid 12) := box9456_5_gram1_rightRows.map Grid.ofRows
private theorem box9456_5_gram1_right_eq : splitChild? row9456Orientation.signs box9456_5_gram1_run0 0 0 6 9 (-112579532586387) true = box9456_5_gram1_right := by decide +kernel

private def box9456_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_5_gram1_left.bind (run row9456Orientation.signs 5 0x97b676b996b776b996b7))).map Grid.toRows)
private def box9456_5_gram2_run0 : Option (Grid 12) := box9456_5_gram2_run0Rows.map Grid.ofRows
private theorem box9456_5_gram2_run0_eq : (box9456_5_gram1_left.bind (run row9456Orientation.signs 5 0x97b676b996b776b996b7)) = box9456_5_gram2_run0 := by decide +kernel

private theorem box9456_5_gram2_run : box9456_5_gram1_left.bind (run row9456Orientation.signs 5 0x97b676b996b776b996b7) = box9456_5_gram2_run0 :=
  box9456_5_gram2_run0_eq

def box9456_5_gram2 : Tree 12 := .close 5 0x97b676b996b776b996b7
private theorem box9456_5_gram2_checked : box9456_5_gram2.checkToFrom row9456Orientation.signs (fun _ => false) box9456_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box9456_5_gram2_run (by decide +kernel)

private def box9456_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_5_gram1_right.bind (run row9456Orientation.signs 11 0x87939387967487648793608476b974b9b49686942130))).map Grid.toRows)
private def box9456_5_gram3_run0 : Option (Grid 12) := box9456_5_gram3_run0Rows.map Grid.ofRows
private theorem box9456_5_gram3_run0_eq : (box9456_5_gram1_right.bind (run row9456Orientation.signs 11 0x87939387967487648793608476b974b9b49686942130)) = box9456_5_gram3_run0 := by decide +kernel

private theorem box9456_5_gram3_run : box9456_5_gram1_right.bind (run row9456Orientation.signs 11 0x87939387967487648793608476b974b9b49686942130) = box9456_5_gram3_run0 :=
  box9456_5_gram3_run0_eq

private def box9456_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_5_gram3_run0 0 0 5 6 (66565018421401) false).map Grid.toRows)
private def box9456_5_gram3_left : Option (Grid 12) := box9456_5_gram3_leftRows.map Grid.ofRows
private theorem box9456_5_gram3_left_eq : splitChild? row9456Orientation.signs box9456_5_gram3_run0 0 0 5 6 (66565018421401) false = box9456_5_gram3_left := by decide +kernel

private def box9456_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_5_gram3_run0 0 0 5 6 (66565018421401) true).map Grid.toRows)
private def box9456_5_gram3_right : Option (Grid 12) := box9456_5_gram3_rightRows.map Grid.ofRows
private theorem box9456_5_gram3_right_eq : splitChild? row9456Orientation.signs box9456_5_gram3_run0 0 0 5 6 (66565018421401) true = box9456_5_gram3_right := by decide +kernel

private def box9456_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_5_gram3_left.bind (run row9456Orientation.signs 14 0x4280824042b682a6b26586a4a480a46565a254a2a06254b6b2a5a265))).map Grid.toRows)
private def box9456_5_gram4_run0 : Option (Grid 12) := box9456_5_gram4_run0Rows.map Grid.ofRows
private theorem box9456_5_gram4_run0_eq : (box9456_5_gram3_left.bind (run row9456Orientation.signs 14 0x4280824042b682a6b26586a4a480a46565a254a2a06254b6b2a5a265)) = box9456_5_gram4_run0 := by decide +kernel

private theorem box9456_5_gram4_run : box9456_5_gram3_left.bind (run row9456Orientation.signs 14 0x4280824042b682a6b26586a4a480a46565a254a2a06254b6b2a5a265) = box9456_5_gram4_run0 :=
  box9456_5_gram4_run0_eq

def box9456_5_gram4 : Tree 12 := .close 14 0x4280824042b682a6b26586a4a480a46565a254a2a06254b6b2a5a265
private theorem box9456_5_gram4_checked : box9456_5_gram4.checkToFrom row9456Orientation.signs (fun _ => false) box9456_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box9456_5_gram4_run (by decide +kernel)

private def box9456_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_5_gram3_right.bind (run row9456Orientation.signs 4 0x72b6b2a592a5a265))).map Grid.toRows)
private def box9456_5_gram5_run0 : Option (Grid 12) := box9456_5_gram5_run0Rows.map Grid.ofRows
private theorem box9456_5_gram5_run0_eq : (box9456_5_gram3_right.bind (run row9456Orientation.signs 4 0x72b6b2a592a5a265)) = box9456_5_gram5_run0 := by decide +kernel

private theorem box9456_5_gram5_run : box9456_5_gram3_right.bind (run row9456Orientation.signs 4 0x72b6b2a592a5a265) = box9456_5_gram5_run0 :=
  box9456_5_gram5_run0_eq

private def box9456_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_5_gram5_run0 0 0 6 9 (-81362985447602) false).map Grid.toRows)
private def box9456_5_gram5_left : Option (Grid 12) := box9456_5_gram5_leftRows.map Grid.ofRows
private theorem box9456_5_gram5_left_eq : splitChild? row9456Orientation.signs box9456_5_gram5_run0 0 0 6 9 (-81362985447602) false = box9456_5_gram5_left := by decide +kernel

private def box9456_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_5_gram5_run0 0 0 6 9 (-81362985447602) true).map Grid.toRows)
private def box9456_5_gram5_right : Option (Grid 12) := box9456_5_gram5_rightRows.map Grid.ofRows
private theorem box9456_5_gram5_right_eq : splitChild? row9456Orientation.signs box9456_5_gram5_run0 0 0 6 9 (-81362985447602) true = box9456_5_gram5_right := by decide +kernel

private def box9456_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_5_gram5_left.bind (run row9456Orientation.signs 32 0x3120329893b7b39782a6937692852184867382312130321085ba63b9b398639863b7b897b397938721848793987382416320938782a681766084b8648764867176b974b9b496))).map Grid.toRows)
private def box9456_5_gram6_run0 : Option (Grid 12) := box9456_5_gram6_run0Rows.map Grid.ofRows
private theorem box9456_5_gram6_run0_eq : (box9456_5_gram5_left.bind (run row9456Orientation.signs 32 0x3120329893b7b39782a6937692852184867382312130321085ba63b9b398639863b7b897b397938721848793987382416320938782a681766084b8648764867176b974b9b496)) = box9456_5_gram6_run0 := by decide +kernel

private def box9456_5_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_5_gram6_run0.bind (run row9456Orientation.signs 3 0x3120329893b7))).map Grid.toRows)
private def box9456_5_gram6_run32 : Option (Grid 12) := box9456_5_gram6_run32Rows.map Grid.ofRows
private theorem box9456_5_gram6_run32_eq : (box9456_5_gram6_run0.bind (run row9456Orientation.signs 3 0x3120329893b7)) = box9456_5_gram6_run32 := by decide +kernel

private theorem box9456_5_gram6_run : box9456_5_gram5_left.bind (run row9456Orientation.signs 35 0x3120329893b7b39782a6937692852184867382312130321085ba63b9b398639863b7b897b397938721848793987382416320938782a681766084b8648764867176b974b9b496) = box9456_5_gram6_run32 :=
  run_from_eq row9456Orientation.signs 32 3 0x3120329893b7b39782a6937692852184867382312130321085ba63b9b398639863b7b897b397938721848793987382416320938782a681766084b8648764867176b974b9b496 box9456_5_gram6_run0_eq (box9456_5_gram6_run32_eq)

def box9456_5_gram6 : Tree 12 := .close 35 0x3120329893b7b39782a6937692852184867382312130321085ba63b9b398639863b7b897b397938721848793987382416320938782a681766084b8648764867176b974b9b496
private theorem box9456_5_gram6_checked : box9456_5_gram6.checkToFrom row9456Orientation.signs (fun _ => false) box9456_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box9456_5_gram6_run (by decide +kernel)

private def box9456_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_5_gram5_right.bind (run row9456Orientation.signs 30 0x729692767295928572839873758292617261724182312130321085ba76b981962184967491746174b8648764824174b982a6b4968196917686947694))).map Grid.toRows)
private def box9456_5_gram7_run0 : Option (Grid 12) := box9456_5_gram7_run0Rows.map Grid.ofRows
private theorem box9456_5_gram7_run0_eq : (box9456_5_gram5_right.bind (run row9456Orientation.signs 30 0x729692767295928572839873758292617261724182312130321085ba76b981962184967491746174b8648764824174b982a6b4968196917686947694)) = box9456_5_gram7_run0 := by decide +kernel

private theorem box9456_5_gram7_run : box9456_5_gram5_right.bind (run row9456Orientation.signs 30 0x729692767295928572839873758292617261724182312130321085ba76b981962184967491746174b8648764824174b982a6b4968196917686947694) = box9456_5_gram7_run0 :=
  box9456_5_gram7_run0_eq

def box9456_5_gram7 : Tree 12 := .close 30 0x729692767295928572839873758292617261724182312130321085ba76b981962184967491746174b8648764824174b982a6b4968196917686947694
private theorem box9456_5_gram7_checked : box9456_5_gram7.checkToFrom row9456Orientation.signs (fun _ => false) box9456_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box9456_5_gram7_run (by decide +kernel)

def box9456_5_gram5 : Tree 12 := .split 4 0x72b6b2a592a5a265 6 9 (-81362985447602) box9456_5_gram6 box9456_5_gram7
private theorem box9456_5_gram5_checked : box9456_5_gram5.checkToFrom row9456Orientation.signs (fun _ => false) box9456_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box9456_5_gram5_run box9456_5_gram5_left_eq box9456_5_gram5_right_eq box9456_5_gram6_checked box9456_5_gram7_checked

def box9456_5_gram3 : Tree 12 := .split 11 0x87939387967487648793608476b974b9b49686942130 5 6 (66565018421401) box9456_5_gram4 box9456_5_gram5
private theorem box9456_5_gram3_checked : box9456_5_gram3.checkToFrom row9456Orientation.signs (fun _ => false) box9456_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box9456_5_gram3_run box9456_5_gram3_left_eq box9456_5_gram3_right_eq box9456_5_gram4_checked box9456_5_gram5_checked

def box9456_5_gram1 : Tree 12 := .split 24 0x3240431076b9814340314380431040314380431040314380431040314380431040314380431040314380431040314380 6 9 (-112579532586387) box9456_5_gram2 box9456_5_gram3
private theorem box9456_5_gram1_checked : box9456_5_gram1.checkToFrom row9456Orientation.signs (fun _ => false) box9456_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box9456_5_gram1_run box9456_5_gram1_left_eq box9456_5_gram1_right_eq box9456_5_gram2_checked box9456_5_gram3_checked

private def box9456_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_5_gram0_right.bind (run row9456Orientation.signs 26 0xb0944031431040314380431040314380431040314380431040314380431040314380431040314380431040314380b46554624031))).map Grid.toRows)
private def box9456_5_gram8_run0 : Option (Grid 12) := box9456_5_gram8_run0Rows.map Grid.ofRows
private theorem box9456_5_gram8_run0_eq : (box9456_5_gram0_right.bind (run row9456Orientation.signs 26 0xb0944031431040314380431040314380431040314380431040314380431040314380431040314380431040314380b46554624031)) = box9456_5_gram8_run0 := by decide +kernel

private theorem box9456_5_gram8_run : box9456_5_gram0_right.bind (run row9456Orientation.signs 26 0xb0944031431040314380431040314380431040314380431040314380431040314380431040314380431040314380b46554624031) = box9456_5_gram8_run0 :=
  box9456_5_gram8_run0_eq

private def box9456_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_5_gram8_run0 0 0 6 9 (-105658807225256) false).map Grid.toRows)
private def box9456_5_gram8_left : Option (Grid 12) := box9456_5_gram8_leftRows.map Grid.ofRows
private theorem box9456_5_gram8_left_eq : splitChild? row9456Orientation.signs box9456_5_gram8_run0 0 0 6 9 (-105658807225256) false = box9456_5_gram8_left := by decide +kernel

private def box9456_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_5_gram8_run0 0 0 6 9 (-105658807225256) true).map Grid.toRows)
private def box9456_5_gram8_right : Option (Grid 12) := box9456_5_gram8_rightRows.map Grid.ofRows
private theorem box9456_5_gram8_right_eq : splitChild? row9456Orientation.signs box9456_5_gram8_run0 0 0 6 9 (-105658807225256) true = box9456_5_gram8_right := by decide +kernel

private def box9456_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_5_gram8_left.bind (run row9456Orientation.signs 1 0x9065))).map Grid.toRows)
private def box9456_5_gram9_run0 : Option (Grid 12) := box9456_5_gram9_run0Rows.map Grid.ofRows
private theorem box9456_5_gram9_run0_eq : (box9456_5_gram8_left.bind (run row9456Orientation.signs 1 0x9065)) = box9456_5_gram9_run0 := by decide +kernel

private theorem box9456_5_gram9_run : box9456_5_gram8_left.bind (run row9456Orientation.signs 1 0x9065) = box9456_5_gram9_run0 :=
  box9456_5_gram9_run0_eq

def box9456_5_gram9 : Tree 12 := .close 1 0x9065
private theorem box9456_5_gram9_checked : box9456_5_gram9.checkToFrom row9456Orientation.signs (fun _ => false) box9456_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box9456_5_gram9_run (by decide +kernel)

private def box9456_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_5_gram8_right.bind (run row9456Orientation.signs 32 0x50645062548085ba6098809690856084b864865450626052654250425480b85085ba50625042b85085bab89765978793506276b975986597938785a660849674b8648764904176b974b9b49686949164))).map Grid.toRows)
private def box9456_5_gram10_run0 : Option (Grid 12) := box9456_5_gram10_run0Rows.map Grid.ofRows
private theorem box9456_5_gram10_run0_eq : (box9456_5_gram8_right.bind (run row9456Orientation.signs 32 0x50645062548085ba6098809690856084b864865450626052654250425480b85085ba50625042b85085bab89765978793506276b975986597938785a660849674b8648764904176b974b9b49686949164)) = box9456_5_gram10_run0 := by decide +kernel

private def box9456_5_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_5_gram10_run0.bind (run row9456Orientation.signs 8 0x50645062548085ba6098809690856084))).map Grid.toRows)
private def box9456_5_gram10_run32 : Option (Grid 12) := box9456_5_gram10_run32Rows.map Grid.ofRows
private theorem box9456_5_gram10_run32_eq : (box9456_5_gram10_run0.bind (run row9456Orientation.signs 8 0x50645062548085ba6098809690856084)) = box9456_5_gram10_run32 := by decide +kernel

private theorem box9456_5_gram10_run : box9456_5_gram8_right.bind (run row9456Orientation.signs 40 0x50645062548085ba6098809690856084b864865450626052654250425480b85085ba50625042b85085bab89765978793506276b975986597938785a660849674b8648764904176b974b9b49686949164) = box9456_5_gram10_run32 :=
  run_from_eq row9456Orientation.signs 32 8 0x50645062548085ba6098809690856084b864865450626052654250425480b85085ba50625042b85085bab89765978793506276b975986597938785a660849674b8648764904176b974b9b49686949164 box9456_5_gram10_run0_eq (box9456_5_gram10_run32_eq)

def box9456_5_gram10 : Tree 12 := .close 40 0x50645062548085ba6098809690856084b864865450626052654250425480b85085ba50625042b85085bab89765978793506276b975986597938785a660849674b8648764904176b974b9b49686949164
private theorem box9456_5_gram10_checked : box9456_5_gram10.checkToFrom row9456Orientation.signs (fun _ => false) box9456_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box9456_5_gram10_run (by decide +kernel)

def box9456_5_gram8 : Tree 12 := .split 26 0xb0944031431040314380431040314380431040314380431040314380431040314380431040314380431040314380b46554624031 6 9 (-105658807225256) box9456_5_gram9 box9456_5_gram10
private theorem box9456_5_gram8_checked : box9456_5_gram8.checkToFrom row9456Orientation.signs (fun _ => false) box9456_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box9456_5_gram8_run box9456_5_gram8_left_eq box9456_5_gram8_right_eq box9456_5_gram9_checked box9456_5_gram10_checked

def box9456_5_gram0 : Tree 12 := .split 6 0x321072949674908390422140 5 6 (113065928756824) box9456_5_gram1 box9456_5_gram8
private theorem box9456_5_gram0_checked : box9456_5_gram0.checkToFrom row9456Orientation.signs (fun _ => false) box9456_5_start = true :=
  Tree.checkToFrom_split_eq box9456_5_gram0_run box9456_5_gram0_left_eq box9456_5_gram0_right_eq box9456_5_gram1_checked box9456_5_gram8_checked

def box9456_5 : CoherenceTree 12 := .box box9456_5_gram0

theorem box9456_5_checked : box9456_5.withAngles row9456Pattern row9456Orientation.signs row9456Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9456Pattern) (s := row9456Orientation.signs) (cuts := row9456Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box9456_5_gram0)
    box9456_5_start_eq box9456_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
