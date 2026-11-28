module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12109 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12109_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12109Pattern row12109Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box12109_5_start : Option (Grid 12) := box12109_5_startRows.map Grid.ofRows
private theorem box12109_5_start_eq : (some (angleStart row12109Pattern row12109Cuts (205635062673177, 206004498580110))) = box12109_5_start := by decide +kernel

private def box12109_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_5_start.bind (run row12109Orientation.signs 3 0x321075b89174))).map Grid.toRows)
private def box12109_5_gram0_run0 : Option (Grid 12) := box12109_5_gram0_run0Rows.map Grid.ofRows
private theorem box12109_5_gram0_run0_eq : (box12109_5_start.bind (run row12109Orientation.signs 3 0x321075b89174)) = box12109_5_gram0_run0 := by decide +kernel

private theorem box12109_5_gram0_run : box12109_5_start.bind (run row12109Orientation.signs 3 0x321075b89174) = box12109_5_gram0_run0 :=
  box12109_5_gram0_run0_eq

private def box12109_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_5_gram0_run0 0 0 2 8 (-112494026408898) false).map Grid.toRows)
private def box12109_5_gram0_left : Option (Grid 12) := box12109_5_gram0_leftRows.map Grid.ofRows
private theorem box12109_5_gram0_left_eq : splitChild? row12109Orientation.signs box12109_5_gram0_run0 0 0 2 8 (-112494026408898) false = box12109_5_gram0_left := by decide +kernel

private def box12109_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_5_gram0_run0 0 0 2 8 (-112494026408898) true).map Grid.toRows)
private def box12109_5_gram0_right : Option (Grid 12) := box12109_5_gram0_rightRows.map Grid.ofRows
private theorem box12109_5_gram0_right_eq : splitChild? row12109Orientation.signs box12109_5_gram0_run0 0 0 2 8 (-112494026408898) true = box12109_5_gram0_right := by decide +kernel

private def box12109_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_5_gram0_left.bind (run row12109Orientation.signs 3 0x72b6b2853280))).map Grid.toRows)
private def box12109_5_gram1_run0 : Option (Grid 12) := box12109_5_gram1_run0Rows.map Grid.ofRows
private theorem box12109_5_gram1_run0_eq : (box12109_5_gram0_left.bind (run row12109Orientation.signs 3 0x72b6b2853280)) = box12109_5_gram1_run0 := by decide +kernel

private theorem box12109_5_gram1_run : box12109_5_gram0_left.bind (run row12109Orientation.signs 3 0x72b6b2853280) = box12109_5_gram1_run0 :=
  box12109_5_gram1_run0_eq

private def box12109_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_5_gram1_run0 0 0 2 3 (77946171322582) false).map Grid.toRows)
private def box12109_5_gram1_left : Option (Grid 12) := box12109_5_gram1_leftRows.map Grid.ofRows
private theorem box12109_5_gram1_left_eq : splitChild? row12109Orientation.signs box12109_5_gram1_run0 0 0 2 3 (77946171322582) false = box12109_5_gram1_left := by decide +kernel

private def box12109_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_5_gram1_run0 0 0 2 3 (77946171322582) true).map Grid.toRows)
private def box12109_5_gram1_right : Option (Grid 12) := box12109_5_gram1_rightRows.map Grid.ofRows
private theorem box12109_5_gram1_right_eq : splitChild? row12109Orientation.signs box12109_5_gram1_run0 0 0 2 3 (77946171322582) true = box12109_5_gram1_right := by decide +kernel

private def box12109_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_5_gram1_left.bind (run row12109Orientation.signs 2 0x7283a253))).map Grid.toRows)
private def box12109_5_gram2_run0 : Option (Grid 12) := box12109_5_gram2_run0Rows.map Grid.ofRows
private theorem box12109_5_gram2_run0_eq : (box12109_5_gram1_left.bind (run row12109Orientation.signs 2 0x7283a253)) = box12109_5_gram2_run0 := by decide +kernel

private theorem box12109_5_gram2_run : box12109_5_gram1_left.bind (run row12109Orientation.signs 2 0x7283a253) = box12109_5_gram2_run0 :=
  box12109_5_gram2_run0_eq

private def box12109_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_5_gram2_run0 0 0 2 8 (-159249262494504) false).map Grid.toRows)
private def box12109_5_gram2_left : Option (Grid 12) := box12109_5_gram2_leftRows.map Grid.ofRows
private theorem box12109_5_gram2_left_eq : splitChild? row12109Orientation.signs box12109_5_gram2_run0 0 0 2 8 (-159249262494504) false = box12109_5_gram2_left := by decide +kernel

private def box12109_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_5_gram2_run0 0 0 2 8 (-159249262494504) true).map Grid.toRows)
private def box12109_5_gram2_right : Option (Grid 12) := box12109_5_gram2_rightRows.map Grid.ofRows
private theorem box12109_5_gram2_right_eq : splitChild? row12109Orientation.signs box12109_5_gram2_run0 0 0 2 8 (-159249262494504) true = box12109_5_gram2_right := by decide +kernel

private theorem box12109_5_gram3_run : box12109_5_gram2_left.bind (run row12109Orientation.signs 0 0x0) = box12109_5_gram2_left :=
  run_from_zero row12109Orientation.signs 0 box12109_5_gram2_left

private def box12109_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_5_gram2_left 0 0 2 3 (48211321318112) false).map Grid.toRows)
private def box12109_5_gram3_left : Option (Grid 12) := box12109_5_gram3_leftRows.map Grid.ofRows
private theorem box12109_5_gram3_left_eq : splitChild? row12109Orientation.signs box12109_5_gram2_left 0 0 2 3 (48211321318112) false = box12109_5_gram3_left := by decide +kernel

private def box12109_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_5_gram2_left 0 0 2 3 (48211321318112) true).map Grid.toRows)
private def box12109_5_gram3_right : Option (Grid 12) := box12109_5_gram3_rightRows.map Grid.ofRows
private theorem box12109_5_gram3_right_eq : splitChild? row12109Orientation.signs box12109_5_gram2_left 0 0 2 3 (48211321318112) true = box12109_5_gram3_right := by decide +kernel

private def box12109_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_5_gram3_left.bind (run row12109Orientation.signs 5 0xb296b962927172832130))).map Grid.toRows)
private def box12109_5_gram4_run0 : Option (Grid 12) := box12109_5_gram4_run0Rows.map Grid.ofRows
private theorem box12109_5_gram4_run0_eq : (box12109_5_gram3_left.bind (run row12109Orientation.signs 5 0xb296b962927172832130)) = box12109_5_gram4_run0 := by decide +kernel

private theorem box12109_5_gram4_run : box12109_5_gram3_left.bind (run row12109Orientation.signs 5 0xb296b962927172832130) = box12109_5_gram4_run0 :=
  box12109_5_gram4_run0_eq

private def box12109_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_5_gram4_run0 0 0 2 8 (-182626880537307) false).map Grid.toRows)
private def box12109_5_gram4_left : Option (Grid 12) := box12109_5_gram4_leftRows.map Grid.ofRows
private theorem box12109_5_gram4_left_eq : splitChild? row12109Orientation.signs box12109_5_gram4_run0 0 0 2 8 (-182626880537307) false = box12109_5_gram4_left := by decide +kernel

private def box12109_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_5_gram4_run0 0 0 2 8 (-182626880537307) true).map Grid.toRows)
private def box12109_5_gram4_right : Option (Grid 12) := box12109_5_gram4_rightRows.map Grid.ofRows
private theorem box12109_5_gram4_right_eq : splitChild? row12109Orientation.signs box12109_5_gram4_run0 0 0 2 8 (-182626880537307) true = box12109_5_gram4_right := by decide +kernel

private def box12109_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_5_gram4_left.bind (run row12109Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12109_5_gram5_run0 : Option (Grid 12) := box12109_5_gram5_run0Rows.map Grid.ofRows
private theorem box12109_5_gram5_run0_eq : (box12109_5_gram4_left.bind (run row12109Orientation.signs 1 0x8120)) = box12109_5_gram5_run0 := by decide +kernel

private theorem box12109_5_gram5_run : box12109_5_gram4_left.bind (run row12109Orientation.signs 1 0x8120) = box12109_5_gram5_run0 :=
  box12109_5_gram5_run0_eq

def box12109_5_gram5 : Tree 12 := .close 1 0x8120
private theorem box12109_5_gram5_checked : box12109_5_gram5.checkToFrom row12109Orientation.signs (fun _ => false) box12109_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box12109_5_gram5_run (by decide +kernel)

private def box12109_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_5_gram4_right.bind (run row12109Orientation.signs 10 0xa194a132a9b7a2539172b962927192b672b6b285))).map Grid.toRows)
private def box12109_5_gram6_run0 : Option (Grid 12) := box12109_5_gram6_run0Rows.map Grid.ofRows
private theorem box12109_5_gram6_run0_eq : (box12109_5_gram4_right.bind (run row12109Orientation.signs 10 0xa194a132a9b7a2539172b962927192b672b6b285)) = box12109_5_gram6_run0 := by decide +kernel

private theorem box12109_5_gram6_run : box12109_5_gram4_right.bind (run row12109Orientation.signs 10 0xa194a132a9b7a2539172b962927192b672b6b285) = box12109_5_gram6_run0 :=
  box12109_5_gram6_run0_eq

def box12109_5_gram6 : Tree 12 := .close 10 0xa194a132a9b7a2539172b962927192b672b6b285
private theorem box12109_5_gram6_checked : box12109_5_gram6.checkToFrom row12109Orientation.signs (fun _ => false) box12109_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box12109_5_gram6_run (by decide +kernel)

def box12109_5_gram4 : Tree 12 := .split 5 0xb296b962927172832130 2 8 (-182626880537307) box12109_5_gram5 box12109_5_gram6
private theorem box12109_5_gram4_checked : box12109_5_gram4.checkToFrom row12109Orientation.signs (fun _ => false) box12109_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box12109_5_gram4_run box12109_5_gram4_left_eq box12109_5_gram4_right_eq box12109_5_gram5_checked box12109_5_gram6_checked

private def box12109_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_5_gram3_right.bind (run row12109Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12109_5_gram7_run0 : Option (Grid 12) := box12109_5_gram7_run0Rows.map Grid.ofRows
private theorem box12109_5_gram7_run0_eq : (box12109_5_gram3_right.bind (run row12109Orientation.signs 1 0x8032)) = box12109_5_gram7_run0 := by decide +kernel

private theorem box12109_5_gram7_run : box12109_5_gram3_right.bind (run row12109Orientation.signs 1 0x8032) = box12109_5_gram7_run0 :=
  box12109_5_gram7_run0_eq

def box12109_5_gram7 : Tree 12 := .close 1 0x8032
private theorem box12109_5_gram7_checked : box12109_5_gram7.checkToFrom row12109Orientation.signs (fun _ => false) box12109_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box12109_5_gram7_run (by decide +kernel)

def box12109_5_gram3 : Tree 12 := .split 0 0x0 2 3 (48211321318112) box12109_5_gram4 box12109_5_gram7
private theorem box12109_5_gram3_checked : box12109_5_gram3.checkToFrom row12109Orientation.signs (fun _ => false) box12109_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box12109_5_gram3_run box12109_5_gram3_left_eq box12109_5_gram3_right_eq box12109_5_gram4_checked box12109_5_gram7_checked

private def box12109_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_5_gram2_right.bind (run row12109Orientation.signs 2 0x92b6b285))).map Grid.toRows)
private def box12109_5_gram8_run0 : Option (Grid 12) := box12109_5_gram8_run0Rows.map Grid.ofRows
private theorem box12109_5_gram8_run0_eq : (box12109_5_gram2_right.bind (run row12109Orientation.signs 2 0x92b6b285)) = box12109_5_gram8_run0 := by decide +kernel

private theorem box12109_5_gram8_run : box12109_5_gram2_right.bind (run row12109Orientation.signs 2 0x92b6b285) = box12109_5_gram8_run0 :=
  box12109_5_gram8_run0_eq

private def box12109_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_5_gram8_run0 0 0 2 3 (48464862780134) false).map Grid.toRows)
private def box12109_5_gram8_left : Option (Grid 12) := box12109_5_gram8_leftRows.map Grid.ofRows
private theorem box12109_5_gram8_left_eq : splitChild? row12109Orientation.signs box12109_5_gram8_run0 0 0 2 3 (48464862780134) false = box12109_5_gram8_left := by decide +kernel

private def box12109_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_5_gram8_run0 0 0 2 3 (48464862780134) true).map Grid.toRows)
private def box12109_5_gram8_right : Option (Grid 12) := box12109_5_gram8_rightRows.map Grid.ofRows
private theorem box12109_5_gram8_right_eq : splitChild? row12109Orientation.signs box12109_5_gram8_run0 0 0 2 3 (48464862780134) true = box12109_5_gram8_right := by decide +kernel

private def box12109_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_5_gram8_left.bind (run row12109Orientation.signs 8 0xa897a9b7b962b29692717283a2532130))).map Grid.toRows)
private def box12109_5_gram9_run0 : Option (Grid 12) := box12109_5_gram9_run0Rows.map Grid.ofRows
private theorem box12109_5_gram9_run0_eq : (box12109_5_gram8_left.bind (run row12109Orientation.signs 8 0xa897a9b7b962b29692717283a2532130)) = box12109_5_gram9_run0 := by decide +kernel

private theorem box12109_5_gram9_run : box12109_5_gram8_left.bind (run row12109Orientation.signs 8 0xa897a9b7b962b29692717283a2532130) = box12109_5_gram9_run0 :=
  box12109_5_gram9_run0_eq

private def box12109_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_5_gram9_run0 0 0 2 8 (-135871644451701) false).map Grid.toRows)
private def box12109_5_gram9_left : Option (Grid 12) := box12109_5_gram9_leftRows.map Grid.ofRows
private theorem box12109_5_gram9_left_eq : splitChild? row12109Orientation.signs box12109_5_gram9_run0 0 0 2 8 (-135871644451701) false = box12109_5_gram9_left := by decide +kernel

private def box12109_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_5_gram9_run0 0 0 2 8 (-135871644451701) true).map Grid.toRows)
private def box12109_5_gram9_right : Option (Grid 12) := box12109_5_gram9_rightRows.map Grid.ofRows
private theorem box12109_5_gram9_right_eq : splitChild? row12109Orientation.signs box12109_5_gram9_run0 0 0 2 8 (-135871644451701) true = box12109_5_gram9_right := by decide +kernel

private def box12109_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_5_gram9_left.bind (run row12109Orientation.signs 20 0x72b17291b120b197b296b1a4a194b4a2b0829172b962a132927142714297219792b672b6b2857283))).map Grid.toRows)
private def box12109_5_gram10_run0 : Option (Grid 12) := box12109_5_gram10_run0Rows.map Grid.ofRows
private theorem box12109_5_gram10_run0_eq : (box12109_5_gram9_left.bind (run row12109Orientation.signs 20 0x72b17291b120b197b296b1a4a194b4a2b0829172b962a132927142714297219792b672b6b2857283)) = box12109_5_gram10_run0 := by decide +kernel

private theorem box12109_5_gram10_run : box12109_5_gram9_left.bind (run row12109Orientation.signs 20 0x72b17291b120b197b296b1a4a194b4a2b0829172b962a132927142714297219792b672b6b2857283) = box12109_5_gram10_run0 :=
  box12109_5_gram10_run0_eq

def box12109_5_gram10 : Tree 12 := .close 20 0x72b17291b120b197b296b1a4a194b4a2b0829172b962a132927142714297219792b672b6b2857283
private theorem box12109_5_gram10_checked : box12109_5_gram10.checkToFrom row12109Orientation.signs (fun _ => false) box12109_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box12109_5_gram10_run (by decide +kernel)

private def box12109_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_5_gram9_right.bind (run row12109Orientation.signs 32 0xa194a1747192917271427432729192714271724143214310a9b7219742969285728591a464829172b9626452a13292714271402175b995b8a9b7b8a784a742972197a387b296b285a2859285728591a4917474a2b962a832a1329271427175b995b8b8a7a89742972197b285a2859285728591a46582a13275b995b87598a9b7b8a7a387b962a83292b6b285a28595b8b8a742a7a387728386929582a832))).map Grid.toRows)
private def box12109_5_gram11_run0 : Option (Grid 12) := box12109_5_gram11_run0Rows.map Grid.ofRows
private theorem box12109_5_gram11_run0_eq : (box12109_5_gram9_right.bind (run row12109Orientation.signs 32 0xa194a1747192917271427432729192714271724143214310a9b7219742969285728591a464829172b9626452a13292714271402175b995b8a9b7b8a784a742972197a387b296b285a2859285728591a4917474a2b962a832a1329271427175b995b8b8a7a89742972197b285a2859285728591a46582a13275b995b87598a9b7b8a7a387b962a83292b6b285a28595b8b8a742a7a387728386929582a832)) = box12109_5_gram11_run0 := by decide +kernel

private def box12109_5_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_5_gram11_run0.bind (run row12109Orientation.signs 32 0xa194a1747192917271427432729192714271724143214310a9b7219742969285728591a464829172b9626452a13292714271402175b995b8a9b7b8a784a742972197a387b296b285a2859285728591a4917474a2b962a832a13292714271))).map Grid.toRows)
private def box12109_5_gram11_run32 : Option (Grid 12) := box12109_5_gram11_run32Rows.map Grid.ofRows
private theorem box12109_5_gram11_run32_eq : (box12109_5_gram11_run0.bind (run row12109Orientation.signs 32 0xa194a1747192917271427432729192714271724143214310a9b7219742969285728591a464829172b9626452a13292714271402175b995b8a9b7b8a784a742972197a387b296b285a2859285728591a4917474a2b962a832a13292714271)) = box12109_5_gram11_run32 := by decide +kernel

private def box12109_5_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_5_gram11_run32.bind (run row12109Orientation.signs 15 0xa194a1747192917271427432729192714271724143214310a9b721974296))).map Grid.toRows)
private def box12109_5_gram11_run64 : Option (Grid 12) := box12109_5_gram11_run64Rows.map Grid.ofRows
private theorem box12109_5_gram11_run64_eq : (box12109_5_gram11_run32.bind (run row12109Orientation.signs 15 0xa194a1747192917271427432729192714271724143214310a9b721974296)) = box12109_5_gram11_run64 := by decide +kernel

private theorem box12109_5_gram11_run : box12109_5_gram9_right.bind (run row12109Orientation.signs 79 0xa194a1747192917271427432729192714271724143214310a9b7219742969285728591a464829172b9626452a13292714271402175b995b8a9b7b8a784a742972197a387b296b285a2859285728591a4917474a2b962a832a1329271427175b995b8b8a7a89742972197b285a2859285728591a46582a13275b995b87598a9b7b8a7a387b962a83292b6b285a28595b8b8a742a7a387728386929582a832) = box12109_5_gram11_run64 :=
  run_from_eq row12109Orientation.signs 32 47 0xa194a1747192917271427432729192714271724143214310a9b7219742969285728591a464829172b9626452a13292714271402175b995b8a9b7b8a784a742972197a387b296b285a2859285728591a4917474a2b962a832a1329271427175b995b8b8a7a89742972197b285a2859285728591a46582a13275b995b87598a9b7b8a7a387b962a83292b6b285a28595b8b8a742a7a387728386929582a832 box12109_5_gram11_run0_eq (run_from_eq row12109Orientation.signs 32 15 0xa194a1747192917271427432729192714271724143214310a9b7219742969285728591a464829172b9626452a13292714271402175b995b8a9b7b8a784a742972197a387b296b285a2859285728591a4917474a2b962a832a13292714271 box12109_5_gram11_run32_eq (box12109_5_gram11_run64_eq))

def box12109_5_gram11 : Tree 12 := .close 79 0xa194a1747192917271427432729192714271724143214310a9b7219742969285728591a464829172b9626452a13292714271402175b995b8a9b7b8a784a742972197a387b296b285a2859285728591a4917474a2b962a832a1329271427175b995b8b8a7a89742972197b285a2859285728591a46582a13275b995b87598a9b7b8a7a387b962a83292b6b285a28595b8b8a742a7a387728386929582a832
private theorem box12109_5_gram11_checked : box12109_5_gram11.checkToFrom row12109Orientation.signs (fun _ => false) box12109_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box12109_5_gram11_run (by decide +kernel)

def box12109_5_gram9 : Tree 12 := .split 8 0xa897a9b7b962b29692717283a2532130 2 8 (-135871644451701) box12109_5_gram10 box12109_5_gram11
private theorem box12109_5_gram9_checked : box12109_5_gram9.checkToFrom row12109Orientation.signs (fun _ => false) box12109_5_gram8_left = true :=
  Tree.checkToFrom_split_eq box12109_5_gram9_run box12109_5_gram9_left_eq box12109_5_gram9_right_eq box12109_5_gram10_checked box12109_5_gram11_checked

private def box12109_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_5_gram8_right.bind (run row12109Orientation.signs 14 0x91a8a9b7b9a7a9878192a8729172b962a132813272919271a9212130))).map Grid.toRows)
private def box12109_5_gram12_run0 : Option (Grid 12) := box12109_5_gram12_run0Rows.map Grid.ofRows
private theorem box12109_5_gram12_run0_eq : (box12109_5_gram8_right.bind (run row12109Orientation.signs 14 0x91a8a9b7b9a7a9878192a8729172b962a132813272919271a9212130)) = box12109_5_gram12_run0 := by decide +kernel

private theorem box12109_5_gram12_run : box12109_5_gram8_right.bind (run row12109Orientation.signs 14 0x91a8a9b7b9a7a9878192a8729172b962a132813272919271a9212130) = box12109_5_gram12_run0 :=
  box12109_5_gram12_run0_eq

def box12109_5_gram12 : Tree 12 := .close 14 0x91a8a9b7b9a7a9878192a8729172b962a132813272919271a9212130
private theorem box12109_5_gram12_checked : box12109_5_gram12.checkToFrom row12109Orientation.signs (fun _ => false) box12109_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box12109_5_gram12_run (by decide +kernel)

def box12109_5_gram8 : Tree 12 := .split 2 0x92b6b285 2 3 (48464862780134) box12109_5_gram9 box12109_5_gram12
private theorem box12109_5_gram8_checked : box12109_5_gram8.checkToFrom row12109Orientation.signs (fun _ => false) box12109_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box12109_5_gram8_run box12109_5_gram8_left_eq box12109_5_gram8_right_eq box12109_5_gram9_checked box12109_5_gram12_checked

def box12109_5_gram2 : Tree 12 := .split 2 0x7283a253 2 8 (-159249262494504) box12109_5_gram3 box12109_5_gram8
private theorem box12109_5_gram2_checked : box12109_5_gram2.checkToFrom row12109Orientation.signs (fun _ => false) box12109_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box12109_5_gram2_run box12109_5_gram2_left_eq box12109_5_gram2_right_eq box12109_5_gram3_checked box12109_5_gram8_checked

private def box12109_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_5_gram1_right.bind (run row12109Orientation.signs 9 0x3210219792b6b28572838273729172302130))).map Grid.toRows)
private def box12109_5_gram13_run0 : Option (Grid 12) := box12109_5_gram13_run0Rows.map Grid.ofRows
private theorem box12109_5_gram13_run0_eq : (box12109_5_gram1_right.bind (run row12109Orientation.signs 9 0x3210219792b6b28572838273729172302130)) = box12109_5_gram13_run0 := by decide +kernel

private theorem box12109_5_gram13_run : box12109_5_gram1_right.bind (run row12109Orientation.signs 9 0x3210219792b6b28572838273729172302130) = box12109_5_gram13_run0 :=
  box12109_5_gram13_run0_eq

def box12109_5_gram13 : Tree 12 := .close 9 0x3210219792b6b28572838273729172302130
private theorem box12109_5_gram13_checked : box12109_5_gram13.checkToFrom row12109Orientation.signs (fun _ => false) box12109_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box12109_5_gram13_run (by decide +kernel)

def box12109_5_gram1 : Tree 12 := .split 3 0x72b6b2853280 2 3 (77946171322582) box12109_5_gram2 box12109_5_gram13
private theorem box12109_5_gram1_checked : box12109_5_gram1.checkToFrom row12109Orientation.signs (fun _ => false) box12109_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box12109_5_gram1_run box12109_5_gram1_left_eq box12109_5_gram1_right_eq box12109_5_gram2_checked box12109_5_gram13_checked

private theorem box12109_5_gram14_run : box12109_5_gram0_right.bind (run row12109Orientation.signs 0 0x0) = box12109_5_gram0_right :=
  run_from_zero row12109Orientation.signs 0 box12109_5_gram0_right

private def box12109_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_5_gram0_right 0 0 2 3 (85077629732278) false).map Grid.toRows)
private def box12109_5_gram14_left : Option (Grid 12) := box12109_5_gram14_leftRows.map Grid.ofRows
private theorem box12109_5_gram14_left_eq : splitChild? row12109Orientation.signs box12109_5_gram0_right 0 0 2 3 (85077629732278) false = box12109_5_gram14_left := by decide +kernel

private def box12109_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_5_gram0_right 0 0 2 3 (85077629732278) true).map Grid.toRows)
private def box12109_5_gram14_right : Option (Grid 12) := box12109_5_gram14_rightRows.map Grid.ofRows
private theorem box12109_5_gram14_right_eq : splitChild? row12109Orientation.signs box12109_5_gram0_right 0 0 2 3 (85077629732278) true = box12109_5_gram14_right := by decide +kernel

private def box12109_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_5_gram14_left.bind (run row12109Orientation.signs 1 0x72a3))).map Grid.toRows)
private def box12109_5_gram15_run0 : Option (Grid 12) := box12109_5_gram15_run0Rows.map Grid.ofRows
private theorem box12109_5_gram15_run0_eq : (box12109_5_gram14_left.bind (run row12109Orientation.signs 1 0x72a3)) = box12109_5_gram15_run0 := by decide +kernel

private theorem box12109_5_gram15_run : box12109_5_gram14_left.bind (run row12109Orientation.signs 1 0x72a3) = box12109_5_gram15_run0 :=
  box12109_5_gram15_run0_eq

private def box12109_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_5_gram15_run0 0 0 2 8 (-65738790323292) false).map Grid.toRows)
private def box12109_5_gram15_left : Option (Grid 12) := box12109_5_gram15_leftRows.map Grid.ofRows
private theorem box12109_5_gram15_left_eq : splitChild? row12109Orientation.signs box12109_5_gram15_run0 0 0 2 8 (-65738790323292) false = box12109_5_gram15_left := by decide +kernel

private def box12109_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_5_gram15_run0 0 0 2 8 (-65738790323292) true).map Grid.toRows)
private def box12109_5_gram15_right : Option (Grid 12) := box12109_5_gram15_rightRows.map Grid.ofRows
private theorem box12109_5_gram15_right_eq : splitChild? row12109Orientation.signs box12109_5_gram15_run0 0 0 2 8 (-65738790323292) true = box12109_5_gram15_right := by decide +kernel

private def box12109_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_5_gram15_left.bind (run row12109Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12109_5_gram16_run0 : Option (Grid 12) := box12109_5_gram16_run0Rows.map Grid.ofRows
private theorem box12109_5_gram16_run0_eq : (box12109_5_gram15_left.bind (run row12109Orientation.signs 1 0x7285)) = box12109_5_gram16_run0 := by decide +kernel

private theorem box12109_5_gram16_run : box12109_5_gram15_left.bind (run row12109Orientation.signs 1 0x7285) = box12109_5_gram16_run0 :=
  box12109_5_gram16_run0_eq

private def box12109_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_5_gram16_run0 0 0 2 3 (52030591984982) false).map Grid.toRows)
private def box12109_5_gram16_left : Option (Grid 12) := box12109_5_gram16_leftRows.map Grid.ofRows
private theorem box12109_5_gram16_left_eq : splitChild? row12109Orientation.signs box12109_5_gram16_run0 0 0 2 3 (52030591984982) false = box12109_5_gram16_left := by decide +kernel

private def box12109_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_5_gram16_run0 0 0 2 3 (52030591984982) true).map Grid.toRows)
private def box12109_5_gram16_right : Option (Grid 12) := box12109_5_gram16_rightRows.map Grid.ofRows
private theorem box12109_5_gram16_right_eq : splitChild? row12109Orientation.signs box12109_5_gram16_run0 0 0 2 3 (52030591984982) true = box12109_5_gram16_right := by decide +kernel

private def box12109_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_5_gram16_left.bind (run row12109Orientation.signs 8 0x9271a387b28572a3a8327283a2532130))).map Grid.toRows)
private def box12109_5_gram17_run0 : Option (Grid 12) := box12109_5_gram17_run0Rows.map Grid.ofRows
private theorem box12109_5_gram17_run0_eq : (box12109_5_gram16_left.bind (run row12109Orientation.signs 8 0x9271a387b28572a3a8327283a2532130)) = box12109_5_gram17_run0 := by decide +kernel

private theorem box12109_5_gram17_run : box12109_5_gram16_left.bind (run row12109Orientation.signs 8 0x9271a387b28572a3a8327283a2532130) = box12109_5_gram17_run0 :=
  box12109_5_gram17_run0_eq

private def box12109_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_5_gram17_run0 0 0 2 8 (-89116408366095) false).map Grid.toRows)
private def box12109_5_gram17_left : Option (Grid 12) := box12109_5_gram17_leftRows.map Grid.ofRows
private theorem box12109_5_gram17_left_eq : splitChild? row12109Orientation.signs box12109_5_gram17_run0 0 0 2 8 (-89116408366095) false = box12109_5_gram17_left := by decide +kernel

private def box12109_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_5_gram17_run0 0 0 2 8 (-89116408366095) true).map Grid.toRows)
private def box12109_5_gram17_right : Option (Grid 12) := box12109_5_gram17_rightRows.map Grid.ofRows
private theorem box12109_5_gram17_right_eq : splitChild? row12109Orientation.signs box12109_5_gram17_run0 0 0 2 8 (-89116408366095) true = box12109_5_gram17_right := by decide +kernel

private def box12109_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_5_gram17_left.bind (run row12109Orientation.signs 17 0x31203298219792b6928393a2b982a982a83292b6b296b285a285b9a7b8a7a982a832))).map Grid.toRows)
private def box12109_5_gram18_run0 : Option (Grid 12) := box12109_5_gram18_run0Rows.map Grid.ofRows
private theorem box12109_5_gram18_run0_eq : (box12109_5_gram17_left.bind (run row12109Orientation.signs 17 0x31203298219792b6928393a2b982a982a83292b6b296b285a285b9a7b8a7a982a832)) = box12109_5_gram18_run0 := by decide +kernel

private theorem box12109_5_gram18_run : box12109_5_gram17_left.bind (run row12109Orientation.signs 17 0x31203298219792b6928393a2b982a982a83292b6b296b285a285b9a7b8a7a982a832) = box12109_5_gram18_run0 :=
  box12109_5_gram18_run0_eq

def box12109_5_gram18 : Tree 12 := .close 17 0x31203298219792b6928393a2b982a982a83292b6b296b285a285b9a7b8a7a982a832
private theorem box12109_5_gram18_checked : box12109_5_gram18.checkToFrom row12109Orientation.signs (fun _ => false) box12109_5_gram17_left = true :=
  Tree.checkToFrom_close_eq box12109_5_gram18_run (by decide +kernel)

private def box12109_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_5_gram17_right.bind (run row12109Orientation.signs 7 0xb296b283b372b9a77283a982a832))).map Grid.toRows)
private def box12109_5_gram19_run0 : Option (Grid 12) := box12109_5_gram19_run0Rows.map Grid.ofRows
private theorem box12109_5_gram19_run0_eq : (box12109_5_gram17_right.bind (run row12109Orientation.signs 7 0xb296b283b372b9a77283a982a832)) = box12109_5_gram19_run0 := by decide +kernel

private theorem box12109_5_gram19_run : box12109_5_gram17_right.bind (run row12109Orientation.signs 7 0xb296b283b372b9a77283a982a832) = box12109_5_gram19_run0 :=
  box12109_5_gram19_run0_eq

def box12109_5_gram19 : Tree 12 := .close 7 0xb296b283b372b9a77283a982a832
private theorem box12109_5_gram19_checked : box12109_5_gram19.checkToFrom row12109Orientation.signs (fun _ => false) box12109_5_gram17_right = true :=
  Tree.checkToFrom_close_eq box12109_5_gram19_run (by decide +kernel)

def box12109_5_gram17 : Tree 12 := .split 8 0x9271a387b28572a3a8327283a2532130 2 8 (-89116408366095) box12109_5_gram18 box12109_5_gram19
private theorem box12109_5_gram17_checked : box12109_5_gram17.checkToFrom row12109Orientation.signs (fun _ => false) box12109_5_gram16_left = true :=
  Tree.checkToFrom_split_eq box12109_5_gram17_run box12109_5_gram17_left_eq box12109_5_gram17_right_eq box12109_5_gram18_checked box12109_5_gram19_checked

private def box12109_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_5_gram16_right.bind (run row12109Orientation.signs 3 0x927172832130))).map Grid.toRows)
private def box12109_5_gram20_run0 : Option (Grid 12) := box12109_5_gram20_run0Rows.map Grid.ofRows
private theorem box12109_5_gram20_run0_eq : (box12109_5_gram16_right.bind (run row12109Orientation.signs 3 0x927172832130)) = box12109_5_gram20_run0 := by decide +kernel

private theorem box12109_5_gram20_run : box12109_5_gram16_right.bind (run row12109Orientation.signs 3 0x927172832130) = box12109_5_gram20_run0 :=
  box12109_5_gram20_run0_eq

private def box12109_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_5_gram20_run0 0 0 2 8 (-89116408366095) false).map Grid.toRows)
private def box12109_5_gram20_left : Option (Grid 12) := box12109_5_gram20_leftRows.map Grid.ofRows
private theorem box12109_5_gram20_left_eq : splitChild? row12109Orientation.signs box12109_5_gram20_run0 0 0 2 8 (-89116408366095) false = box12109_5_gram20_left := by decide +kernel

private def box12109_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_5_gram20_run0 0 0 2 8 (-89116408366095) true).map Grid.toRows)
private def box12109_5_gram20_right : Option (Grid 12) := box12109_5_gram20_rightRows.map Grid.ofRows
private theorem box12109_5_gram20_right_eq : splitChild? row12109Orientation.signs box12109_5_gram20_run0 0 0 2 8 (-89116408366095) true = box12109_5_gram20_right := by decide +kernel

private def box12109_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_5_gram20_left.bind (run row12109Orientation.signs 6 0x92b6b98595829271b2857283))).map Grid.toRows)
private def box12109_5_gram21_run0 : Option (Grid 12) := box12109_5_gram21_run0Rows.map Grid.ofRows
private theorem box12109_5_gram21_run0_eq : (box12109_5_gram20_left.bind (run row12109Orientation.signs 6 0x92b6b98595829271b2857283)) = box12109_5_gram21_run0 := by decide +kernel

private theorem box12109_5_gram21_run : box12109_5_gram20_left.bind (run row12109Orientation.signs 6 0x92b6b98595829271b2857283) = box12109_5_gram21_run0 :=
  box12109_5_gram21_run0_eq

def box12109_5_gram21 : Tree 12 := .close 6 0x92b6b98595829271b2857283
private theorem box12109_5_gram21_checked : box12109_5_gram21.checkToFrom row12109Orientation.signs (fun _ => false) box12109_5_gram20_left = true :=
  Tree.checkToFrom_close_eq box12109_5_gram21_run (by decide +kernel)

private def box12109_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_5_gram20_right.bind (run row12109Orientation.signs 9 0x4271724172b842a74297b296b98572839582))).map Grid.toRows)
private def box12109_5_gram22_run0 : Option (Grid 12) := box12109_5_gram22_run0Rows.map Grid.ofRows
private theorem box12109_5_gram22_run0_eq : (box12109_5_gram20_right.bind (run row12109Orientation.signs 9 0x4271724172b842a74297b296b98572839582)) = box12109_5_gram22_run0 := by decide +kernel

private theorem box12109_5_gram22_run : box12109_5_gram20_right.bind (run row12109Orientation.signs 9 0x4271724172b842a74297b296b98572839582) = box12109_5_gram22_run0 :=
  box12109_5_gram22_run0_eq

def box12109_5_gram22 : Tree 12 := .close 9 0x4271724172b842a74297b296b98572839582
private theorem box12109_5_gram22_checked : box12109_5_gram22.checkToFrom row12109Orientation.signs (fun _ => false) box12109_5_gram20_right = true :=
  Tree.checkToFrom_close_eq box12109_5_gram22_run (by decide +kernel)

def box12109_5_gram20 : Tree 12 := .split 3 0x927172832130 2 8 (-89116408366095) box12109_5_gram21 box12109_5_gram22
private theorem box12109_5_gram20_checked : box12109_5_gram20.checkToFrom row12109Orientation.signs (fun _ => false) box12109_5_gram16_right = true :=
  Tree.checkToFrom_split_eq box12109_5_gram20_run box12109_5_gram20_left_eq box12109_5_gram20_right_eq box12109_5_gram21_checked box12109_5_gram22_checked

def box12109_5_gram16 : Tree 12 := .split 1 0x7285 2 3 (52030591984982) box12109_5_gram17 box12109_5_gram20
private theorem box12109_5_gram16_checked : box12109_5_gram16.checkToFrom row12109Orientation.signs (fun _ => false) box12109_5_gram15_left = true :=
  Tree.checkToFrom_split_eq box12109_5_gram16_run box12109_5_gram16_left_eq box12109_5_gram16_right_eq box12109_5_gram17_checked box12109_5_gram20_checked

private def box12109_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_5_gram15_right.bind (run row12109Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12109_5_gram23_run0 : Option (Grid 12) := box12109_5_gram23_run0Rows.map Grid.ofRows
private theorem box12109_5_gram23_run0_eq : (box12109_5_gram15_right.bind (run row12109Orientation.signs 1 0x7285)) = box12109_5_gram23_run0 := by decide +kernel

private theorem box12109_5_gram23_run : box12109_5_gram15_right.bind (run row12109Orientation.signs 1 0x7285) = box12109_5_gram23_run0 :=
  box12109_5_gram23_run0_eq

private def box12109_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_5_gram23_run0 0 0 2 3 (52030591984982) false).map Grid.toRows)
private def box12109_5_gram23_left : Option (Grid 12) := box12109_5_gram23_leftRows.map Grid.ofRows
private theorem box12109_5_gram23_left_eq : splitChild? row12109Orientation.signs box12109_5_gram23_run0 0 0 2 3 (52030591984982) false = box12109_5_gram23_left := by decide +kernel

private def box12109_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_5_gram23_run0 0 0 2 3 (52030591984982) true).map Grid.toRows)
private def box12109_5_gram23_right : Option (Grid 12) := box12109_5_gram23_rightRows.map Grid.ofRows
private theorem box12109_5_gram23_right_eq : splitChild? row12109Orientation.signs box12109_5_gram23_run0 0 0 2 3 (52030591984982) true = box12109_5_gram23_right := by decide +kernel

private def box12109_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_5_gram23_left.bind (run row12109Orientation.signs 12 0x9132934193214321213092a742a732a74297728392712130))).map Grid.toRows)
private def box12109_5_gram24_run0 : Option (Grid 12) := box12109_5_gram24_run0Rows.map Grid.ofRows
private theorem box12109_5_gram24_run0_eq : (box12109_5_gram23_left.bind (run row12109Orientation.signs 12 0x9132934193214321213092a742a732a74297728392712130)) = box12109_5_gram24_run0 := by decide +kernel

private theorem box12109_5_gram24_run : box12109_5_gram23_left.bind (run row12109Orientation.signs 12 0x9132934193214321213092a742a732a74297728392712130) = box12109_5_gram24_run0 :=
  box12109_5_gram24_run0_eq

def box12109_5_gram24 : Tree 12 := .close 12 0x9132934193214321213092a742a732a74297728392712130
private theorem box12109_5_gram24_checked : box12109_5_gram24.checkToFrom row12109Orientation.signs (fun _ => false) box12109_5_gram23_left = true :=
  Tree.checkToFrom_close_eq box12109_5_gram24_run (by decide +kernel)

private def box12109_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_5_gram23_right.bind (run row12109Orientation.signs 10 0xb382b372b2817281b296b9859582813292712130))).map Grid.toRows)
private def box12109_5_gram25_run0 : Option (Grid 12) := box12109_5_gram25_run0Rows.map Grid.ofRows
private theorem box12109_5_gram25_run0_eq : (box12109_5_gram23_right.bind (run row12109Orientation.signs 10 0xb382b372b2817281b296b9859582813292712130)) = box12109_5_gram25_run0 := by decide +kernel

private theorem box12109_5_gram25_run : box12109_5_gram23_right.bind (run row12109Orientation.signs 10 0xb382b372b2817281b296b9859582813292712130) = box12109_5_gram25_run0 :=
  box12109_5_gram25_run0_eq

def box12109_5_gram25 : Tree 12 := .close 10 0xb382b372b2817281b296b9859582813292712130
private theorem box12109_5_gram25_checked : box12109_5_gram25.checkToFrom row12109Orientation.signs (fun _ => false) box12109_5_gram23_right = true :=
  Tree.checkToFrom_close_eq box12109_5_gram25_run (by decide +kernel)

def box12109_5_gram23 : Tree 12 := .split 1 0x7285 2 3 (52030591984982) box12109_5_gram24 box12109_5_gram25
private theorem box12109_5_gram23_checked : box12109_5_gram23.checkToFrom row12109Orientation.signs (fun _ => false) box12109_5_gram15_right = true :=
  Tree.checkToFrom_split_eq box12109_5_gram23_run box12109_5_gram23_left_eq box12109_5_gram23_right_eq box12109_5_gram24_checked box12109_5_gram25_checked

def box12109_5_gram15 : Tree 12 := .split 1 0x72a3 2 8 (-65738790323292) box12109_5_gram16 box12109_5_gram23
private theorem box12109_5_gram15_checked : box12109_5_gram15.checkToFrom row12109Orientation.signs (fun _ => false) box12109_5_gram14_left = true :=
  Tree.checkToFrom_split_eq box12109_5_gram15_run box12109_5_gram15_left_eq box12109_5_gram15_right_eq box12109_5_gram16_checked box12109_5_gram23_checked

private def box12109_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_5_gram14_right.bind (run row12109Orientation.signs 19 0x4032427140314321321042a772412130321042a7429772a37291927121303210729172302130))).map Grid.toRows)
private def box12109_5_gram26_run0 : Option (Grid 12) := box12109_5_gram26_run0Rows.map Grid.ofRows
private theorem box12109_5_gram26_run0_eq : (box12109_5_gram14_right.bind (run row12109Orientation.signs 19 0x4032427140314321321042a772412130321042a7429772a37291927121303210729172302130)) = box12109_5_gram26_run0 := by decide +kernel

private theorem box12109_5_gram26_run : box12109_5_gram14_right.bind (run row12109Orientation.signs 19 0x4032427140314321321042a772412130321042a7429772a37291927121303210729172302130) = box12109_5_gram26_run0 :=
  box12109_5_gram26_run0_eq

def box12109_5_gram26 : Tree 12 := .close 19 0x4032427140314321321042a772412130321042a7429772a37291927121303210729172302130
private theorem box12109_5_gram26_checked : box12109_5_gram26.checkToFrom row12109Orientation.signs (fun _ => false) box12109_5_gram14_right = true :=
  Tree.checkToFrom_close_eq box12109_5_gram26_run (by decide +kernel)

def box12109_5_gram14 : Tree 12 := .split 0 0x0 2 3 (85077629732278) box12109_5_gram15 box12109_5_gram26
private theorem box12109_5_gram14_checked : box12109_5_gram14.checkToFrom row12109Orientation.signs (fun _ => false) box12109_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box12109_5_gram14_run box12109_5_gram14_left_eq box12109_5_gram14_right_eq box12109_5_gram15_checked box12109_5_gram26_checked

def box12109_5_gram0 : Tree 12 := .split 3 0x321075b89174 2 8 (-112494026408898) box12109_5_gram1 box12109_5_gram14
private theorem box12109_5_gram0_checked : box12109_5_gram0.checkToFrom row12109Orientation.signs (fun _ => false) box12109_5_start = true :=
  Tree.checkToFrom_split_eq box12109_5_gram0_run box12109_5_gram0_left_eq box12109_5_gram0_right_eq box12109_5_gram1_checked box12109_5_gram14_checked

def box12109_5 : CoherenceTree 12 := .box box12109_5_gram0

theorem box12109_5_checked : box12109_5.withAngles row12109Pattern row12109Orientation.signs row12109Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12109Pattern) (s := row12109Orientation.signs) (cuts := row12109Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box12109_5_gram0)
    box12109_5_start_eq box12109_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
