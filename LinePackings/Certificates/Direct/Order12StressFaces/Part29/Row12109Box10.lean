module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12109 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12109_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12109Pattern row12109Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box12109_10_start : Option (Grid 12) := box12109_10_startRows.map Grid.ofRows
private theorem box12109_10_start_eq : (some (angleStart row12109Pattern row12109Cuts (207482242207841, 207851678114774))) = box12109_10_start := by decide +kernel

private def box12109_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_10_start.bind (run row12109Orientation.signs 5 0x75b8a8976497a8b59174))).map Grid.toRows)
private def box12109_10_gram0_run0 : Option (Grid 12) := box12109_10_gram0_run0Rows.map Grid.ofRows
private theorem box12109_10_gram0_run0_eq : (box12109_10_start.bind (run row12109Orientation.signs 5 0x75b8a8976497a8b59174)) = box12109_10_gram0_run0 := by decide +kernel

private theorem box12109_10_gram0_run : box12109_10_start.bind (run row12109Orientation.signs 5 0x75b8a8976497a8b59174) = box12109_10_gram0_run0 :=
  box12109_10_gram0_run0_eq

private def box12109_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_10_gram0_run0 0 0 2 8 (-116128698489512) false).map Grid.toRows)
private def box12109_10_gram0_left : Option (Grid 12) := box12109_10_gram0_leftRows.map Grid.ofRows
private theorem box12109_10_gram0_left_eq : splitChild? row12109Orientation.signs box12109_10_gram0_run0 0 0 2 8 (-116128698489512) false = box12109_10_gram0_left := by decide +kernel

private def box12109_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_10_gram0_run0 0 0 2 8 (-116128698489512) true).map Grid.toRows)
private def box12109_10_gram0_right : Option (Grid 12) := box12109_10_gram0_rightRows.map Grid.ofRows
private theorem box12109_10_gram0_right_eq : splitChild? row12109Orientation.signs box12109_10_gram0_run0 0 0 2 8 (-116128698489512) true = box12109_10_gram0_right := by decide +kernel

private def box12109_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_10_gram0_left.bind (run row12109Orientation.signs 2 0x72853280))).map Grid.toRows)
private def box12109_10_gram1_run0 : Option (Grid 12) := box12109_10_gram1_run0Rows.map Grid.ofRows
private theorem box12109_10_gram1_run0_eq : (box12109_10_gram0_left.bind (run row12109Orientation.signs 2 0x72853280)) = box12109_10_gram1_run0 := by decide +kernel

private theorem box12109_10_gram1_run : box12109_10_gram0_left.bind (run row12109Orientation.signs 2 0x72853280) = box12109_10_gram1_run0 :=
  box12109_10_gram1_run0_eq

private def box12109_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_10_gram1_run0 0 0 2 3 (78116079406900) false).map Grid.toRows)
private def box12109_10_gram1_left : Option (Grid 12) := box12109_10_gram1_leftRows.map Grid.ofRows
private theorem box12109_10_gram1_left_eq : splitChild? row12109Orientation.signs box12109_10_gram1_run0 0 0 2 3 (78116079406900) false = box12109_10_gram1_left := by decide +kernel

private def box12109_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_10_gram1_run0 0 0 2 3 (78116079406900) true).map Grid.toRows)
private def box12109_10_gram1_right : Option (Grid 12) := box12109_10_gram1_rightRows.map Grid.ofRows
private theorem box12109_10_gram1_right_eq : splitChild? row12109Orientation.signs box12109_10_gram1_run0 0 0 2 3 (78116079406900) true = box12109_10_gram1_right := by decide +kernel

private def box12109_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_10_gram1_left.bind (run row12109Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12109_10_gram2_run0 : Option (Grid 12) := box12109_10_gram2_run0Rows.map Grid.ofRows
private theorem box12109_10_gram2_run0_eq : (box12109_10_gram1_left.bind (run row12109Orientation.signs 1 0x7283)) = box12109_10_gram2_run0 := by decide +kernel

private theorem box12109_10_gram2_run : box12109_10_gram1_left.bind (run row12109Orientation.signs 1 0x7283) = box12109_10_gram2_run0 :=
  box12109_10_gram2_run0_eq

private def box12109_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_10_gram2_run0 0 0 2 8 (-161990188302143) false).map Grid.toRows)
private def box12109_10_gram2_left : Option (Grid 12) := box12109_10_gram2_leftRows.map Grid.ofRows
private theorem box12109_10_gram2_left_eq : splitChild? row12109Orientation.signs box12109_10_gram2_run0 0 0 2 8 (-161990188302143) false = box12109_10_gram2_left := by decide +kernel

private def box12109_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_10_gram2_run0 0 0 2 8 (-161990188302143) true).map Grid.toRows)
private def box12109_10_gram2_right : Option (Grid 12) := box12109_10_gram2_rightRows.map Grid.ofRows
private theorem box12109_10_gram2_right_eq : splitChild? row12109Orientation.signs box12109_10_gram2_run0 0 0 2 8 (-161990188302143) true = box12109_10_gram2_right := by decide +kernel

private theorem box12109_10_gram3_run : box12109_10_gram2_left.bind (run row12109Orientation.signs 0 0x0) = box12109_10_gram2_left :=
  run_from_zero row12109Orientation.signs 0 box12109_10_gram2_left

private def box12109_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_10_gram2_left 0 0 2 3 (47970828679198) false).map Grid.toRows)
private def box12109_10_gram3_left : Option (Grid 12) := box12109_10_gram3_leftRows.map Grid.ofRows
private theorem box12109_10_gram3_left_eq : splitChild? row12109Orientation.signs box12109_10_gram2_left 0 0 2 3 (47970828679198) false = box12109_10_gram3_left := by decide +kernel

private def box12109_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_10_gram2_left 0 0 2 3 (47970828679198) true).map Grid.toRows)
private def box12109_10_gram3_right : Option (Grid 12) := box12109_10_gram3_rightRows.map Grid.ofRows
private theorem box12109_10_gram3_right_eq : splitChild? row12109Orientation.signs box12109_10_gram2_left 0 0 2 3 (47970828679198) true = box12109_10_gram3_right := by decide +kernel

private def box12109_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_10_gram3_left.bind (run row12109Orientation.signs 4 0x51a27283a2532130))).map Grid.toRows)
private def box12109_10_gram4_run0 : Option (Grid 12) := box12109_10_gram4_run0Rows.map Grid.ofRows
private theorem box12109_10_gram4_run0_eq : (box12109_10_gram3_left.bind (run row12109Orientation.signs 4 0x51a27283a2532130)) = box12109_10_gram4_run0 := by decide +kernel

private theorem box12109_10_gram4_run : box12109_10_gram3_left.bind (run row12109Orientation.signs 4 0x51a27283a2532130) = box12109_10_gram4_run0 :=
  box12109_10_gram4_run0_eq

private def box12109_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_10_gram4_run0 0 0 2 8 (-184584606456585) false).map Grid.toRows)
private def box12109_10_gram4_left : Option (Grid 12) := box12109_10_gram4_leftRows.map Grid.ofRows
private theorem box12109_10_gram4_left_eq : splitChild? row12109Orientation.signs box12109_10_gram4_run0 0 0 2 8 (-184584606456585) false = box12109_10_gram4_left := by decide +kernel

private def box12109_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_10_gram4_run0 0 0 2 8 (-184584606456585) true).map Grid.toRows)
private def box12109_10_gram4_right : Option (Grid 12) := box12109_10_gram4_rightRows.map Grid.ofRows
private theorem box12109_10_gram4_right_eq : splitChild? row12109Orientation.signs box12109_10_gram4_run0 0 0 2 8 (-184584606456585) true = box12109_10_gram4_right := by decide +kernel

private def box12109_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_10_gram4_left.bind (run row12109Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12109_10_gram5_run0 : Option (Grid 12) := box12109_10_gram5_run0Rows.map Grid.ofRows
private theorem box12109_10_gram5_run0_eq : (box12109_10_gram4_left.bind (run row12109Orientation.signs 1 0x8120)) = box12109_10_gram5_run0 := by decide +kernel

private theorem box12109_10_gram5_run : box12109_10_gram4_left.bind (run row12109Orientation.signs 1 0x8120) = box12109_10_gram5_run0 :=
  box12109_10_gram5_run0_eq

def box12109_10_gram5 : Tree 12 := .close 1 0x8120
private theorem box12109_10_gram5_checked : box12109_10_gram5.checkToFrom row12109Orientation.signs (fun _ => false) box12109_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box12109_10_gram5_run (by decide +kernel)

private def box12109_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_10_gram4_right.bind (run row12109Orientation.signs 5 0x92b672b6b28595829271))).map Grid.toRows)
private def box12109_10_gram6_run0 : Option (Grid 12) := box12109_10_gram6_run0Rows.map Grid.ofRows
private theorem box12109_10_gram6_run0_eq : (box12109_10_gram4_right.bind (run row12109Orientation.signs 5 0x92b672b6b28595829271)) = box12109_10_gram6_run0 := by decide +kernel

private theorem box12109_10_gram6_run : box12109_10_gram4_right.bind (run row12109Orientation.signs 5 0x92b672b6b28595829271) = box12109_10_gram6_run0 :=
  box12109_10_gram6_run0_eq

private def box12109_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_10_gram6_run0 0 0 2 3 (36188273771724) false).map Grid.toRows)
private def box12109_10_gram6_left : Option (Grid 12) := box12109_10_gram6_leftRows.map Grid.ofRows
private theorem box12109_10_gram6_left_eq : splitChild? row12109Orientation.signs box12109_10_gram6_run0 0 0 2 3 (36188273771724) false = box12109_10_gram6_left := by decide +kernel

private def box12109_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_10_gram6_run0 0 0 2 3 (36188273771724) true).map Grid.toRows)
private def box12109_10_gram6_right : Option (Grid 12) := box12109_10_gram6_rightRows.map Grid.ofRows
private theorem box12109_10_gram6_right_eq : splitChild? row12109Orientation.signs box12109_10_gram6_run0 0 0 2 3 (36188273771724) true = box12109_10_gram6_right := by decide +kernel

private def box12109_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_10_gram6_left.bind (run row12109Orientation.signs 32 0xb196619591a4619461b2659291729562a1327132513297b172b1b9719271612051ba95b8a9b7b1972197b195b1a491a4a194b4a26082b962b132a1329271427195b8a9b7b3a7b1a74297b276917476b28692a3729172b962a13271329271b27691747283a253a3729172713251322130))).map Grid.toRows)
private def box12109_10_gram7_run0 : Option (Grid 12) := box12109_10_gram7_run0Rows.map Grid.ofRows
private theorem box12109_10_gram7_run0_eq : (box12109_10_gram6_left.bind (run row12109Orientation.signs 32 0xb196619591a4619461b2659291729562a1327132513297b172b1b9719271612051ba95b8a9b7b1972197b195b1a491a4a194b4a26082b962b132a1329271427195b8a9b7b3a7b1a74297b276917476b28692a3729172b962a13271329271b27691747283a253a3729172713251322130)) = box12109_10_gram7_run0 := by decide +kernel

private def box12109_10_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_10_gram7_run0.bind (run row12109Orientation.signs 24 0xb196619591a4619461b2659291729562a1327132513297b172b1b9719271612051ba95b8a9b7b1972197b195b1a491a4))).map Grid.toRows)
private def box12109_10_gram7_run32 : Option (Grid 12) := box12109_10_gram7_run32Rows.map Grid.ofRows
private theorem box12109_10_gram7_run32_eq : (box12109_10_gram7_run0.bind (run row12109Orientation.signs 24 0xb196619591a4619461b2659291729562a1327132513297b172b1b9719271612051ba95b8a9b7b1972197b195b1a491a4)) = box12109_10_gram7_run32 := by decide +kernel

private theorem box12109_10_gram7_run : box12109_10_gram6_left.bind (run row12109Orientation.signs 56 0xb196619591a4619461b2659291729562a1327132513297b172b1b9719271612051ba95b8a9b7b1972197b195b1a491a4a194b4a26082b962b132a1329271427195b8a9b7b3a7b1a74297b276917476b28692a3729172b962a13271329271b27691747283a253a3729172713251322130) = box12109_10_gram7_run32 :=
  run_from_eq row12109Orientation.signs 32 24 0xb196619591a4619461b2659291729562a1327132513297b172b1b9719271612051ba95b8a9b7b1972197b195b1a491a4a194b4a26082b962b132a1329271427195b8a9b7b3a7b1a74297b276917476b28692a3729172b962a13271329271b27691747283a253a3729172713251322130 box12109_10_gram7_run0_eq (box12109_10_gram7_run32_eq)

def box12109_10_gram7 : Tree 12 := .close 56 0xb196619591a4619461b2659291729562a1327132513297b172b1b9719271612051ba95b8a9b7b1972197b195b1a491a4a194b4a26082b962b132a1329271427195b8a9b7b3a7b1a74297b276917476b28692a3729172b962a13271329271b27691747283a253a3729172713251322130
private theorem box12109_10_gram7_checked : box12109_10_gram7.checkToFrom row12109Orientation.signs (fun _ => false) box12109_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box12109_10_gram7_run (by decide +kernel)

private def box12109_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_10_gram6_right.bind (run row12109Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12109_10_gram8_run0 : Option (Grid 12) := box12109_10_gram8_run0Rows.map Grid.ofRows
private theorem box12109_10_gram8_run0_eq : (box12109_10_gram6_right.bind (run row12109Orientation.signs 1 0x8032)) = box12109_10_gram8_run0 := by decide +kernel

private theorem box12109_10_gram8_run : box12109_10_gram6_right.bind (run row12109Orientation.signs 1 0x8032) = box12109_10_gram8_run0 :=
  box12109_10_gram8_run0_eq

def box12109_10_gram8 : Tree 12 := .close 1 0x8032
private theorem box12109_10_gram8_checked : box12109_10_gram8.checkToFrom row12109Orientation.signs (fun _ => false) box12109_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box12109_10_gram8_run (by decide +kernel)

def box12109_10_gram6 : Tree 12 := .split 5 0x92b672b6b28595829271 2 3 (36188273771724) box12109_10_gram7 box12109_10_gram8
private theorem box12109_10_gram6_checked : box12109_10_gram6.checkToFrom row12109Orientation.signs (fun _ => false) box12109_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box12109_10_gram6_run box12109_10_gram6_left_eq box12109_10_gram6_right_eq box12109_10_gram7_checked box12109_10_gram8_checked

def box12109_10_gram4 : Tree 12 := .split 4 0x51a27283a2532130 2 8 (-184584606456585) box12109_10_gram5 box12109_10_gram6
private theorem box12109_10_gram4_checked : box12109_10_gram4.checkToFrom row12109Orientation.signs (fun _ => false) box12109_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box12109_10_gram4_run box12109_10_gram4_left_eq box12109_10_gram4_right_eq box12109_10_gram5_checked box12109_10_gram6_checked

private def box12109_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_10_gram3_right.bind (run row12109Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12109_10_gram9_run0 : Option (Grid 12) := box12109_10_gram9_run0Rows.map Grid.ofRows
private theorem box12109_10_gram9_run0_eq : (box12109_10_gram3_right.bind (run row12109Orientation.signs 1 0x8032)) = box12109_10_gram9_run0 := by decide +kernel

private theorem box12109_10_gram9_run : box12109_10_gram3_right.bind (run row12109Orientation.signs 1 0x8032) = box12109_10_gram9_run0 :=
  box12109_10_gram9_run0_eq

def box12109_10_gram9 : Tree 12 := .close 1 0x8032
private theorem box12109_10_gram9_checked : box12109_10_gram9.checkToFrom row12109Orientation.signs (fun _ => false) box12109_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box12109_10_gram9_run (by decide +kernel)

def box12109_10_gram3 : Tree 12 := .split 0 0x0 2 3 (47970828679198) box12109_10_gram4 box12109_10_gram9
private theorem box12109_10_gram3_checked : box12109_10_gram3.checkToFrom row12109Orientation.signs (fun _ => false) box12109_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box12109_10_gram3_run box12109_10_gram3_left_eq box12109_10_gram3_right_eq box12109_10_gram4_checked box12109_10_gram9_checked

private def box12109_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_10_gram2_right.bind (run row12109Orientation.signs 3 0x92b672b6b285))).map Grid.toRows)
private def box12109_10_gram10_run0 : Option (Grid 12) := box12109_10_gram10_run0Rows.map Grid.ofRows
private theorem box12109_10_gram10_run0_eq : (box12109_10_gram2_right.bind (run row12109Orientation.signs 3 0x92b672b6b285)) = box12109_10_gram10_run0 := by decide +kernel

private theorem box12109_10_gram10_run : box12109_10_gram2_right.bind (run row12109Orientation.signs 3 0x92b672b6b285) = box12109_10_gram10_run0 :=
  box12109_10_gram10_run0_eq

private def box12109_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_10_gram10_run0 0 0 2 3 (51260899135575) false).map Grid.toRows)
private def box12109_10_gram10_left : Option (Grid 12) := box12109_10_gram10_leftRows.map Grid.ofRows
private theorem box12109_10_gram10_left_eq : splitChild? row12109Orientation.signs box12109_10_gram10_run0 0 0 2 3 (51260899135575) false = box12109_10_gram10_left := by decide +kernel

private def box12109_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_10_gram10_run0 0 0 2 3 (51260899135575) true).map Grid.toRows)
private def box12109_10_gram10_right : Option (Grid 12) := box12109_10_gram10_rightRows.map Grid.ofRows
private theorem box12109_10_gram10_right_eq : splitChild? row12109Orientation.signs box12109_10_gram10_run0 0 0 2 3 (51260899135575) true = box12109_10_gram10_right := by decide +kernel

private def box12109_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_10_gram10_left.bind (run row12109Orientation.signs 4 0x51a4a132a2532130))).map Grid.toRows)
private def box12109_10_gram11_run0 : Option (Grid 12) := box12109_10_gram11_run0Rows.map Grid.ofRows
private theorem box12109_10_gram11_run0_eq : (box12109_10_gram10_left.bind (run row12109Orientation.signs 4 0x51a4a132a2532130)) = box12109_10_gram11_run0 := by decide +kernel

private theorem box12109_10_gram11_run : box12109_10_gram10_left.bind (run row12109Orientation.signs 4 0x51a4a132a2532130) = box12109_10_gram11_run0 :=
  box12109_10_gram11_run0_eq

private def box12109_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_10_gram11_run0 0 0 2 8 (-139059443395828) false).map Grid.toRows)
private def box12109_10_gram11_left : Option (Grid 12) := box12109_10_gram11_leftRows.map Grid.ofRows
private theorem box12109_10_gram11_left_eq : splitChild? row12109Orientation.signs box12109_10_gram11_run0 0 0 2 8 (-139059443395828) false = box12109_10_gram11_left := by decide +kernel

private def box12109_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_10_gram11_run0 0 0 2 8 (-139059443395828) true).map Grid.toRows)
private def box12109_10_gram11_right : Option (Grid 12) := box12109_10_gram11_rightRows.map Grid.ofRows
private theorem box12109_10_gram11_right_eq : splitChild? row12109Orientation.signs box12109_10_gram11_run0 0 0 2 8 (-139059443395828) true = box12109_10_gram11_right := by decide +kernel

private def box12109_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_10_gram11_left.bind (run row12109Orientation.signs 9 0x6582869242974296927192b672b6b2857283))).map Grid.toRows)
private def box12109_10_gram12_run0 : Option (Grid 12) := box12109_10_gram12_run0Rows.map Grid.ofRows
private theorem box12109_10_gram12_run0_eq : (box12109_10_gram11_left.bind (run row12109Orientation.signs 9 0x6582869242974296927192b672b6b2857283)) = box12109_10_gram12_run0 := by decide +kernel

private theorem box12109_10_gram12_run : box12109_10_gram11_left.bind (run row12109Orientation.signs 9 0x6582869242974296927192b672b6b2857283) = box12109_10_gram12_run0 :=
  box12109_10_gram12_run0_eq

private def box12109_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_10_gram12_run0 0 0 2 3 (37833308999912) false).map Grid.toRows)
private def box12109_10_gram12_left : Option (Grid 12) := box12109_10_gram12_leftRows.map Grid.ofRows
private theorem box12109_10_gram12_left_eq : splitChild? row12109Orientation.signs box12109_10_gram12_run0 0 0 2 3 (37833308999912) false = box12109_10_gram12_left := by decide +kernel

private def box12109_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_10_gram12_run0 0 0 2 3 (37833308999912) true).map Grid.toRows)
private def box12109_10_gram12_right : Option (Grid 12) := box12109_10_gram12_rightRows.map Grid.ofRows
private theorem box12109_10_gram12_right_eq : splitChild? row12109Orientation.signs box12109_10_gram12_run0 0 0 2 3 (37833308999912) true = box12109_10_gram12_right := by decide +kernel

private def box12109_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_10_gram12_left.bind (run row12109Orientation.signs 32 0xb296b9a4b4a292714231a9b791a4724343729172b962a132713292714310a9b74297b29691a4a2537243a3729172b9629271a9b7429791a47243b96240314310a9b7b296b96292714031431091a440314310a9b7b962927140314310b29643729172a1329271403142977283a25343a24372917242712130))).map Grid.toRows)
private def box12109_10_gram13_run0 : Option (Grid 12) := box12109_10_gram13_run0Rows.map Grid.ofRows
private theorem box12109_10_gram13_run0_eq : (box12109_10_gram12_left.bind (run row12109Orientation.signs 32 0xb296b9a4b4a292714231a9b791a4724343729172b962a132713292714310a9b74297b29691a4a2537243a3729172b9629271a9b7429791a47243b96240314310a9b7b296b96292714031431091a440314310a9b7b962927140314310b29643729172a1329271403142977283a25343a24372917242712130)) = box12109_10_gram13_run0 := by decide +kernel

private def box12109_10_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_10_gram13_run0.bind (run row12109Orientation.signs 28 0xb296b9a4b4a292714231a9b791a4724343729172b962a132713292714310a9b74297b29691a4a2537243a3729172b9629271a9b7429791a4))).map Grid.toRows)
private def box12109_10_gram13_run32 : Option (Grid 12) := box12109_10_gram13_run32Rows.map Grid.ofRows
private theorem box12109_10_gram13_run32_eq : (box12109_10_gram13_run0.bind (run row12109Orientation.signs 28 0xb296b9a4b4a292714231a9b791a4724343729172b962a132713292714310a9b74297b29691a4a2537243a3729172b9629271a9b7429791a4)) = box12109_10_gram13_run32 := by decide +kernel

private theorem box12109_10_gram13_run : box12109_10_gram12_left.bind (run row12109Orientation.signs 60 0xb296b9a4b4a292714231a9b791a4724343729172b962a132713292714310a9b74297b29691a4a2537243a3729172b9629271a9b7429791a47243b96240314310a9b7b296b96292714031431091a440314310a9b7b962927140314310b29643729172a1329271403142977283a25343a24372917242712130) = box12109_10_gram13_run32 :=
  run_from_eq row12109Orientation.signs 32 28 0xb296b9a4b4a292714231a9b791a4724343729172b962a132713292714310a9b74297b29691a4a2537243a3729172b9629271a9b7429791a47243b96240314310a9b7b296b96292714031431091a440314310a9b7b962927140314310b29643729172a1329271403142977283a25343a24372917242712130 box12109_10_gram13_run0_eq (box12109_10_gram13_run32_eq)

def box12109_10_gram13 : Tree 12 := .close 60 0xb296b9a4b4a292714231a9b791a4724343729172b962a132713292714310a9b74297b29691a4a2537243a3729172b9629271a9b7429791a47243b96240314310a9b7b296b96292714031431091a440314310a9b7b962927140314310b29643729172a1329271403142977283a25343a24372917242712130
private theorem box12109_10_gram13_checked : box12109_10_gram13.checkToFrom row12109Orientation.signs (fun _ => false) box12109_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box12109_10_gram13_run (by decide +kernel)

private def box12109_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_10_gram12_right.bind (run row12109Orientation.signs 23 0x21b6b195b1a46194a1749174b183b173b4a274a29582b3729172b962645261528132713251327291927142712130))).map Grid.toRows)
private def box12109_10_gram14_run0 : Option (Grid 12) := box12109_10_gram14_run0Rows.map Grid.ofRows
private theorem box12109_10_gram14_run0_eq : (box12109_10_gram12_right.bind (run row12109Orientation.signs 23 0x21b6b195b1a46194a1749174b183b173b4a274a29582b3729172b962645261528132713251327291927142712130)) = box12109_10_gram14_run0 := by decide +kernel

private theorem box12109_10_gram14_run : box12109_10_gram12_right.bind (run row12109Orientation.signs 23 0x21b6b195b1a46194a1749174b183b173b4a274a29582b3729172b962645261528132713251327291927142712130) = box12109_10_gram14_run0 :=
  box12109_10_gram14_run0_eq

def box12109_10_gram14 : Tree 12 := .close 23 0x21b6b195b1a46194a1749174b183b173b4a274a29582b3729172b962645261528132713251327291927142712130
private theorem box12109_10_gram14_checked : box12109_10_gram14.checkToFrom row12109Orientation.signs (fun _ => false) box12109_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box12109_10_gram14_run (by decide +kernel)

def box12109_10_gram12 : Tree 12 := .split 9 0x6582869242974296927192b672b6b2857283 2 3 (37833308999912) box12109_10_gram13 box12109_10_gram14
private theorem box12109_10_gram12_checked : box12109_10_gram12.checkToFrom row12109Orientation.signs (fun _ => false) box12109_10_gram11_left = true :=
  Tree.checkToFrom_split_eq box12109_10_gram12_run box12109_10_gram12_left_eq box12109_10_gram12_right_eq box12109_10_gram13_checked box12109_10_gram14_checked

private def box12109_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_10_gram11_right.bind (run row12109Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12109_10_gram15_run0 : Option (Grid 12) := box12109_10_gram15_run0Rows.map Grid.ofRows
private theorem box12109_10_gram15_run0_eq : (box12109_10_gram11_right.bind (run row12109Orientation.signs 1 0x7283)) = box12109_10_gram15_run0 := by decide +kernel

private theorem box12109_10_gram15_run : box12109_10_gram11_right.bind (run row12109Orientation.signs 1 0x7283) = box12109_10_gram15_run0 :=
  box12109_10_gram15_run0_eq

private def box12109_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_10_gram15_run0 0 0 2 3 (37833308999912) false).map Grid.toRows)
private def box12109_10_gram15_left : Option (Grid 12) := box12109_10_gram15_leftRows.map Grid.ofRows
private theorem box12109_10_gram15_left_eq : splitChild? row12109Orientation.signs box12109_10_gram15_run0 0 0 2 3 (37833308999912) false = box12109_10_gram15_left := by decide +kernel

private def box12109_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_10_gram15_run0 0 0 2 3 (37833308999912) true).map Grid.toRows)
private def box12109_10_gram15_right : Option (Grid 12) := box12109_10_gram15_rightRows.map Grid.ofRows
private theorem box12109_10_gram15_right_eq : splitChild? row12109Orientation.signs box12109_10_gram15_run0 0 0 2 3 (37833308999912) true = box12109_10_gram15_right := by decide +kernel

private def box12109_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_10_gram15_left.bind (run row12109Orientation.signs 32 0x726474834273724376b2648286724372764284324310b2a7b2964296a28572a49284a8749274847342736482437284324031431042966482843240314310403184a7649774a243a24372427142a74297a2857283a83292712130))).map Grid.toRows)
private def box12109_10_gram16_run0 : Option (Grid 12) := box12109_10_gram16_run0Rows.map Grid.ofRows
private theorem box12109_10_gram16_run0_eq : (box12109_10_gram15_left.bind (run row12109Orientation.signs 32 0x726474834273724376b2648286724372764284324310b2a7b2964296a28572a49284a8749274847342736482437284324031431042966482843240314310403184a7649774a243a24372427142a74297a2857283a83292712130)) = box12109_10_gram16_run0 := by decide +kernel

private def box12109_10_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_10_gram16_run0.bind (run row12109Orientation.signs 13 0x726474834273724376b2648286724372764284324310b2a7b296))).map Grid.toRows)
private def box12109_10_gram16_run32 : Option (Grid 12) := box12109_10_gram16_run32Rows.map Grid.ofRows
private theorem box12109_10_gram16_run32_eq : (box12109_10_gram16_run0.bind (run row12109Orientation.signs 13 0x726474834273724376b2648286724372764284324310b2a7b296)) = box12109_10_gram16_run32 := by decide +kernel

private theorem box12109_10_gram16_run : box12109_10_gram15_left.bind (run row12109Orientation.signs 45 0x726474834273724376b2648286724372764284324310b2a7b2964296a28572a49284a8749274847342736482437284324031431042966482843240314310403184a7649774a243a24372427142a74297a2857283a83292712130) = box12109_10_gram16_run32 :=
  run_from_eq row12109Orientation.signs 32 13 0x726474834273724376b2648286724372764284324310b2a7b2964296a28572a49284a8749274847342736482437284324031431042966482843240314310403184a7649774a243a24372427142a74297a2857283a83292712130 box12109_10_gram16_run0_eq (box12109_10_gram16_run32_eq)

def box12109_10_gram16 : Tree 12 := .close 45 0x726474834273724376b2648286724372764284324310b2a7b2964296a28572a49284a8749274847342736482437284324031431042966482843240314310403184a7649774a243a24372427142a74297a2857283a83292712130
private theorem box12109_10_gram16_checked : box12109_10_gram16.checkToFrom row12109Orientation.signs (fun _ => false) box12109_10_gram15_left = true :=
  Tree.checkToFrom_close_eq box12109_10_gram16_run (by decide +kernel)

private def box12109_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_10_gram15_right.bind (run row12109Orientation.signs 14 0x42a772b672a442717621429761949174728391726152713292712130))).map Grid.toRows)
private def box12109_10_gram17_run0 : Option (Grid 12) := box12109_10_gram17_run0Rows.map Grid.ofRows
private theorem box12109_10_gram17_run0_eq : (box12109_10_gram15_right.bind (run row12109Orientation.signs 14 0x42a772b672a442717621429761949174728391726152713292712130)) = box12109_10_gram17_run0 := by decide +kernel

private theorem box12109_10_gram17_run : box12109_10_gram15_right.bind (run row12109Orientation.signs 14 0x42a772b672a442717621429761949174728391726152713292712130) = box12109_10_gram17_run0 :=
  box12109_10_gram17_run0_eq

def box12109_10_gram17 : Tree 12 := .close 14 0x42a772b672a442717621429761949174728391726152713292712130
private theorem box12109_10_gram17_checked : box12109_10_gram17.checkToFrom row12109Orientation.signs (fun _ => false) box12109_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box12109_10_gram17_run (by decide +kernel)

def box12109_10_gram15 : Tree 12 := .split 1 0x7283 2 3 (37833308999912) box12109_10_gram16 box12109_10_gram17
private theorem box12109_10_gram15_checked : box12109_10_gram15.checkToFrom row12109Orientation.signs (fun _ => false) box12109_10_gram11_right = true :=
  Tree.checkToFrom_split_eq box12109_10_gram15_run box12109_10_gram15_left_eq box12109_10_gram15_right_eq box12109_10_gram16_checked box12109_10_gram17_checked

def box12109_10_gram11 : Tree 12 := .split 4 0x51a4a132a2532130 2 8 (-139059443395828) box12109_10_gram12 box12109_10_gram15
private theorem box12109_10_gram11_checked : box12109_10_gram11.checkToFrom row12109Orientation.signs (fun _ => false) box12109_10_gram10_left = true :=
  Tree.checkToFrom_split_eq box12109_10_gram11_run box12109_10_gram11_left_eq box12109_10_gram11_right_eq box12109_10_gram12_checked box12109_10_gram15_checked

private def box12109_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_10_gram10_right.bind (run row12109Orientation.signs 13 0xb296b9a4a9b7b962b296b4a2b962927142714297728392712130))).map Grid.toRows)
private def box12109_10_gram18_run0 : Option (Grid 12) := box12109_10_gram18_run0Rows.map Grid.ofRows
private theorem box12109_10_gram18_run0_eq : (box12109_10_gram10_right.bind (run row12109Orientation.signs 13 0xb296b9a4a9b7b962b296b4a2b962927142714297728392712130)) = box12109_10_gram18_run0 := by decide +kernel

private theorem box12109_10_gram18_run : box12109_10_gram10_right.bind (run row12109Orientation.signs 13 0xb296b9a4a9b7b962b296b4a2b962927142714297728392712130) = box12109_10_gram18_run0 :=
  box12109_10_gram18_run0_eq

def box12109_10_gram18 : Tree 12 := .close 13 0xb296b9a4a9b7b962b296b4a2b962927142714297728392712130
private theorem box12109_10_gram18_checked : box12109_10_gram18.checkToFrom row12109Orientation.signs (fun _ => false) box12109_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box12109_10_gram18_run (by decide +kernel)

def box12109_10_gram10 : Tree 12 := .split 3 0x92b672b6b285 2 3 (51260899135575) box12109_10_gram11 box12109_10_gram18
private theorem box12109_10_gram10_checked : box12109_10_gram10.checkToFrom row12109Orientation.signs (fun _ => false) box12109_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box12109_10_gram10_run box12109_10_gram10_left_eq box12109_10_gram10_right_eq box12109_10_gram11_checked box12109_10_gram18_checked

def box12109_10_gram2 : Tree 12 := .split 1 0x7283 2 8 (-161990188302143) box12109_10_gram3 box12109_10_gram10
private theorem box12109_10_gram2_checked : box12109_10_gram2.checkToFrom row12109Orientation.signs (fun _ => false) box12109_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box12109_10_gram2_run box12109_10_gram2_left_eq box12109_10_gram2_right_eq box12109_10_gram3_checked box12109_10_gram10_checked

private def box12109_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_10_gram1_right.bind (run row12109Orientation.signs 27 0xb972b962729192717241213032104297b296729472839172b9629271427121303210429792b672b64296b28572839271823172302130))).map Grid.toRows)
private def box12109_10_gram19_run0 : Option (Grid 12) := box12109_10_gram19_run0Rows.map Grid.ofRows
private theorem box12109_10_gram19_run0_eq : (box12109_10_gram1_right.bind (run row12109Orientation.signs 27 0xb972b962729192717241213032104297b296729472839172b9629271427121303210429792b672b64296b28572839271823172302130)) = box12109_10_gram19_run0 := by decide +kernel

private theorem box12109_10_gram19_run : box12109_10_gram1_right.bind (run row12109Orientation.signs 27 0xb972b962729192717241213032104297b296729472839172b9629271427121303210429792b672b64296b28572839271823172302130) = box12109_10_gram19_run0 :=
  box12109_10_gram19_run0_eq

def box12109_10_gram19 : Tree 12 := .close 27 0xb972b962729192717241213032104297b296729472839172b9629271427121303210429792b672b64296b28572839271823172302130
private theorem box12109_10_gram19_checked : box12109_10_gram19.checkToFrom row12109Orientation.signs (fun _ => false) box12109_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box12109_10_gram19_run (by decide +kernel)

def box12109_10_gram1 : Tree 12 := .split 2 0x72853280 2 3 (78116079406900) box12109_10_gram2 box12109_10_gram19
private theorem box12109_10_gram1_checked : box12109_10_gram1.checkToFrom row12109Orientation.signs (fun _ => false) box12109_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box12109_10_gram1_run box12109_10_gram1_left_eq box12109_10_gram1_right_eq box12109_10_gram2_checked box12109_10_gram19_checked

private def box12109_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_10_gram0_right.bind (run row12109Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12109_10_gram20_run0 : Option (Grid 12) := box12109_10_gram20_run0Rows.map Grid.ofRows
private theorem box12109_10_gram20_run0_eq : (box12109_10_gram0_right.bind (run row12109Orientation.signs 1 0x4285)) = box12109_10_gram20_run0 := by decide +kernel

private theorem box12109_10_gram20_run : box12109_10_gram0_right.bind (run row12109Orientation.signs 1 0x4285) = box12109_10_gram20_run0 :=
  box12109_10_gram20_run0_eq

private def box12109_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_10_gram20_run0 0 0 2 3 (89150401939056) false).map Grid.toRows)
private def box12109_10_gram20_left : Option (Grid 12) := box12109_10_gram20_leftRows.map Grid.ofRows
private theorem box12109_10_gram20_left_eq : splitChild? row12109Orientation.signs box12109_10_gram20_run0 0 0 2 3 (89150401939056) false = box12109_10_gram20_left := by decide +kernel

private def box12109_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_10_gram20_run0 0 0 2 3 (89150401939056) true).map Grid.toRows)
private def box12109_10_gram20_right : Option (Grid 12) := box12109_10_gram20_rightRows.map Grid.ofRows
private theorem box12109_10_gram20_right_eq : splitChild? row12109Orientation.signs box12109_10_gram20_run0 0 0 2 3 (89150401939056) true = box12109_10_gram20_right := by decide +kernel

private def box12109_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_10_gram20_left.bind (run row12109Orientation.signs 1 0x72a3))).map Grid.toRows)
private def box12109_10_gram21_run0 : Option (Grid 12) := box12109_10_gram21_run0Rows.map Grid.ofRows
private theorem box12109_10_gram21_run0_eq : (box12109_10_gram20_left.bind (run row12109Orientation.signs 1 0x72a3)) = box12109_10_gram21_run0 := by decide +kernel

private theorem box12109_10_gram21_run : box12109_10_gram20_left.bind (run row12109Orientation.signs 1 0x72a3) = box12109_10_gram21_run0 :=
  box12109_10_gram21_run0_eq

private def box12109_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_10_gram21_run0 0 0 2 8 (-70267208676881) false).map Grid.toRows)
private def box12109_10_gram21_left : Option (Grid 12) := box12109_10_gram21_leftRows.map Grid.ofRows
private theorem box12109_10_gram21_left_eq : splitChild? row12109Orientation.signs box12109_10_gram21_run0 0 0 2 8 (-70267208676881) false = box12109_10_gram21_left := by decide +kernel

private def box12109_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_10_gram21_run0 0 0 2 8 (-70267208676881) true).map Grid.toRows)
private def box12109_10_gram21_right : Option (Grid 12) := box12109_10_gram21_rightRows.map Grid.ofRows
private theorem box12109_10_gram21_right_eq : splitChild? row12109Orientation.signs box12109_10_gram21_run0 0 0 2 8 (-70267208676881) true = box12109_10_gram21_right := by decide +kernel

private def box12109_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_10_gram21_left.bind (run row12109Orientation.signs 3 0xa253a2857285))).map Grid.toRows)
private def box12109_10_gram22_run0 : Option (Grid 12) := box12109_10_gram22_run0Rows.map Grid.ofRows
private theorem box12109_10_gram22_run0_eq : (box12109_10_gram21_left.bind (run row12109Orientation.signs 3 0xa253a2857285)) = box12109_10_gram22_run0 := by decide +kernel

private theorem box12109_10_gram22_run : box12109_10_gram21_left.bind (run row12109Orientation.signs 3 0xa253a2857285) = box12109_10_gram22_run0 :=
  box12109_10_gram22_run0_eq

private def box12109_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_10_gram22_run0 0 0 2 3 (56778060401653) false).map Grid.toRows)
private def box12109_10_gram22_left : Option (Grid 12) := box12109_10_gram22_leftRows.map Grid.ofRows
private theorem box12109_10_gram22_left_eq : splitChild? row12109Orientation.signs box12109_10_gram22_run0 0 0 2 3 (56778060401653) false = box12109_10_gram22_left := by decide +kernel

private def box12109_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_10_gram22_run0 0 0 2 3 (56778060401653) true).map Grid.toRows)
private def box12109_10_gram22_right : Option (Grid 12) := box12109_10_gram22_rightRows.map Grid.ofRows
private theorem box12109_10_gram22_right_eq : splitChild? row12109Orientation.signs box12109_10_gram22_run0 0 0 2 3 (56778060401653) true = box12109_10_gram22_right := by decide +kernel

private def box12109_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_10_gram22_left.bind (run row12109Orientation.signs 5 0xa38772a3a253a8322130))).map Grid.toRows)
private def box12109_10_gram23_run0 : Option (Grid 12) := box12109_10_gram23_run0Rows.map Grid.ofRows
private theorem box12109_10_gram23_run0_eq : (box12109_10_gram22_left.bind (run row12109Orientation.signs 5 0xa38772a3a253a8322130)) = box12109_10_gram23_run0 := by decide +kernel

private theorem box12109_10_gram23_run : box12109_10_gram22_left.bind (run row12109Orientation.signs 5 0xa38772a3a253a8322130) = box12109_10_gram23_run0 :=
  box12109_10_gram23_run0_eq

private def box12109_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_10_gram23_run0 0 0 2 8 (-93197953583197) false).map Grid.toRows)
private def box12109_10_gram23_left : Option (Grid 12) := box12109_10_gram23_leftRows.map Grid.ofRows
private theorem box12109_10_gram23_left_eq : splitChild? row12109Orientation.signs box12109_10_gram23_run0 0 0 2 8 (-93197953583197) false = box12109_10_gram23_left := by decide +kernel

private def box12109_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_10_gram23_run0 0 0 2 8 (-93197953583197) true).map Grid.toRows)
private def box12109_10_gram23_right : Option (Grid 12) := box12109_10_gram23_rightRows.map Grid.ofRows
private theorem box12109_10_gram23_right_eq : splitChild? row12109Orientation.signs box12109_10_gram23_run0 0 0 2 8 (-93197953583197) true = box12109_10_gram23_right := by decide +kernel

private def box12109_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_10_gram23_left.bind (run row12109Orientation.signs 4 0xa285a832a2857283))).map Grid.toRows)
private def box12109_10_gram24_run0 : Option (Grid 12) := box12109_10_gram24_run0Rows.map Grid.ofRows
private theorem box12109_10_gram24_run0_eq : (box12109_10_gram23_left.bind (run row12109Orientation.signs 4 0xa285a832a2857283)) = box12109_10_gram24_run0 := by decide +kernel

private theorem box12109_10_gram24_run : box12109_10_gram23_left.bind (run row12109Orientation.signs 4 0xa285a832a2857283) = box12109_10_gram24_run0 :=
  box12109_10_gram24_run0_eq

private def box12109_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_10_gram24_run0 0 0 2 3 (40591889632951) false).map Grid.toRows)
private def box12109_10_gram24_left : Option (Grid 12) := box12109_10_gram24_leftRows.map Grid.ofRows
private theorem box12109_10_gram24_left_eq : splitChild? row12109Orientation.signs box12109_10_gram24_run0 0 0 2 3 (40591889632951) false = box12109_10_gram24_left := by decide +kernel

private def box12109_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_10_gram24_run0 0 0 2 3 (40591889632951) true).map Grid.toRows)
private def box12109_10_gram24_right : Option (Grid 12) := box12109_10_gram24_rightRows.map Grid.ofRows
private theorem box12109_10_gram24_right_eq : splitChild? row12109Orientation.signs box12109_10_gram24_run0 0 0 2 3 (40591889632951) true = box12109_10_gram24_right := by decide +kernel

private def box12109_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_10_gram24_left.bind (run row12109Orientation.signs 32 0x42b3b2a3b48343b2b3a2b382427143214297219792b6b296b285a285b37543a2b372a83275329271b9a7b8a742a74297a987a3877283a2535382a83292712130))).map Grid.toRows)
private def box12109_10_gram25_run0 : Option (Grid 12) := box12109_10_gram25_run0Rows.map Grid.ofRows
private theorem box12109_10_gram25_run0_eq : (box12109_10_gram24_left.bind (run row12109Orientation.signs 32 0x42b3b2a3b48343b2b3a2b382427143214297219792b6b296b285a285b37543a2b372a83275329271b9a7b8a742a74297a987a3877283a2535382a83292712130)) = box12109_10_gram25_run0 := by decide +kernel

private theorem box12109_10_gram25_run : box12109_10_gram24_left.bind (run row12109Orientation.signs 32 0x42b3b2a3b48343b2b3a2b382427143214297219792b6b296b285a285b37543a2b372a83275329271b9a7b8a742a74297a987a3877283a2535382a83292712130) = box12109_10_gram25_run0 :=
  box12109_10_gram25_run0_eq

def box12109_10_gram25 : Tree 12 := .close 32 0x42b3b2a3b48343b2b3a2b382427143214297219792b6b296b285a285b37543a2b372a83275329271b9a7b8a742a74297a987a3877283a2535382a83292712130
private theorem box12109_10_gram25_checked : box12109_10_gram25.checkToFrom row12109Orientation.signs (fun _ => false) box12109_10_gram24_left = true :=
  Tree.checkToFrom_close_eq box12109_10_gram25_run (by decide +kernel)

private def box12109_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_10_gram24_right.bind (run row12109Orientation.signs 8 0x74324271432142a74297728392712130))).map Grid.toRows)
private def box12109_10_gram26_run0 : Option (Grid 12) := box12109_10_gram26_run0Rows.map Grid.ofRows
private theorem box12109_10_gram26_run0_eq : (box12109_10_gram24_right.bind (run row12109Orientation.signs 8 0x74324271432142a74297728392712130)) = box12109_10_gram26_run0 := by decide +kernel

private theorem box12109_10_gram26_run : box12109_10_gram24_right.bind (run row12109Orientation.signs 8 0x74324271432142a74297728392712130) = box12109_10_gram26_run0 :=
  box12109_10_gram26_run0_eq

def box12109_10_gram26 : Tree 12 := .close 8 0x74324271432142a74297728392712130
private theorem box12109_10_gram26_checked : box12109_10_gram26.checkToFrom row12109Orientation.signs (fun _ => false) box12109_10_gram24_right = true :=
  Tree.checkToFrom_close_eq box12109_10_gram26_run (by decide +kernel)

def box12109_10_gram24 : Tree 12 := .split 4 0xa285a832a2857283 2 3 (40591889632951) box12109_10_gram25 box12109_10_gram26
private theorem box12109_10_gram24_checked : box12109_10_gram24.checkToFrom row12109Orientation.signs (fun _ => false) box12109_10_gram23_left = true :=
  Tree.checkToFrom_split_eq box12109_10_gram24_run box12109_10_gram24_left_eq box12109_10_gram24_right_eq box12109_10_gram25_checked box12109_10_gram26_checked

private def box12109_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_10_gram23_right.bind (run row12109Orientation.signs 32 0xb194b983b1839183b873b1738173814343a2b482b38293824382b3729372b962814271424271423184a742a742972197438792b6b29672a3b283b372a8329271b9a7b8a784a7a987a387b2857283a832))).map Grid.toRows)
private def box12109_10_gram27_run0 : Option (Grid 12) := box12109_10_gram27_run0Rows.map Grid.ofRows
private theorem box12109_10_gram27_run0_eq : (box12109_10_gram23_right.bind (run row12109Orientation.signs 32 0xb194b983b1839183b873b1738173814343a2b482b38293824382b3729372b962814271424271423184a742a742972197438792b6b29672a3b283b372a8329271b9a7b8a784a7a987a387b2857283a832)) = box12109_10_gram27_run0 := by decide +kernel

private def box12109_10_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_10_gram27_run0.bind (run row12109Orientation.signs 8 0xb194b983b1839183b873b17381738143))).map Grid.toRows)
private def box12109_10_gram27_run32 : Option (Grid 12) := box12109_10_gram27_run32Rows.map Grid.ofRows
private theorem box12109_10_gram27_run32_eq : (box12109_10_gram27_run0.bind (run row12109Orientation.signs 8 0xb194b983b1839183b873b17381738143)) = box12109_10_gram27_run32 := by decide +kernel

private theorem box12109_10_gram27_run : box12109_10_gram23_right.bind (run row12109Orientation.signs 40 0xb194b983b1839183b873b1738173814343a2b482b38293824382b3729372b962814271424271423184a742a742972197438792b6b29672a3b283b372a8329271b9a7b8a784a7a987a387b2857283a832) = box12109_10_gram27_run32 :=
  run_from_eq row12109Orientation.signs 32 8 0xb194b983b1839183b873b1738173814343a2b482b38293824382b3729372b962814271424271423184a742a742972197438792b6b29672a3b283b372a8329271b9a7b8a784a7a987a387b2857283a832 box12109_10_gram27_run0_eq (box12109_10_gram27_run32_eq)

def box12109_10_gram27 : Tree 12 := .close 40 0xb194b983b1839183b873b1738173814343a2b482b38293824382b3729372b962814271424271423184a742a742972197438792b6b29672a3b283b372a8329271b9a7b8a784a7a987a387b2857283a832
private theorem box12109_10_gram27_checked : box12109_10_gram27.checkToFrom row12109Orientation.signs (fun _ => false) box12109_10_gram23_right = true :=
  Tree.checkToFrom_close_eq box12109_10_gram27_run (by decide +kernel)

def box12109_10_gram23 : Tree 12 := .split 5 0xa38772a3a253a8322130 2 8 (-93197953583197) box12109_10_gram24 box12109_10_gram27
private theorem box12109_10_gram23_checked : box12109_10_gram23.checkToFrom row12109Orientation.signs (fun _ => false) box12109_10_gram22_left = true :=
  Tree.checkToFrom_split_eq box12109_10_gram23_run box12109_10_gram23_left_eq box12109_10_gram23_right_eq box12109_10_gram24_checked box12109_10_gram27_checked

private def box12109_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_10_gram22_right.bind (run row12109Orientation.signs 3 0x51a4a1322130))).map Grid.toRows)
private def box12109_10_gram28_run0 : Option (Grid 12) := box12109_10_gram28_run0Rows.map Grid.ofRows
private theorem box12109_10_gram28_run0_eq : (box12109_10_gram22_right.bind (run row12109Orientation.signs 3 0x51a4a1322130)) = box12109_10_gram28_run0 := by decide +kernel

private theorem box12109_10_gram28_run : box12109_10_gram22_right.bind (run row12109Orientation.signs 3 0x51a4a1322130) = box12109_10_gram28_run0 :=
  box12109_10_gram28_run0_eq

private def box12109_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_10_gram28_run0 0 0 2 8 (-93197953583197) false).map Grid.toRows)
private def box12109_10_gram28_left : Option (Grid 12) := box12109_10_gram28_leftRows.map Grid.ofRows
private theorem box12109_10_gram28_left_eq : splitChild? row12109Orientation.signs box12109_10_gram28_run0 0 0 2 8 (-93197953583197) false = box12109_10_gram28_left := by decide +kernel

private def box12109_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_10_gram28_run0 0 0 2 8 (-93197953583197) true).map Grid.toRows)
private def box12109_10_gram28_right : Option (Grid 12) := box12109_10_gram28_rightRows.map Grid.ofRows
private theorem box12109_10_gram28_right_eq : splitChild? row12109Orientation.signs box12109_10_gram28_run0 0 0 2 8 (-93197953583197) true = box12109_10_gram28_right := by decide +kernel

private def box12109_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_10_gram28_left.bind (run row12109Orientation.signs 3 0xb28572857283))).map Grid.toRows)
private def box12109_10_gram29_run0 : Option (Grid 12) := box12109_10_gram29_run0Rows.map Grid.ofRows
private theorem box12109_10_gram29_run0_eq : (box12109_10_gram28_left.bind (run row12109Orientation.signs 3 0xb28572857283)) = box12109_10_gram29_run0 := by decide +kernel

private theorem box12109_10_gram29_run : box12109_10_gram28_left.bind (run row12109Orientation.signs 3 0xb28572857283) = box12109_10_gram29_run0 :=
  box12109_10_gram29_run0_eq

private def box12109_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_10_gram29_run0 0 0 2 3 (72964231170354) false).map Grid.toRows)
private def box12109_10_gram29_left : Option (Grid 12) := box12109_10_gram29_leftRows.map Grid.ofRows
private theorem box12109_10_gram29_left_eq : splitChild? row12109Orientation.signs box12109_10_gram29_run0 0 0 2 3 (72964231170354) false = box12109_10_gram29_left := by decide +kernel

private def box12109_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_10_gram29_run0 0 0 2 3 (72964231170354) true).map Grid.toRows)
private def box12109_10_gram29_right : Option (Grid 12) := box12109_10_gram29_rightRows.map Grid.ofRows
private theorem box12109_10_gram29_right_eq : splitChild? row12109Orientation.signs box12109_10_gram29_run0 0 0 2 3 (72964231170354) true = box12109_10_gram29_right := by decide +kernel

private def box12109_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_10_gram29_left.bind (run row12109Orientation.signs 28 0x21b7b296b985b15454a37283b4a295825482b962927142714321728572a4b1a4b4a243a2427175a94297b1a5958292717283a25351322130))).map Grid.toRows)
private def box12109_10_gram30_run0 : Option (Grid 12) := box12109_10_gram30_run0Rows.map Grid.ofRows
private theorem box12109_10_gram30_run0_eq : (box12109_10_gram29_left.bind (run row12109Orientation.signs 28 0x21b7b296b985b15454a37283b4a295825482b962927142714321728572a4b1a4b4a243a2427175a94297b1a5958292717283a25351322130)) = box12109_10_gram30_run0 := by decide +kernel

private theorem box12109_10_gram30_run : box12109_10_gram29_left.bind (run row12109Orientation.signs 28 0x21b7b296b985b15454a37283b4a295825482b962927142714321728572a4b1a4b4a243a2427175a94297b1a5958292717283a25351322130) = box12109_10_gram30_run0 :=
  box12109_10_gram30_run0_eq

def box12109_10_gram30 : Tree 12 := .close 28 0x21b7b296b985b15454a37283b4a295825482b962927142714321728572a4b1a4b4a243a2427175a94297b1a5958292717283a25351322130
private theorem box12109_10_gram30_checked : box12109_10_gram30.checkToFrom row12109Orientation.signs (fun _ => false) box12109_10_gram29_left = true :=
  Tree.checkToFrom_close_eq box12109_10_gram30_run (by decide +kernel)

private def box12109_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_10_gram29_right.bind (run row12109Orientation.signs 11 0x972192b6b98572a49582927142714297728392712130))).map Grid.toRows)
private def box12109_10_gram31_run0 : Option (Grid 12) := box12109_10_gram31_run0Rows.map Grid.ofRows
private theorem box12109_10_gram31_run0_eq : (box12109_10_gram29_right.bind (run row12109Orientation.signs 11 0x972192b6b98572a49582927142714297728392712130)) = box12109_10_gram31_run0 := by decide +kernel

private theorem box12109_10_gram31_run : box12109_10_gram29_right.bind (run row12109Orientation.signs 11 0x972192b6b98572a49582927142714297728392712130) = box12109_10_gram31_run0 :=
  box12109_10_gram31_run0_eq

def box12109_10_gram31 : Tree 12 := .close 11 0x972192b6b98572a49582927142714297728392712130
private theorem box12109_10_gram31_checked : box12109_10_gram31.checkToFrom row12109Orientation.signs (fun _ => false) box12109_10_gram29_right = true :=
  Tree.checkToFrom_close_eq box12109_10_gram31_run (by decide +kernel)

def box12109_10_gram29 : Tree 12 := .split 3 0xb28572857283 2 3 (72964231170354) box12109_10_gram30 box12109_10_gram31
private theorem box12109_10_gram29_checked : box12109_10_gram29.checkToFrom row12109Orientation.signs (fun _ => false) box12109_10_gram28_left = true :=
  Tree.checkToFrom_split_eq box12109_10_gram29_run box12109_10_gram29_left_eq box12109_10_gram29_right_eq box12109_10_gram30_checked box12109_10_gram31_checked

private def box12109_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_10_gram28_right.bind (run row12109Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12109_10_gram32_run0 : Option (Grid 12) := box12109_10_gram32_run0Rows.map Grid.ofRows
private theorem box12109_10_gram32_run0_eq : (box12109_10_gram28_right.bind (run row12109Orientation.signs 1 0x6582)) = box12109_10_gram32_run0 := by decide +kernel

private theorem box12109_10_gram32_run : box12109_10_gram28_right.bind (run row12109Orientation.signs 1 0x6582) = box12109_10_gram32_run0 :=
  box12109_10_gram32_run0_eq

private def box12109_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_10_gram32_run0 0 0 2 3 (72964231170354) false).map Grid.toRows)
private def box12109_10_gram32_left : Option (Grid 12) := box12109_10_gram32_leftRows.map Grid.ofRows
private theorem box12109_10_gram32_left_eq : splitChild? row12109Orientation.signs box12109_10_gram32_run0 0 0 2 3 (72964231170354) false = box12109_10_gram32_left := by decide +kernel

private def box12109_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_10_gram32_run0 0 0 2 3 (72964231170354) true).map Grid.toRows)
private def box12109_10_gram32_right : Option (Grid 12) := box12109_10_gram32_rightRows.map Grid.ofRows
private theorem box12109_10_gram32_right_eq : splitChild? row12109Orientation.signs box12109_10_gram32_run0 0 0 2 3 (72964231170354) true = box12109_10_gram32_right := by decide +kernel

private def box12109_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_10_gram32_left.bind (run row12109Orientation.signs 8 0x842184a742a742977283a83281329271))).map Grid.toRows)
private def box12109_10_gram33_run0 : Option (Grid 12) := box12109_10_gram33_run0Rows.map Grid.ofRows
private theorem box12109_10_gram33_run0_eq : (box12109_10_gram32_left.bind (run row12109Orientation.signs 8 0x842184a742a742977283a83281329271)) = box12109_10_gram33_run0 := by decide +kernel

private theorem box12109_10_gram33_run : box12109_10_gram32_left.bind (run row12109Orientation.signs 8 0x842184a742a742977283a83281329271) = box12109_10_gram33_run0 :=
  box12109_10_gram33_run0_eq

def box12109_10_gram33 : Tree 12 := .close 8 0x842184a742a742977283a83281329271
private theorem box12109_10_gram33_checked : box12109_10_gram33.checkToFrom row12109Orientation.signs (fun _ => false) box12109_10_gram32_left = true :=
  Tree.checkToFrom_close_eq box12109_10_gram33_run (by decide +kernel)

private def box12109_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_10_gram32_right.bind (run row12109Orientation.signs 12 0x716276817281862161949174718391826152813251322130))).map Grid.toRows)
private def box12109_10_gram34_run0 : Option (Grid 12) := box12109_10_gram34_run0Rows.map Grid.ofRows
private theorem box12109_10_gram34_run0_eq : (box12109_10_gram32_right.bind (run row12109Orientation.signs 12 0x716276817281862161949174718391826152813251322130)) = box12109_10_gram34_run0 := by decide +kernel

private theorem box12109_10_gram34_run : box12109_10_gram32_right.bind (run row12109Orientation.signs 12 0x716276817281862161949174718391826152813251322130) = box12109_10_gram34_run0 :=
  box12109_10_gram34_run0_eq

def box12109_10_gram34 : Tree 12 := .close 12 0x716276817281862161949174718391826152813251322130
private theorem box12109_10_gram34_checked : box12109_10_gram34.checkToFrom row12109Orientation.signs (fun _ => false) box12109_10_gram32_right = true :=
  Tree.checkToFrom_close_eq box12109_10_gram34_run (by decide +kernel)

def box12109_10_gram32 : Tree 12 := .split 1 0x6582 2 3 (72964231170354) box12109_10_gram33 box12109_10_gram34
private theorem box12109_10_gram32_checked : box12109_10_gram32.checkToFrom row12109Orientation.signs (fun _ => false) box12109_10_gram28_right = true :=
  Tree.checkToFrom_split_eq box12109_10_gram32_run box12109_10_gram32_left_eq box12109_10_gram32_right_eq box12109_10_gram33_checked box12109_10_gram34_checked

def box12109_10_gram28 : Tree 12 := .split 3 0x51a4a1322130 2 8 (-93197953583197) box12109_10_gram29 box12109_10_gram32
private theorem box12109_10_gram28_checked : box12109_10_gram28.checkToFrom row12109Orientation.signs (fun _ => false) box12109_10_gram22_right = true :=
  Tree.checkToFrom_split_eq box12109_10_gram28_run box12109_10_gram28_left_eq box12109_10_gram28_right_eq box12109_10_gram29_checked box12109_10_gram32_checked

def box12109_10_gram22 : Tree 12 := .split 3 0xa253a2857285 2 3 (56778060401653) box12109_10_gram23 box12109_10_gram28
private theorem box12109_10_gram22_checked : box12109_10_gram22.checkToFrom row12109Orientation.signs (fun _ => false) box12109_10_gram21_left = true :=
  Tree.checkToFrom_split_eq box12109_10_gram22_run box12109_10_gram22_left_eq box12109_10_gram22_right_eq box12109_10_gram23_checked box12109_10_gram28_checked

private def box12109_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_10_gram21_right.bind (run row12109Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12109_10_gram35_run0 : Option (Grid 12) := box12109_10_gram35_run0Rows.map Grid.ofRows
private theorem box12109_10_gram35_run0_eq : (box12109_10_gram21_right.bind (run row12109Orientation.signs 1 0x4285)) = box12109_10_gram35_run0 := by decide +kernel

private theorem box12109_10_gram35_run : box12109_10_gram21_right.bind (run row12109Orientation.signs 1 0x4285) = box12109_10_gram35_run0 :=
  box12109_10_gram35_run0_eq

private def box12109_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_10_gram35_run0 0 0 2 3 (56778060401653) false).map Grid.toRows)
private def box12109_10_gram35_left : Option (Grid 12) := box12109_10_gram35_leftRows.map Grid.ofRows
private theorem box12109_10_gram35_left_eq : splitChild? row12109Orientation.signs box12109_10_gram35_run0 0 0 2 3 (56778060401653) false = box12109_10_gram35_left := by decide +kernel

private def box12109_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_10_gram35_run0 0 0 2 3 (56778060401653) true).map Grid.toRows)
private def box12109_10_gram35_right : Option (Grid 12) := box12109_10_gram35_rightRows.map Grid.ofRows
private theorem box12109_10_gram35_right_eq : splitChild? row12109Orientation.signs box12109_10_gram35_run0 0 0 2 3 (56778060401653) true = box12109_10_gram35_right := by decide +kernel

private def box12109_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_10_gram35_left.bind (run row12109Orientation.signs 10 0xb296b2839283b3a893a8b9a7b8a7a987a832a253))).map Grid.toRows)
private def box12109_10_gram36_run0 : Option (Grid 12) := box12109_10_gram36_run0Rows.map Grid.ofRows
private theorem box12109_10_gram36_run0_eq : (box12109_10_gram35_left.bind (run row12109Orientation.signs 10 0xb296b2839283b3a893a8b9a7b8a7a987a832a253)) = box12109_10_gram36_run0 := by decide +kernel

private theorem box12109_10_gram36_run : box12109_10_gram35_left.bind (run row12109Orientation.signs 10 0xb296b2839283b3a893a8b9a7b8a7a987a832a253) = box12109_10_gram36_run0 :=
  box12109_10_gram36_run0_eq

def box12109_10_gram36 : Tree 12 := .close 10 0xb296b2839283b3a893a8b9a7b8a7a987a832a253
private theorem box12109_10_gram36_checked : box12109_10_gram36.checkToFrom row12109Orientation.signs (fun _ => false) box12109_10_gram35_left = true :=
  Tree.checkToFrom_close_eq box12109_10_gram36_run (by decide +kernel)

private def box12109_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_10_gram35_right.bind (run row12109Orientation.signs 11 0x43214297428543817281842142978132927172302130))).map Grid.toRows)
private def box12109_10_gram37_run0 : Option (Grid 12) := box12109_10_gram37_run0Rows.map Grid.ofRows
private theorem box12109_10_gram37_run0_eq : (box12109_10_gram35_right.bind (run row12109Orientation.signs 11 0x43214297428543817281842142978132927172302130)) = box12109_10_gram37_run0 := by decide +kernel

private theorem box12109_10_gram37_run : box12109_10_gram35_right.bind (run row12109Orientation.signs 11 0x43214297428543817281842142978132927172302130) = box12109_10_gram37_run0 :=
  box12109_10_gram37_run0_eq

def box12109_10_gram37 : Tree 12 := .close 11 0x43214297428543817281842142978132927172302130
private theorem box12109_10_gram37_checked : box12109_10_gram37.checkToFrom row12109Orientation.signs (fun _ => false) box12109_10_gram35_right = true :=
  Tree.checkToFrom_close_eq box12109_10_gram37_run (by decide +kernel)

def box12109_10_gram35 : Tree 12 := .split 1 0x4285 2 3 (56778060401653) box12109_10_gram36 box12109_10_gram37
private theorem box12109_10_gram35_checked : box12109_10_gram35.checkToFrom row12109Orientation.signs (fun _ => false) box12109_10_gram21_right = true :=
  Tree.checkToFrom_split_eq box12109_10_gram35_run box12109_10_gram35_left_eq box12109_10_gram35_right_eq box12109_10_gram36_checked box12109_10_gram37_checked

def box12109_10_gram21 : Tree 12 := .split 1 0x72a3 2 8 (-70267208676881) box12109_10_gram22 box12109_10_gram35
private theorem box12109_10_gram21_checked : box12109_10_gram21.checkToFrom row12109Orientation.signs (fun _ => false) box12109_10_gram20_left = true :=
  Tree.checkToFrom_split_eq box12109_10_gram21_run box12109_10_gram21_left_eq box12109_10_gram21_right_eq box12109_10_gram22_checked box12109_10_gram35_checked

private def box12109_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_10_gram20_right.bind (run row12109Orientation.signs 22 0xb9859571752151327291321051a4a132a25321303210a2977291927121303210213032102130321072302130))).map Grid.toRows)
private def box12109_10_gram38_run0 : Option (Grid 12) := box12109_10_gram38_run0Rows.map Grid.ofRows
private theorem box12109_10_gram38_run0_eq : (box12109_10_gram20_right.bind (run row12109Orientation.signs 22 0xb9859571752151327291321051a4a132a25321303210a2977291927121303210213032102130321072302130)) = box12109_10_gram38_run0 := by decide +kernel

private theorem box12109_10_gram38_run : box12109_10_gram20_right.bind (run row12109Orientation.signs 22 0xb9859571752151327291321051a4a132a25321303210a2977291927121303210213032102130321072302130) = box12109_10_gram38_run0 :=
  box12109_10_gram38_run0_eq

private def box12109_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_10_gram38_run0 0 0 2 8 (-70267208676881) false).map Grid.toRows)
private def box12109_10_gram38_left : Option (Grid 12) := box12109_10_gram38_leftRows.map Grid.ofRows
private theorem box12109_10_gram38_left_eq : splitChild? row12109Orientation.signs box12109_10_gram38_run0 0 0 2 8 (-70267208676881) false = box12109_10_gram38_left := by decide +kernel

private def box12109_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_10_gram38_run0 0 0 2 8 (-70267208676881) true).map Grid.toRows)
private def box12109_10_gram38_right : Option (Grid 12) := box12109_10_gram38_rightRows.map Grid.ofRows
private theorem box12109_10_gram38_right_eq : splitChild? row12109Orientation.signs box12109_10_gram38_run0 0 0 2 8 (-70267208676881) true = box12109_10_gram38_right := by decide +kernel

private def box12109_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_10_gram38_left.bind (run row12109Orientation.signs 21 0xb274b453724374a2b37243525432729142714297b2969174b962915271329271b296b285728392717251))).map Grid.toRows)
private def box12109_10_gram39_run0 : Option (Grid 12) := box12109_10_gram39_run0Rows.map Grid.ofRows
private theorem box12109_10_gram39_run0_eq : (box12109_10_gram38_left.bind (run row12109Orientation.signs 21 0xb274b453724374a2b37243525432729142714297b2969174b962915271329271b296b285728392717251)) = box12109_10_gram39_run0 := by decide +kernel

private theorem box12109_10_gram39_run : box12109_10_gram38_left.bind (run row12109Orientation.signs 21 0xb274b453724374a2b37243525432729142714297b2969174b962915271329271b296b285728392717251) = box12109_10_gram39_run0 :=
  box12109_10_gram39_run0_eq

def box12109_10_gram39 : Tree 12 := .close 21 0xb274b453724374a2b37243525432729142714297b2969174b962915271329271b296b285728392717251
private theorem box12109_10_gram39_checked : box12109_10_gram39.checkToFrom row12109Orientation.signs (fun _ => false) box12109_10_gram38_left = true :=
  Tree.checkToFrom_close_eq box12109_10_gram39_run (by decide +kernel)

private def box12109_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_10_gram38_right.bind (run row12109Orientation.signs 7 0x842184a742a742977283a8328132))).map Grid.toRows)
private def box12109_10_gram40_run0 : Option (Grid 12) := box12109_10_gram40_run0Rows.map Grid.ofRows
private theorem box12109_10_gram40_run0_eq : (box12109_10_gram38_right.bind (run row12109Orientation.signs 7 0x842184a742a742977283a8328132)) = box12109_10_gram40_run0 := by decide +kernel

private theorem box12109_10_gram40_run : box12109_10_gram38_right.bind (run row12109Orientation.signs 7 0x842184a742a742977283a8328132) = box12109_10_gram40_run0 :=
  box12109_10_gram40_run0_eq

def box12109_10_gram40 : Tree 12 := .close 7 0x842184a742a742977283a8328132
private theorem box12109_10_gram40_checked : box12109_10_gram40.checkToFrom row12109Orientation.signs (fun _ => false) box12109_10_gram38_right = true :=
  Tree.checkToFrom_close_eq box12109_10_gram40_run (by decide +kernel)

def box12109_10_gram38 : Tree 12 := .split 22 0xb9859571752151327291321051a4a132a25321303210a2977291927121303210213032102130321072302130 2 8 (-70267208676881) box12109_10_gram39 box12109_10_gram40
private theorem box12109_10_gram38_checked : box12109_10_gram38.checkToFrom row12109Orientation.signs (fun _ => false) box12109_10_gram20_right = true :=
  Tree.checkToFrom_split_eq box12109_10_gram38_run box12109_10_gram38_left_eq box12109_10_gram38_right_eq box12109_10_gram39_checked box12109_10_gram40_checked

def box12109_10_gram20 : Tree 12 := .split 1 0x4285 2 3 (89150401939056) box12109_10_gram21 box12109_10_gram38
private theorem box12109_10_gram20_checked : box12109_10_gram20.checkToFrom row12109Orientation.signs (fun _ => false) box12109_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box12109_10_gram20_run box12109_10_gram20_left_eq box12109_10_gram20_right_eq box12109_10_gram21_checked box12109_10_gram38_checked

def box12109_10_gram0 : Tree 12 := .split 5 0x75b8a8976497a8b59174 2 8 (-116128698489512) box12109_10_gram1 box12109_10_gram20
private theorem box12109_10_gram0_checked : box12109_10_gram0.checkToFrom row12109Orientation.signs (fun _ => false) box12109_10_start = true :=
  Tree.checkToFrom_split_eq box12109_10_gram0_run box12109_10_gram0_left_eq box12109_10_gram0_right_eq box12109_10_gram1_checked box12109_10_gram20_checked

def box12109_10 : CoherenceTree 12 := .box box12109_10_gram0

theorem box12109_10_checked : box12109_10.withAngles row12109Pattern row12109Orientation.signs row12109Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12109Pattern) (s := row12109Orientation.signs) (cuts := row12109Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box12109_10_gram0)
    box12109_10_start_eq box12109_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
