module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box11.Bounds

/-! # Gram checks for row 27031 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram2_left.bind (run row27031Orientation.signs 1 0x7120))).map Grid.toRows)
private def box27031_11_gram3_run0 : Option (Grid 12) := box27031_11_gram3_run0Rows.map Grid.ofRows
private theorem box27031_11_gram3_run0_eq : (box27031_11_gram2_left.bind (run row27031Orientation.signs 1 0x7120)) = box27031_11_gram3_run0 := by decide +kernel

private theorem box27031_11_gram3_run : box27031_11_gram2_left.bind (run row27031Orientation.signs 1 0x7120) = box27031_11_gram3_run0 :=
  box27031_11_gram3_run0_eq

private def box27031_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram3_run0 0 0 4 7 (-116858542213403) false).map Grid.toRows)
private def box27031_11_gram3_left : Option (Grid 12) := box27031_11_gram3_leftRows.map Grid.ofRows
private theorem box27031_11_gram3_left_eq : splitChild? row27031Orientation.signs box27031_11_gram3_run0 0 0 4 7 (-116858542213403) false = box27031_11_gram3_left := by decide +kernel

private def box27031_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram3_run0 0 0 4 7 (-116858542213403) true).map Grid.toRows)
private def box27031_11_gram3_right : Option (Grid 12) := box27031_11_gram3_rightRows.map Grid.ofRows
private theorem box27031_11_gram3_right_eq : splitChild? row27031Orientation.signs box27031_11_gram3_run0 0 0 4 7 (-116858542213403) true = box27031_11_gram3_right := by decide +kernel

private theorem box27031_11_gram4_run : box27031_11_gram3_left.bind (run row27031Orientation.signs 0 0x0) = box27031_11_gram3_left :=
  run_from_zero row27031Orientation.signs 0 box27031_11_gram3_left

private def box27031_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram3_left 0 0 0 10 (-161436592998150) false).map Grid.toRows)
private def box27031_11_gram4_left : Option (Grid 12) := box27031_11_gram4_leftRows.map Grid.ofRows
private theorem box27031_11_gram4_left_eq : splitChild? row27031Orientation.signs box27031_11_gram3_left 0 0 0 10 (-161436592998150) false = box27031_11_gram4_left := by decide +kernel

private def box27031_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram3_left 0 0 0 10 (-161436592998150) true).map Grid.toRows)
private def box27031_11_gram4_right : Option (Grid 12) := box27031_11_gram4_rightRows.map Grid.ofRows
private theorem box27031_11_gram4_right_eq : splitChild? row27031Orientation.signs box27031_11_gram3_left 0 0 0 10 (-161436592998150) true = box27031_11_gram4_right := by decide +kernel

private def box27031_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram4_left.bind (run row27031Orientation.signs 11 0x4231a35021303210423021303210215050a1a130a410))).map Grid.toRows)
private def box27031_11_gram5_run0 : Option (Grid 12) := box27031_11_gram5_run0Rows.map Grid.ofRows
private theorem box27031_11_gram5_run0_eq : (box27031_11_gram4_left.bind (run row27031Orientation.signs 11 0x4231a35021303210423021303210215050a1a130a410)) = box27031_11_gram5_run0 := by decide +kernel

private theorem box27031_11_gram5_run : box27031_11_gram4_left.bind (run row27031Orientation.signs 11 0x4231a35021303210423021303210215050a1a130a410) = box27031_11_gram5_run0 :=
  box27031_11_gram5_run0_eq

private def box27031_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram5_run0 0 0 0 7 (71177256309250) false).map Grid.toRows)
private def box27031_11_gram5_left : Option (Grid 12) := box27031_11_gram5_leftRows.map Grid.ofRows
private theorem box27031_11_gram5_left_eq : splitChild? row27031Orientation.signs box27031_11_gram5_run0 0 0 0 7 (71177256309250) false = box27031_11_gram5_left := by decide +kernel

private def box27031_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram5_run0 0 0 0 7 (71177256309250) true).map Grid.toRows)
private def box27031_11_gram5_right : Option (Grid 12) := box27031_11_gram5_rightRows.map Grid.ofRows
private theorem box27031_11_gram5_right_eq : splitChild? row27031Orientation.signs box27031_11_gram5_run0 0 0 0 7 (71177256309250) true = box27031_11_gram5_right := by decide +kernel

private def box27031_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram5_left.bind (run row27031Orientation.signs 32 0x746276426451425154315321647054707450764075402140213075206420542052a742a761a5a25360727652a3527052605250a16451a43154314231532175a0a27074503250a1307520a320541061a521a5a253a072a652a352705250a154315321a13021307520a320a253a352a350325052a721a550a175a0a270a130))).map Grid.toRows)
private def box27031_11_gram6_run0 : Option (Grid 12) := box27031_11_gram6_run0Rows.map Grid.ofRows
private theorem box27031_11_gram6_run0_eq : (box27031_11_gram5_left.bind (run row27031Orientation.signs 32 0x746276426451425154315321647054707450764075402140213075206420542052a742a761a5a25360727652a3527052605250a16451a43154314231532175a0a27074503250a1307520a320541061a521a5a253a072a652a352705250a154315321a13021307520a320a253a352a350325052a721a550a175a0a270a130)) = box27031_11_gram6_run0 := by decide +kernel

private def box27031_11_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram6_run0.bind (run row27031Orientation.signs 31 0x746276426451425154315321647054707450764075402140213075206420542052a742a761a5a25360727652a3527052605250a16451a431543142315321))).map Grid.toRows)
private def box27031_11_gram6_run32 : Option (Grid 12) := box27031_11_gram6_run32Rows.map Grid.ofRows
private theorem box27031_11_gram6_run32_eq : (box27031_11_gram6_run0.bind (run row27031Orientation.signs 31 0x746276426451425154315321647054707450764075402140213075206420542052a742a761a5a25360727652a3527052605250a16451a431543142315321)) = box27031_11_gram6_run32 := by decide +kernel

private theorem box27031_11_gram6_run : box27031_11_gram5_left.bind (run row27031Orientation.signs 63 0x746276426451425154315321647054707450764075402140213075206420542052a742a761a5a25360727652a3527052605250a16451a43154314231532175a0a27074503250a1307520a320541061a521a5a253a072a652a352705250a154315321a13021307520a320a253a352a350325052a721a550a175a0a270a130) = box27031_11_gram6_run32 :=
  run_from_eq row27031Orientation.signs 32 31 0x746276426451425154315321647054707450764075402140213075206420542052a742a761a5a25360727652a3527052605250a16451a43154314231532175a0a27074503250a1307520a320541061a521a5a253a072a652a352705250a154315321a13021307520a320a253a352a350325052a721a550a175a0a270a130 box27031_11_gram6_run0_eq (box27031_11_gram6_run32_eq)

def box27031_11_gram6 : Tree 12 := .close 63 0x746276426451425154315321647054707450764075402140213075206420542052a742a761a5a25360727652a3527052605250a16451a43154314231532175a0a27074503250a1307520a320541061a521a5a253a072a652a352705250a154315321a13021307520a320a253a352a350325052a721a550a175a0a270a130
private theorem box27031_11_gram6_checked : box27031_11_gram6.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram6_run (by decide +kernel)

private def box27031_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram5_right.bind (run row27031Orientation.signs 7 0x213032502150521050a1a431a130))).map Grid.toRows)
private def box27031_11_gram7_run0 : Option (Grid 12) := box27031_11_gram7_run0Rows.map Grid.ofRows
private theorem box27031_11_gram7_run0_eq : (box27031_11_gram5_right.bind (run row27031Orientation.signs 7 0x213032502150521050a1a431a130)) = box27031_11_gram7_run0 := by decide +kernel

private theorem box27031_11_gram7_run : box27031_11_gram5_right.bind (run row27031Orientation.signs 7 0x213032502150521050a1a431a130) = box27031_11_gram7_run0 :=
  box27031_11_gram7_run0_eq

private def box27031_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram7_run0 0 0 4 7 (-162539828117555) false).map Grid.toRows)
private def box27031_11_gram7_left : Option (Grid 12) := box27031_11_gram7_leftRows.map Grid.ofRows
private theorem box27031_11_gram7_left_eq : splitChild? row27031Orientation.signs box27031_11_gram7_run0 0 0 4 7 (-162539828117555) false = box27031_11_gram7_left := by decide +kernel

private def box27031_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram7_run0 0 0 4 7 (-162539828117555) true).map Grid.toRows)
private def box27031_11_gram7_right : Option (Grid 12) := box27031_11_gram7_rightRows.map Grid.ofRows
private theorem box27031_11_gram7_right_eq : splitChild? row27031Orientation.signs box27031_11_gram7_run0 0 0 4 7 (-162539828117555) true = box27031_11_gram7_right := by decide +kernel

private def box27031_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram7_left.bind (run row27031Orientation.signs 8 0x31202140421021433240421042a7a210))).map Grid.toRows)
private def box27031_11_gram8_run0 : Option (Grid 12) := box27031_11_gram8_run0Rows.map Grid.ofRows
private theorem box27031_11_gram8_run0_eq : (box27031_11_gram7_left.bind (run row27031Orientation.signs 8 0x31202140421021433240421042a7a210)) = box27031_11_gram8_run0 := by decide +kernel

private theorem box27031_11_gram8_run : box27031_11_gram7_left.bind (run row27031Orientation.signs 8 0x31202140421021433240421042a7a210) = box27031_11_gram8_run0 :=
  box27031_11_gram8_run0_eq

def box27031_11_gram8 : Tree 12 := .close 8 0x31202140421021433240421042a7a210
private theorem box27031_11_gram8_checked : box27031_11_gram8.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram8_run (by decide +kernel)

private def box27031_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram7_right.bind (run row27031Orientation.signs 5 0x742042a74270a2104210))).map Grid.toRows)
private def box27031_11_gram9_run0 : Option (Grid 12) := box27031_11_gram9_run0Rows.map Grid.ofRows
private theorem box27031_11_gram9_run0_eq : (box27031_11_gram7_right.bind (run row27031Orientation.signs 5 0x742042a74270a2104210)) = box27031_11_gram9_run0 := by decide +kernel

private theorem box27031_11_gram9_run : box27031_11_gram7_right.bind (run row27031Orientation.signs 5 0x742042a74270a2104210) = box27031_11_gram9_run0 :=
  box27031_11_gram9_run0_eq

def box27031_11_gram9 : Tree 12 := .close 5 0x742042a74270a2104210
private theorem box27031_11_gram9_checked : box27031_11_gram9.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram9_run (by decide +kernel)

def box27031_11_gram7 : Tree 12 := .split 7 0x213032502150521050a1a431a130 4 7 (-162539828117555) box27031_11_gram8 box27031_11_gram9
private theorem box27031_11_gram7_checked : box27031_11_gram7.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram7_run box27031_11_gram7_left_eq box27031_11_gram7_right_eq box27031_11_gram8_checked box27031_11_gram9_checked

def box27031_11_gram5 : Tree 12 := .split 11 0x4231a35021303210423021303210215050a1a130a410 0 7 (71177256309250) box27031_11_gram6 box27031_11_gram7
private theorem box27031_11_gram5_checked : box27031_11_gram5.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram5_run box27031_11_gram5_left_eq box27031_11_gram5_right_eq box27031_11_gram6_checked box27031_11_gram7_checked

private theorem box27031_11_gram10_run : box27031_11_gram4_right.bind (run row27031Orientation.signs 0 0x0) = box27031_11_gram4_right :=
  run_from_zero row27031Orientation.signs 0 box27031_11_gram4_right

private def box27031_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram4_right 0 0 0 7 (71177256309250) false).map Grid.toRows)
private def box27031_11_gram10_left : Option (Grid 12) := box27031_11_gram10_leftRows.map Grid.ofRows
private theorem box27031_11_gram10_left_eq : splitChild? row27031Orientation.signs box27031_11_gram4_right 0 0 0 7 (71177256309250) false = box27031_11_gram10_left := by decide +kernel

private def box27031_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram4_right 0 0 0 7 (71177256309250) true).map Grid.toRows)
private def box27031_11_gram10_right : Option (Grid 12) := box27031_11_gram10_rightRows.map Grid.ofRows
private theorem box27031_11_gram10_right_eq : splitChild? row27031Orientation.signs box27031_11_gram4_right 0 0 0 7 (71177256309250) true = box27031_11_gram10_right := by decide +kernel

private theorem box27031_11_gram11_run : box27031_11_gram10_left.bind (run row27031Orientation.signs 0 0x0) = box27031_11_gram10_left :=
  run_from_zero row27031Orientation.signs 0 box27031_11_gram10_left

private def box27031_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram10_left 0 0 4 7 (-162539828117555) false).map Grid.toRows)
private def box27031_11_gram11_left : Option (Grid 12) := box27031_11_gram11_leftRows.map Grid.ofRows
private theorem box27031_11_gram11_left_eq : splitChild? row27031Orientation.signs box27031_11_gram10_left 0 0 4 7 (-162539828117555) false = box27031_11_gram11_left := by decide +kernel

private def box27031_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram10_left 0 0 4 7 (-162539828117555) true).map Grid.toRows)
private def box27031_11_gram11_right : Option (Grid 12) := box27031_11_gram11_rightRows.map Grid.ofRows
private theorem box27031_11_gram11_right_eq : splitChild? row27031Orientation.signs box27031_11_gram10_left 0 0 4 7 (-162539828117555) true = box27031_11_gram11_right := by decide +kernel

private def box27031_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram11_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_11_gram12_run0 : Option (Grid 12) := box27031_11_gram12_run0Rows.map Grid.ofRows
private theorem box27031_11_gram12_run0_eq : (box27031_11_gram11_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_11_gram12_run0 := by decide +kernel

private theorem box27031_11_gram12_run : box27031_11_gram11_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_11_gram12_run0 :=
  box27031_11_gram12_run0_eq

private def box27031_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram12_run0 0 0 0 10 (-138044332486372) false).map Grid.toRows)
private def box27031_11_gram12_left : Option (Grid 12) := box27031_11_gram12_leftRows.map Grid.ofRows
private theorem box27031_11_gram12_left_eq : splitChild? row27031Orientation.signs box27031_11_gram12_run0 0 0 0 10 (-138044332486372) false = box27031_11_gram12_left := by decide +kernel

private def box27031_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram12_run0 0 0 0 10 (-138044332486372) true).map Grid.toRows)
private def box27031_11_gram12_right : Option (Grid 12) := box27031_11_gram12_rightRows.map Grid.ofRows
private theorem box27031_11_gram12_right_eq : splitChild? row27031Orientation.signs box27031_11_gram12_run0 0 0 0 10 (-138044332486372) true = box27031_11_gram12_right := by decide +kernel

private def box27031_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram12_left.bind (run row27031Orientation.signs 1 0xa130))).map Grid.toRows)
private def box27031_11_gram13_run0 : Option (Grid 12) := box27031_11_gram13_run0Rows.map Grid.ofRows
private theorem box27031_11_gram13_run0_eq : (box27031_11_gram12_left.bind (run row27031Orientation.signs 1 0xa130)) = box27031_11_gram13_run0 := by decide +kernel

private theorem box27031_11_gram13_run : box27031_11_gram12_left.bind (run row27031Orientation.signs 1 0xa130) = box27031_11_gram13_run0 :=
  box27031_11_gram13_run0_eq

private def box27031_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram13_run0 0 0 0 7 (48336613357174) false).map Grid.toRows)
private def box27031_11_gram13_left : Option (Grid 12) := box27031_11_gram13_leftRows.map Grid.ofRows
private theorem box27031_11_gram13_left_eq : splitChild? row27031Orientation.signs box27031_11_gram13_run0 0 0 0 7 (48336613357174) false = box27031_11_gram13_left := by decide +kernel

private def box27031_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram13_run0 0 0 0 7 (48336613357174) true).map Grid.toRows)
private def box27031_11_gram13_right : Option (Grid 12) := box27031_11_gram13_rightRows.map Grid.ofRows
private theorem box27031_11_gram13_right_eq : splitChild? row27031Orientation.signs box27031_11_gram13_run0 0 0 0 7 (48336613357174) true = box27031_11_gram13_right := by decide +kernel

private def box27031_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram13_left.bind (run row27031Orientation.signs 2 0x20a5a270))).map Grid.toRows)
private def box27031_11_gram14_run0 : Option (Grid 12) := box27031_11_gram14_run0Rows.map Grid.ofRows
private theorem box27031_11_gram14_run0_eq : (box27031_11_gram13_left.bind (run row27031Orientation.signs 2 0x20a5a270)) = box27031_11_gram14_run0 := by decide +kernel

private theorem box27031_11_gram14_run : box27031_11_gram13_left.bind (run row27031Orientation.signs 2 0x20a5a270) = box27031_11_gram14_run0 :=
  box27031_11_gram14_run0_eq

def box27031_11_gram14 : Tree 12 := .close 2 0x20a5a270
private theorem box27031_11_gram14_checked : box27031_11_gram14.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram13_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram14_run (by decide +kernel)

private def box27031_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram13_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_11_gram15_run0 : Option (Grid 12) := box27031_11_gram15_run0Rows.map Grid.ofRows
private theorem box27031_11_gram15_run0_eq : (box27031_11_gram13_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_11_gram15_run0 := by decide +kernel

private theorem box27031_11_gram15_run : box27031_11_gram13_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_11_gram15_run0 :=
  box27031_11_gram15_run0_eq

private def box27031_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram15_run0 0 0 4 7 (-185380471069631) false).map Grid.toRows)
private def box27031_11_gram15_left : Option (Grid 12) := box27031_11_gram15_leftRows.map Grid.ofRows
private theorem box27031_11_gram15_left_eq : splitChild? row27031Orientation.signs box27031_11_gram15_run0 0 0 4 7 (-185380471069631) false = box27031_11_gram15_left := by decide +kernel

private def box27031_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram15_run0 0 0 4 7 (-185380471069631) true).map Grid.toRows)
private def box27031_11_gram15_right : Option (Grid 12) := box27031_11_gram15_rightRows.map Grid.ofRows
private theorem box27031_11_gram15_right_eq : splitChild? row27031Orientation.signs box27031_11_gram15_run0 0 0 4 7 (-185380471069631) true = box27031_11_gram15_right := by decide +kernel

private def box27031_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram15_left.bind (run row27031Orientation.signs 7 0xa752754154a0a4707140a4977194))).map Grid.toRows)
private def box27031_11_gram16_run0 : Option (Grid 12) := box27031_11_gram16_run0Rows.map Grid.ofRows
private theorem box27031_11_gram16_run0_eq : (box27031_11_gram15_left.bind (run row27031Orientation.signs 7 0xa752754154a0a4707140a4977194)) = box27031_11_gram16_run0 := by decide +kernel

private theorem box27031_11_gram16_run : box27031_11_gram15_left.bind (run row27031Orientation.signs 7 0xa752754154a0a4707140a4977194) = box27031_11_gram16_run0 :=
  box27031_11_gram16_run0_eq

def box27031_11_gram16 : Tree 12 := .close 7 0xa752754154a0a4707140a4977194
private theorem box27031_11_gram16_checked : box27031_11_gram16.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram15_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram16_run (by decide +kernel)

private def box27031_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram15_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_11_gram17_run0 : Option (Grid 12) := box27031_11_gram17_run0Rows.map Grid.ofRows
private theorem box27031_11_gram17_run0_eq : (box27031_11_gram15_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_11_gram17_run0 := by decide +kernel

private theorem box27031_11_gram17_run : box27031_11_gram15_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_11_gram17_run0 :=
  box27031_11_gram17_run0_eq

def box27031_11_gram17 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_11_gram17_checked : box27031_11_gram17.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram15_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram17_run (by decide +kernel)

def box27031_11_gram15 : Tree 12 := .split 1 0xa270 4 7 (-185380471069631) box27031_11_gram16 box27031_11_gram17
private theorem box27031_11_gram15_checked : box27031_11_gram15.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram13_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram15_run box27031_11_gram15_left_eq box27031_11_gram15_right_eq box27031_11_gram16_checked box27031_11_gram17_checked

def box27031_11_gram13 : Tree 12 := .split 1 0xa130 0 7 (48336613357174) box27031_11_gram14 box27031_11_gram15
private theorem box27031_11_gram13_checked : box27031_11_gram13.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram12_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram13_run box27031_11_gram13_left_eq box27031_11_gram13_right_eq box27031_11_gram14_checked box27031_11_gram15_checked

private def box27031_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram12_right.bind (run row27031Orientation.signs 1 0xa130))).map Grid.toRows)
private def box27031_11_gram18_run0 : Option (Grid 12) := box27031_11_gram18_run0Rows.map Grid.ofRows
private theorem box27031_11_gram18_run0_eq : (box27031_11_gram12_right.bind (run row27031Orientation.signs 1 0xa130)) = box27031_11_gram18_run0 := by decide +kernel

private theorem box27031_11_gram18_run : box27031_11_gram12_right.bind (run row27031Orientation.signs 1 0xa130) = box27031_11_gram18_run0 :=
  box27031_11_gram18_run0_eq

private def box27031_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram18_run0 0 0 0 7 (48336613357174) false).map Grid.toRows)
private def box27031_11_gram18_left : Option (Grid 12) := box27031_11_gram18_leftRows.map Grid.ofRows
private theorem box27031_11_gram18_left_eq : splitChild? row27031Orientation.signs box27031_11_gram18_run0 0 0 0 7 (48336613357174) false = box27031_11_gram18_left := by decide +kernel

private def box27031_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram18_run0 0 0 0 7 (48336613357174) true).map Grid.toRows)
private def box27031_11_gram18_right : Option (Grid 12) := box27031_11_gram18_rightRows.map Grid.ofRows
private theorem box27031_11_gram18_right_eq : splitChild? row27031Orientation.signs box27031_11_gram18_run0 0 0 0 7 (48336613357174) true = box27031_11_gram18_right := by decide +kernel

private def box27031_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram18_left.bind (run row27031Orientation.signs 6 0x325052a750a7907292a7a270))).map Grid.toRows)
private def box27031_11_gram19_run0 : Option (Grid 12) := box27031_11_gram19_run0Rows.map Grid.ofRows
private theorem box27031_11_gram19_run0_eq : (box27031_11_gram18_left.bind (run row27031Orientation.signs 6 0x325052a750a7907292a7a270)) = box27031_11_gram19_run0 := by decide +kernel

private theorem box27031_11_gram19_run : box27031_11_gram18_left.bind (run row27031Orientation.signs 6 0x325052a750a7907292a7a270) = box27031_11_gram19_run0 :=
  box27031_11_gram19_run0_eq

private def box27031_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram19_run0 0 0 4 7 (-185380471069631) false).map Grid.toRows)
private def box27031_11_gram19_left : Option (Grid 12) := box27031_11_gram19_leftRows.map Grid.ofRows
private theorem box27031_11_gram19_left_eq : splitChild? row27031Orientation.signs box27031_11_gram19_run0 0 0 4 7 (-185380471069631) false = box27031_11_gram19_left := by decide +kernel

private def box27031_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram19_run0 0 0 4 7 (-185380471069631) true).map Grid.toRows)
private def box27031_11_gram19_right : Option (Grid 12) := box27031_11_gram19_rightRows.map Grid.ofRows
private theorem box27031_11_gram19_right_eq : splitChild? row27031Orientation.signs box27031_11_gram19_run0 0 0 4 7 (-185380471069631) true = box27031_11_gram19_right := by decide +kernel

private def box27031_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram19_left.bind (run row27031Orientation.signs 11 0x90319321927091702170934071407194917490747140))).map Grid.toRows)
private def box27031_11_gram20_run0 : Option (Grid 12) := box27031_11_gram20_run0Rows.map Grid.ofRows
private theorem box27031_11_gram20_run0_eq : (box27031_11_gram19_left.bind (run row27031Orientation.signs 11 0x90319321927091702170934071407194917490747140)) = box27031_11_gram20_run0 := by decide +kernel

private theorem box27031_11_gram20_run : box27031_11_gram19_left.bind (run row27031Orientation.signs 11 0x90319321927091702170934071407194917490747140) = box27031_11_gram20_run0 :=
  box27031_11_gram20_run0_eq

def box27031_11_gram20 : Tree 12 := .close 11 0x90319321927091702170934071407194917490747140
private theorem box27031_11_gram20_checked : box27031_11_gram20.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram19_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram20_run (by decide +kernel)

private def box27031_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram19_right.bind (run row27031Orientation.signs 2 0xa174a470))).map Grid.toRows)
private def box27031_11_gram21_run0 : Option (Grid 12) := box27031_11_gram21_run0Rows.map Grid.ofRows
private theorem box27031_11_gram21_run0_eq : (box27031_11_gram19_right.bind (run row27031Orientation.signs 2 0xa174a470)) = box27031_11_gram21_run0 := by decide +kernel

private theorem box27031_11_gram21_run : box27031_11_gram19_right.bind (run row27031Orientation.signs 2 0xa174a470) = box27031_11_gram21_run0 :=
  box27031_11_gram21_run0_eq

def box27031_11_gram21 : Tree 12 := .close 2 0xa174a470
private theorem box27031_11_gram21_checked : box27031_11_gram21.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram19_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram21_run (by decide +kernel)

def box27031_11_gram19 : Tree 12 := .split 6 0x325052a750a7907292a7a270 4 7 (-185380471069631) box27031_11_gram20 box27031_11_gram21
private theorem box27031_11_gram19_checked : box27031_11_gram19.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram18_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram19_run box27031_11_gram19_left_eq box27031_11_gram19_right_eq box27031_11_gram20_checked box27031_11_gram21_checked

private theorem box27031_11_gram22_run : box27031_11_gram18_right.bind (run row27031Orientation.signs 0 0x0) = box27031_11_gram18_right :=
  run_from_zero row27031Orientation.signs 0 box27031_11_gram18_right

private def box27031_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram18_right 0 0 4 7 (-185380471069631) false).map Grid.toRows)
private def box27031_11_gram22_left : Option (Grid 12) := box27031_11_gram22_leftRows.map Grid.ofRows
private theorem box27031_11_gram22_left_eq : splitChild? row27031Orientation.signs box27031_11_gram18_right 0 0 4 7 (-185380471069631) false = box27031_11_gram22_left := by decide +kernel

private def box27031_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram18_right 0 0 4 7 (-185380471069631) true).map Grid.toRows)
private def box27031_11_gram22_right : Option (Grid 12) := box27031_11_gram22_rightRows.map Grid.ofRows
private theorem box27031_11_gram22_right_eq : splitChild? row27031Orientation.signs box27031_11_gram18_right 0 0 4 7 (-185380471069631) true = box27031_11_gram22_right := by decide +kernel

private def box27031_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram22_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194))).map Grid.toRows)
private def box27031_11_gram23_run0 : Option (Grid 12) := box27031_11_gram23_run0Rows.map Grid.ofRows
private theorem box27031_11_gram23_run0_eq : (box27031_11_gram22_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194)) = box27031_11_gram23_run0 := by decide +kernel

private theorem box27031_11_gram23_run : box27031_11_gram22_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194) = box27031_11_gram23_run0 :=
  box27031_11_gram23_run0_eq

def box27031_11_gram23 : Tree 12 := .close 5 0xa471a4707140a4977194
private theorem box27031_11_gram23_checked : box27031_11_gram23.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram22_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram23_run (by decide +kernel)

private def box27031_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram22_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_11_gram24_run0 : Option (Grid 12) := box27031_11_gram24_run0Rows.map Grid.ofRows
private theorem box27031_11_gram24_run0_eq : (box27031_11_gram22_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_11_gram24_run0 := by decide +kernel

private theorem box27031_11_gram24_run : box27031_11_gram22_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_11_gram24_run0 :=
  box27031_11_gram24_run0_eq

def box27031_11_gram24 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_11_gram24_checked : box27031_11_gram24.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram22_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram24_run (by decide +kernel)

def box27031_11_gram22 : Tree 12 := .split 0 0x0 4 7 (-185380471069631) box27031_11_gram23 box27031_11_gram24
private theorem box27031_11_gram22_checked : box27031_11_gram22.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram18_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram22_run box27031_11_gram22_left_eq box27031_11_gram22_right_eq box27031_11_gram23_checked box27031_11_gram24_checked

def box27031_11_gram18 : Tree 12 := .split 1 0xa130 0 7 (48336613357174) box27031_11_gram19 box27031_11_gram22
private theorem box27031_11_gram18_checked : box27031_11_gram18.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram12_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram18_run box27031_11_gram18_left_eq box27031_11_gram18_right_eq box27031_11_gram19_checked box27031_11_gram22_checked

def box27031_11_gram12 : Tree 12 := .split 2 0xa4977194 0 10 (-138044332486372) box27031_11_gram13 box27031_11_gram18
private theorem box27031_11_gram12_checked : box27031_11_gram12.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram11_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram12_run box27031_11_gram12_left_eq box27031_11_gram12_right_eq box27031_11_gram13_checked box27031_11_gram18_checked

private theorem box27031_11_gram25_run : box27031_11_gram11_right.bind (run row27031Orientation.signs 0 0x0) = box27031_11_gram11_right :=
  run_from_zero row27031Orientation.signs 0 box27031_11_gram11_right

private def box27031_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram11_right 0 0 0 10 (-138044332486372) false).map Grid.toRows)
private def box27031_11_gram25_left : Option (Grid 12) := box27031_11_gram25_leftRows.map Grid.ofRows
private theorem box27031_11_gram25_left_eq : splitChild? row27031Orientation.signs box27031_11_gram11_right 0 0 0 10 (-138044332486372) false = box27031_11_gram25_left := by decide +kernel

private def box27031_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram11_right 0 0 0 10 (-138044332486372) true).map Grid.toRows)
private def box27031_11_gram25_right : Option (Grid 12) := box27031_11_gram25_rightRows.map Grid.ofRows
private theorem box27031_11_gram25_right_eq : splitChild? row27031Orientation.signs box27031_11_gram11_right 0 0 0 10 (-138044332486372) true = box27031_11_gram25_right := by decide +kernel

private def box27031_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram25_left.bind (run row27031Orientation.signs 21 0x214021304210321042a72143a47242313250213052a73250754052a742a754a150a1a470a270a130a410))).map Grid.toRows)
private def box27031_11_gram26_run0 : Option (Grid 12) := box27031_11_gram26_run0Rows.map Grid.ofRows
private theorem box27031_11_gram26_run0_eq : (box27031_11_gram25_left.bind (run row27031Orientation.signs 21 0x214021304210321042a72143a47242313250213052a73250754052a742a754a150a1a470a270a130a410)) = box27031_11_gram26_run0 := by decide +kernel

private theorem box27031_11_gram26_run : box27031_11_gram25_left.bind (run row27031Orientation.signs 21 0x214021304210321042a72143a47242313250213052a73250754052a742a754a150a1a470a270a130a410) = box27031_11_gram26_run0 :=
  box27031_11_gram26_run0_eq

def box27031_11_gram26 : Tree 12 := .close 21 0x214021304210321042a72143a47242313250213052a73250754052a742a754a150a1a470a270a130a410
private theorem box27031_11_gram26_checked : box27031_11_gram26.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram25_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram26_run (by decide +kernel)

private def box27031_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram25_right.bind (run row27031Orientation.signs 3 0xa430a130a410))).map Grid.toRows)
private def box27031_11_gram27_run0 : Option (Grid 12) := box27031_11_gram27_run0Rows.map Grid.ofRows
private theorem box27031_11_gram27_run0_eq : (box27031_11_gram25_right.bind (run row27031Orientation.signs 3 0xa430a130a410)) = box27031_11_gram27_run0 := by decide +kernel

private theorem box27031_11_gram27_run : box27031_11_gram25_right.bind (run row27031Orientation.signs 3 0xa430a130a410) = box27031_11_gram27_run0 :=
  box27031_11_gram27_run0_eq

private def box27031_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram27_run0 0 0 0 7 (48336613357174) false).map Grid.toRows)
private def box27031_11_gram27_left : Option (Grid 12) := box27031_11_gram27_leftRows.map Grid.ofRows
private theorem box27031_11_gram27_left_eq : splitChild? row27031Orientation.signs box27031_11_gram27_run0 0 0 0 7 (48336613357174) false = box27031_11_gram27_left := by decide +kernel

private def box27031_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram27_run0 0 0 0 7 (48336613357174) true).map Grid.toRows)
private def box27031_11_gram27_right : Option (Grid 12) := box27031_11_gram27_rightRows.map Grid.ofRows
private theorem box27031_11_gram27_right_eq : splitChild? row27031Orientation.signs box27031_11_gram27_run0 0 0 0 7 (48336613357174) true = box27031_11_gram27_right := by decide +kernel

private def box27031_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram27_left.bind (run row27031Orientation.signs 7 0x7130731073a471a473a0a4707140))).map Grid.toRows)
private def box27031_11_gram28_run0 : Option (Grid 12) := box27031_11_gram28_run0Rows.map Grid.ofRows
private theorem box27031_11_gram28_run0_eq : (box27031_11_gram27_left.bind (run row27031Orientation.signs 7 0x7130731073a471a473a0a4707140)) = box27031_11_gram28_run0 := by decide +kernel

private theorem box27031_11_gram28_run : box27031_11_gram27_left.bind (run row27031Orientation.signs 7 0x7130731073a471a473a0a4707140) = box27031_11_gram28_run0 :=
  box27031_11_gram28_run0_eq

def box27031_11_gram28 : Tree 12 := .close 7 0x7130731073a471a473a0a4707140
private theorem box27031_11_gram28_checked : box27031_11_gram28.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram27_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram28_run (by decide +kernel)

private def box27031_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram27_right.bind (run row27031Orientation.signs 7 0x71407130731073a471a473a0a470))).map Grid.toRows)
private def box27031_11_gram29_run0 : Option (Grid 12) := box27031_11_gram29_run0Rows.map Grid.ofRows
private theorem box27031_11_gram29_run0_eq : (box27031_11_gram27_right.bind (run row27031Orientation.signs 7 0x71407130731073a471a473a0a470)) = box27031_11_gram29_run0 := by decide +kernel

private theorem box27031_11_gram29_run : box27031_11_gram27_right.bind (run row27031Orientation.signs 7 0x71407130731073a471a473a0a470) = box27031_11_gram29_run0 :=
  box27031_11_gram29_run0_eq

def box27031_11_gram29 : Tree 12 := .close 7 0x71407130731073a471a473a0a470
private theorem box27031_11_gram29_checked : box27031_11_gram29.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram27_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram29_run (by decide +kernel)

def box27031_11_gram27 : Tree 12 := .split 3 0xa430a130a410 0 7 (48336613357174) box27031_11_gram28 box27031_11_gram29
private theorem box27031_11_gram27_checked : box27031_11_gram27.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram25_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram27_run box27031_11_gram27_left_eq box27031_11_gram27_right_eq box27031_11_gram28_checked box27031_11_gram29_checked

def box27031_11_gram25 : Tree 12 := .split 0 0x0 0 10 (-138044332486372) box27031_11_gram26 box27031_11_gram27
private theorem box27031_11_gram25_checked : box27031_11_gram25.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram11_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram25_run box27031_11_gram25_left_eq box27031_11_gram25_right_eq box27031_11_gram26_checked box27031_11_gram27_checked

def box27031_11_gram11 : Tree 12 := .split 0 0x0 4 7 (-162539828117555) box27031_11_gram12 box27031_11_gram25
private theorem box27031_11_gram11_checked : box27031_11_gram11.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram10_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram11_run box27031_11_gram11_left_eq box27031_11_gram11_right_eq box27031_11_gram12_checked box27031_11_gram25_checked

private def box27031_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram10_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_11_gram30_run0 : Option (Grid 12) := box27031_11_gram30_run0Rows.map Grid.ofRows
private theorem box27031_11_gram30_run0_eq : (box27031_11_gram10_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_11_gram30_run0 := by decide +kernel

private theorem box27031_11_gram30_run : box27031_11_gram10_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_11_gram30_run0 :=
  box27031_11_gram30_run0_eq

private def box27031_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram30_run0 0 0 4 7 (-162539828117555) false).map Grid.toRows)
private def box27031_11_gram30_left : Option (Grid 12) := box27031_11_gram30_leftRows.map Grid.ofRows
private theorem box27031_11_gram30_left_eq : splitChild? row27031Orientation.signs box27031_11_gram30_run0 0 0 4 7 (-162539828117555) false = box27031_11_gram30_left := by decide +kernel

private def box27031_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram30_run0 0 0 4 7 (-162539828117555) true).map Grid.toRows)
private def box27031_11_gram30_right : Option (Grid 12) := box27031_11_gram30_rightRows.map Grid.ofRows
private theorem box27031_11_gram30_right_eq : splitChild? row27031Orientation.signs box27031_11_gram30_run0 0 0 4 7 (-162539828117555) true = box27031_11_gram30_right := by decide +kernel

private def box27031_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram30_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_11_gram31_run0 : Option (Grid 12) := box27031_11_gram31_run0Rows.map Grid.ofRows
private theorem box27031_11_gram31_run0_eq : (box27031_11_gram30_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_11_gram31_run0 := by decide +kernel

private theorem box27031_11_gram31_run : box27031_11_gram30_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_11_gram31_run0 :=
  box27031_11_gram31_run0_eq

private def box27031_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram31_run0 0 0 0 10 (-138044332486372) false).map Grid.toRows)
private def box27031_11_gram31_left : Option (Grid 12) := box27031_11_gram31_leftRows.map Grid.ofRows
private theorem box27031_11_gram31_left_eq : splitChild? row27031Orientation.signs box27031_11_gram31_run0 0 0 0 10 (-138044332486372) false = box27031_11_gram31_left := by decide +kernel

private def box27031_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram31_run0 0 0 0 10 (-138044332486372) true).map Grid.toRows)
private def box27031_11_gram31_right : Option (Grid 12) := box27031_11_gram31_rightRows.map Grid.ofRows
private theorem box27031_11_gram31_right_eq : splitChild? row27031Orientation.signs box27031_11_gram31_run0 0 0 0 10 (-138044332486372) true = box27031_11_gram31_right := by decide +kernel

private def box27031_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram31_left.bind (run row27031Orientation.signs 2 0xa130a310))).map Grid.toRows)
private def box27031_11_gram32_run0 : Option (Grid 12) := box27031_11_gram32_run0Rows.map Grid.ofRows
private theorem box27031_11_gram32_run0_eq : (box27031_11_gram31_left.bind (run row27031Orientation.signs 2 0xa130a310)) = box27031_11_gram32_run0 := by decide +kernel

private theorem box27031_11_gram32_run : box27031_11_gram31_left.bind (run row27031Orientation.signs 2 0xa130a310) = box27031_11_gram32_run0 :=
  box27031_11_gram32_run0_eq

private def box27031_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram32_run0 0 0 0 7 (94017899261326) false).map Grid.toRows)
private def box27031_11_gram32_left : Option (Grid 12) := box27031_11_gram32_leftRows.map Grid.ofRows
private theorem box27031_11_gram32_left_eq : splitChild? row27031Orientation.signs box27031_11_gram32_run0 0 0 0 7 (94017899261326) false = box27031_11_gram32_left := by decide +kernel

private def box27031_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram32_run0 0 0 0 7 (94017899261326) true).map Grid.toRows)
private def box27031_11_gram32_right : Option (Grid 12) := box27031_11_gram32_rightRows.map Grid.ofRows
private theorem box27031_11_gram32_right_eq : splitChild? row27031Orientation.signs box27031_11_gram32_run0 0 0 0 7 (94017899261326) true = box27031_11_gram32_right := by decide +kernel

private theorem box27031_11_gram33_run : box27031_11_gram32_left.bind (run row27031Orientation.signs 0 0x0) = box27031_11_gram32_left :=
  run_from_zero row27031Orientation.signs 0 box27031_11_gram32_left

private def box27031_11_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram32_left 0 0 4 7 (-185380471069631) false).map Grid.toRows)
private def box27031_11_gram33_left : Option (Grid 12) := box27031_11_gram33_leftRows.map Grid.ofRows
private theorem box27031_11_gram33_left_eq : splitChild? row27031Orientation.signs box27031_11_gram32_left 0 0 4 7 (-185380471069631) false = box27031_11_gram33_left := by decide +kernel

private def box27031_11_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram32_left 0 0 4 7 (-185380471069631) true).map Grid.toRows)
private def box27031_11_gram33_right : Option (Grid 12) := box27031_11_gram33_rightRows.map Grid.ofRows
private theorem box27031_11_gram33_right_eq : splitChild? row27031Orientation.signs box27031_11_gram32_left 0 0 4 7 (-185380471069631) true = box27031_11_gram33_right := by decide +kernel

private def box27031_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram33_left.bind (run row27031Orientation.signs 4 0xa174a470a4977194))).map Grid.toRows)
private def box27031_11_gram34_run0 : Option (Grid 12) := box27031_11_gram34_run0Rows.map Grid.ofRows
private theorem box27031_11_gram34_run0_eq : (box27031_11_gram33_left.bind (run row27031Orientation.signs 4 0xa174a470a4977194)) = box27031_11_gram34_run0 := by decide +kernel

private theorem box27031_11_gram34_run : box27031_11_gram33_left.bind (run row27031Orientation.signs 4 0xa174a470a4977194) = box27031_11_gram34_run0 :=
  box27031_11_gram34_run0_eq

def box27031_11_gram34 : Tree 12 := .close 4 0xa174a470a4977194
private theorem box27031_11_gram34_checked : box27031_11_gram34.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram33_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram34_run (by decide +kernel)

private def box27031_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram33_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_11_gram35_run0 : Option (Grid 12) := box27031_11_gram35_run0Rows.map Grid.ofRows
private theorem box27031_11_gram35_run0_eq : (box27031_11_gram33_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_11_gram35_run0 := by decide +kernel

private theorem box27031_11_gram35_run : box27031_11_gram33_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_11_gram35_run0 :=
  box27031_11_gram35_run0_eq

def box27031_11_gram35 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_11_gram35_checked : box27031_11_gram35.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram33_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram35_run (by decide +kernel)

def box27031_11_gram33 : Tree 12 := .split 0 0x0 4 7 (-185380471069631) box27031_11_gram34 box27031_11_gram35
private theorem box27031_11_gram33_checked : box27031_11_gram33.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram32_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram33_run box27031_11_gram33_left_eq box27031_11_gram33_right_eq box27031_11_gram34_checked box27031_11_gram35_checked

private def box27031_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram32_right.bind (run row27031Orientation.signs 7 0xa1302130a32032a0a370a2707320))).map Grid.toRows)
private def box27031_11_gram36_run0 : Option (Grid 12) := box27031_11_gram36_run0Rows.map Grid.ofRows
private theorem box27031_11_gram36_run0_eq : (box27031_11_gram32_right.bind (run row27031Orientation.signs 7 0xa1302130a32032a0a370a2707320)) = box27031_11_gram36_run0 := by decide +kernel

private theorem box27031_11_gram36_run : box27031_11_gram32_right.bind (run row27031Orientation.signs 7 0xa1302130a32032a0a370a2707320) = box27031_11_gram36_run0 :=
  box27031_11_gram36_run0_eq

private def box27031_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram36_run0 0 0 4 7 (-185380471069631) false).map Grid.toRows)
private def box27031_11_gram36_left : Option (Grid 12) := box27031_11_gram36_leftRows.map Grid.ofRows
private theorem box27031_11_gram36_left_eq : splitChild? row27031Orientation.signs box27031_11_gram36_run0 0 0 4 7 (-185380471069631) false = box27031_11_gram36_left := by decide +kernel

private def box27031_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram36_run0 0 0 4 7 (-185380471069631) true).map Grid.toRows)
private def box27031_11_gram36_right : Option (Grid 12) := box27031_11_gram36_rightRows.map Grid.ofRows
private theorem box27031_11_gram36_right_eq : splitChild? row27031Orientation.signs box27031_11_gram36_run0 0 0 4 7 (-185380471069631) true = box27031_11_gram36_right := by decide +kernel

private def box27031_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram36_left.bind (run row27031Orientation.signs 21 0x90439310907292a1a971934190312130931091749372907292a1a9719071934132a07194917473407140))).map Grid.toRows)
private def box27031_11_gram37_run0 : Option (Grid 12) := box27031_11_gram37_run0Rows.map Grid.ofRows
private theorem box27031_11_gram37_run0_eq : (box27031_11_gram36_left.bind (run row27031Orientation.signs 21 0x90439310907292a1a971934190312130931091749372907292a1a9719071934132a07194917473407140)) = box27031_11_gram37_run0 := by decide +kernel

private theorem box27031_11_gram37_run : box27031_11_gram36_left.bind (run row27031Orientation.signs 21 0x90439310907292a1a971934190312130931091749372907292a1a9719071934132a07194917473407140) = box27031_11_gram37_run0 :=
  box27031_11_gram37_run0_eq

def box27031_11_gram37 : Tree 12 := .close 21 0x90439310907292a1a971934190312130931091749372907292a1a9719071934132a07194917473407140
private theorem box27031_11_gram37_checked : box27031_11_gram37.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram36_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram37_run (by decide +kernel)

private def box27031_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram36_right.bind (run row27031Orientation.signs 13 0x90439372907292a1a9719071934173a032a07340917473417140))).map Grid.toRows)
private def box27031_11_gram38_run0 : Option (Grid 12) := box27031_11_gram38_run0Rows.map Grid.ofRows
private theorem box27031_11_gram38_run0_eq : (box27031_11_gram36_right.bind (run row27031Orientation.signs 13 0x90439372907292a1a9719071934173a032a07340917473417140)) = box27031_11_gram38_run0 := by decide +kernel

private theorem box27031_11_gram38_run : box27031_11_gram36_right.bind (run row27031Orientation.signs 13 0x90439372907292a1a9719071934173a032a07340917473417140) = box27031_11_gram38_run0 :=
  box27031_11_gram38_run0_eq

def box27031_11_gram38 : Tree 12 := .close 13 0x90439372907292a1a9719071934173a032a07340917473417140
private theorem box27031_11_gram38_checked : box27031_11_gram38.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram36_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram38_run (by decide +kernel)

def box27031_11_gram36 : Tree 12 := .split 7 0xa1302130a32032a0a370a2707320 4 7 (-185380471069631) box27031_11_gram37 box27031_11_gram38
private theorem box27031_11_gram36_checked : box27031_11_gram36.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram32_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram36_run box27031_11_gram36_left_eq box27031_11_gram36_right_eq box27031_11_gram37_checked box27031_11_gram38_checked

def box27031_11_gram32 : Tree 12 := .split 2 0xa130a310 0 7 (94017899261326) box27031_11_gram33 box27031_11_gram36
private theorem box27031_11_gram32_checked : box27031_11_gram32.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram31_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram32_run box27031_11_gram32_left_eq box27031_11_gram32_right_eq box27031_11_gram33_checked box27031_11_gram36_checked

private def box27031_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram31_right.bind (run row27031Orientation.signs 1 0xa130))).map Grid.toRows)
private def box27031_11_gram39_run0 : Option (Grid 12) := box27031_11_gram39_run0Rows.map Grid.ofRows
private theorem box27031_11_gram39_run0_eq : (box27031_11_gram31_right.bind (run row27031Orientation.signs 1 0xa130)) = box27031_11_gram39_run0 := by decide +kernel

private theorem box27031_11_gram39_run : box27031_11_gram31_right.bind (run row27031Orientation.signs 1 0xa130) = box27031_11_gram39_run0 :=
  box27031_11_gram39_run0_eq

private def box27031_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram39_run0 0 0 0 7 (94017899261326) false).map Grid.toRows)
private def box27031_11_gram39_left : Option (Grid 12) := box27031_11_gram39_leftRows.map Grid.ofRows
private theorem box27031_11_gram39_left_eq : splitChild? row27031Orientation.signs box27031_11_gram39_run0 0 0 0 7 (94017899261326) false = box27031_11_gram39_left := by decide +kernel

private def box27031_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram39_run0 0 0 0 7 (94017899261326) true).map Grid.toRows)
private def box27031_11_gram39_right : Option (Grid 12) := box27031_11_gram39_rightRows.map Grid.ofRows
private theorem box27031_11_gram39_right_eq : splitChild? row27031Orientation.signs box27031_11_gram39_run0 0 0 0 7 (94017899261326) true = box27031_11_gram39_right := by decide +kernel

private theorem box27031_11_gram40_run : box27031_11_gram39_left.bind (run row27031Orientation.signs 0 0x0) = box27031_11_gram39_left :=
  run_from_zero row27031Orientation.signs 0 box27031_11_gram39_left

private def box27031_11_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram39_left 0 0 4 7 (-185380471069631) false).map Grid.toRows)
private def box27031_11_gram40_left : Option (Grid 12) := box27031_11_gram40_leftRows.map Grid.ofRows
private theorem box27031_11_gram40_left_eq : splitChild? row27031Orientation.signs box27031_11_gram39_left 0 0 4 7 (-185380471069631) false = box27031_11_gram40_left := by decide +kernel

private def box27031_11_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram39_left 0 0 4 7 (-185380471069631) true).map Grid.toRows)
private def box27031_11_gram40_right : Option (Grid 12) := box27031_11_gram40_rightRows.map Grid.ofRows
private theorem box27031_11_gram40_right_eq : splitChild? row27031Orientation.signs box27031_11_gram39_left 0 0 4 7 (-185380471069631) true = box27031_11_gram40_right := by decide +kernel

private def box27031_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram40_left.bind (run row27031Orientation.signs 9 0x70949074904190a79174a971714071949174))).map Grid.toRows)
private def box27031_11_gram41_run0 : Option (Grid 12) := box27031_11_gram41_run0Rows.map Grid.ofRows
private theorem box27031_11_gram41_run0_eq : (box27031_11_gram40_left.bind (run row27031Orientation.signs 9 0x70949074904190a79174a971714071949174)) = box27031_11_gram41_run0 := by decide +kernel

private theorem box27031_11_gram41_run : box27031_11_gram40_left.bind (run row27031Orientation.signs 9 0x70949074904190a79174a971714071949174) = box27031_11_gram41_run0 :=
  box27031_11_gram41_run0_eq

def box27031_11_gram41 : Tree 12 := .close 9 0x70949074904190a79174a971714071949174
private theorem box27031_11_gram41_checked : box27031_11_gram41.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram40_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram41_run (by decide +kernel)

private def box27031_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram40_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_11_gram42_run0 : Option (Grid 12) := box27031_11_gram42_run0Rows.map Grid.ofRows
private theorem box27031_11_gram42_run0_eq : (box27031_11_gram40_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_11_gram42_run0 := by decide +kernel

private theorem box27031_11_gram42_run : box27031_11_gram40_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_11_gram42_run0 :=
  box27031_11_gram42_run0_eq

def box27031_11_gram42 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_11_gram42_checked : box27031_11_gram42.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram40_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram42_run (by decide +kernel)

def box27031_11_gram40 : Tree 12 := .split 0 0x0 4 7 (-185380471069631) box27031_11_gram41 box27031_11_gram42
private theorem box27031_11_gram40_checked : box27031_11_gram40.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram39_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram40_run box27031_11_gram40_left_eq box27031_11_gram40_right_eq box27031_11_gram41_checked box27031_11_gram42_checked

private def box27031_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram39_right.bind (run row27031Orientation.signs 6 0xa1302130a32032a0a2707320))).map Grid.toRows)
private def box27031_11_gram43_run0 : Option (Grid 12) := box27031_11_gram43_run0Rows.map Grid.ofRows
private theorem box27031_11_gram43_run0_eq : (box27031_11_gram39_right.bind (run row27031Orientation.signs 6 0xa1302130a32032a0a2707320)) = box27031_11_gram43_run0 := by decide +kernel

private theorem box27031_11_gram43_run : box27031_11_gram39_right.bind (run row27031Orientation.signs 6 0xa1302130a32032a0a2707320) = box27031_11_gram43_run0 :=
  box27031_11_gram43_run0_eq

private def box27031_11_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram43_run0 0 0 4 7 (-185380471069631) false).map Grid.toRows)
private def box27031_11_gram43_left : Option (Grid 12) := box27031_11_gram43_leftRows.map Grid.ofRows
private theorem box27031_11_gram43_left_eq : splitChild? row27031Orientation.signs box27031_11_gram43_run0 0 0 4 7 (-185380471069631) false = box27031_11_gram43_left := by decide +kernel

private def box27031_11_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram43_run0 0 0 4 7 (-185380471069631) true).map Grid.toRows)
private def box27031_11_gram43_right : Option (Grid 12) := box27031_11_gram43_rightRows.map Grid.ofRows
private theorem box27031_11_gram43_right_eq : splitChild? row27031Orientation.signs box27031_11_gram43_run0 0 0 4 7 (-185380471069631) true = box27031_11_gram43_right := by decide +kernel

private def box27031_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram43_left.bind (run row27031Orientation.signs 24 0x9043937290729341923190313240429791439372907292a1a971934142312130917473a032a0a34042a7a49771947140))).map Grid.toRows)
private def box27031_11_gram44_run0 : Option (Grid 12) := box27031_11_gram44_run0Rows.map Grid.ofRows
private theorem box27031_11_gram44_run0_eq : (box27031_11_gram43_left.bind (run row27031Orientation.signs 24 0x9043937290729341923190313240429791439372907292a1a971934142312130917473a032a0a34042a7a49771947140)) = box27031_11_gram44_run0 := by decide +kernel

private theorem box27031_11_gram44_run : box27031_11_gram43_left.bind (run row27031Orientation.signs 24 0x9043937290729341923190313240429791439372907292a1a971934142312130917473a032a0a34042a7a49771947140) = box27031_11_gram44_run0 :=
  box27031_11_gram44_run0_eq

def box27031_11_gram44 : Tree 12 := .close 24 0x9043937290729341923190313240429791439372907292a1a971934142312130917473a032a0a34042a7a49771947140
private theorem box27031_11_gram44_checked : box27031_11_gram44.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram43_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram44_run (by decide +kernel)

private def box27031_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram43_right.bind (run row27031Orientation.signs 8 0x70949074907292a1a971907191747140))).map Grid.toRows)
private def box27031_11_gram45_run0 : Option (Grid 12) := box27031_11_gram45_run0Rows.map Grid.ofRows
private theorem box27031_11_gram45_run0_eq : (box27031_11_gram43_right.bind (run row27031Orientation.signs 8 0x70949074907292a1a971907191747140)) = box27031_11_gram45_run0 := by decide +kernel

private theorem box27031_11_gram45_run : box27031_11_gram43_right.bind (run row27031Orientation.signs 8 0x70949074907292a1a971907191747140) = box27031_11_gram45_run0 :=
  box27031_11_gram45_run0_eq

def box27031_11_gram45 : Tree 12 := .close 8 0x70949074907292a1a971907191747140
private theorem box27031_11_gram45_checked : box27031_11_gram45.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram43_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram45_run (by decide +kernel)

def box27031_11_gram43 : Tree 12 := .split 6 0xa1302130a32032a0a2707320 4 7 (-185380471069631) box27031_11_gram44 box27031_11_gram45
private theorem box27031_11_gram43_checked : box27031_11_gram43.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram39_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram43_run box27031_11_gram43_left_eq box27031_11_gram43_right_eq box27031_11_gram44_checked box27031_11_gram45_checked

def box27031_11_gram39 : Tree 12 := .split 1 0xa130 0 7 (94017899261326) box27031_11_gram40 box27031_11_gram43
private theorem box27031_11_gram39_checked : box27031_11_gram39.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram31_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram39_run box27031_11_gram39_left_eq box27031_11_gram39_right_eq box27031_11_gram40_checked box27031_11_gram43_checked

def box27031_11_gram31 : Tree 12 := .split 2 0xa4977194 0 10 (-138044332486372) box27031_11_gram32 box27031_11_gram39
private theorem box27031_11_gram31_checked : box27031_11_gram31.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram30_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram31_run box27031_11_gram31_left_eq box27031_11_gram31_right_eq box27031_11_gram32_checked box27031_11_gram39_checked

private theorem box27031_11_gram46_run : box27031_11_gram30_right.bind (run row27031Orientation.signs 0 0x0) = box27031_11_gram30_right :=
  run_from_zero row27031Orientation.signs 0 box27031_11_gram30_right

private def box27031_11_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram30_right 0 0 0 10 (-138044332486372) false).map Grid.toRows)
private def box27031_11_gram46_left : Option (Grid 12) := box27031_11_gram46_leftRows.map Grid.ofRows
private theorem box27031_11_gram46_left_eq : splitChild? row27031Orientation.signs box27031_11_gram30_right 0 0 0 10 (-138044332486372) false = box27031_11_gram46_left := by decide +kernel

private def box27031_11_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram30_right 0 0 0 10 (-138044332486372) true).map Grid.toRows)
private def box27031_11_gram46_right : Option (Grid 12) := box27031_11_gram46_rightRows.map Grid.ofRows
private theorem box27031_11_gram46_right_eq : splitChild? row27031Orientation.signs box27031_11_gram30_right 0 0 0 10 (-138044332486372) true = box27031_11_gram46_right := by decide +kernel

private def box27031_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram46_left.bind (run row27031Orientation.signs 18 0x74204210214370424231324042a74231a23042302130a34132a0a470a270a130a410a310))).map Grid.toRows)
private def box27031_11_gram47_run0 : Option (Grid 12) := box27031_11_gram47_run0Rows.map Grid.ofRows
private theorem box27031_11_gram47_run0_eq : (box27031_11_gram46_left.bind (run row27031Orientation.signs 18 0x74204210214370424231324042a74231a23042302130a34132a0a470a270a130a410a310)) = box27031_11_gram47_run0 := by decide +kernel

private theorem box27031_11_gram47_run : box27031_11_gram46_left.bind (run row27031Orientation.signs 18 0x74204210214370424231324042a74231a23042302130a34132a0a470a270a130a410a310) = box27031_11_gram47_run0 :=
  box27031_11_gram47_run0_eq

def box27031_11_gram47 : Tree 12 := .close 18 0x74204210214370424231324042a74231a23042302130a34132a0a470a270a130a410a310
private theorem box27031_11_gram47_checked : box27031_11_gram47.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram46_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram47_run (by decide +kernel)

private def box27031_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram46_right.bind (run row27031Orientation.signs 7 0x423032a0a270a430a130a410a310))).map Grid.toRows)
private def box27031_11_gram48_run0 : Option (Grid 12) := box27031_11_gram48_run0Rows.map Grid.ofRows
private theorem box27031_11_gram48_run0_eq : (box27031_11_gram46_right.bind (run row27031Orientation.signs 7 0x423032a0a270a430a130a410a310)) = box27031_11_gram48_run0 := by decide +kernel

private theorem box27031_11_gram48_run : box27031_11_gram46_right.bind (run row27031Orientation.signs 7 0x423032a0a270a430a130a410a310) = box27031_11_gram48_run0 :=
  box27031_11_gram48_run0_eq

private def box27031_11_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram48_run0 0 0 0 7 (94017899261326) false).map Grid.toRows)
private def box27031_11_gram48_left : Option (Grid 12) := box27031_11_gram48_leftRows.map Grid.ofRows
private theorem box27031_11_gram48_left_eq : splitChild? row27031Orientation.signs box27031_11_gram48_run0 0 0 0 7 (94017899261326) false = box27031_11_gram48_left := by decide +kernel

private def box27031_11_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram48_run0 0 0 0 7 (94017899261326) true).map Grid.toRows)
private def box27031_11_gram48_right : Option (Grid 12) := box27031_11_gram48_rightRows.map Grid.ofRows
private theorem box27031_11_gram48_right_eq : splitChild? row27031Orientation.signs box27031_11_gram48_run0 0 0 0 7 (94017899261326) true = box27031_11_gram48_right := by decide +kernel

private def box27031_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram48_left.bind (run row27031Orientation.signs 17 0x421042a721a771a4a194a974423132a0a470a34071302130a42042a773a032a0a270))).map Grid.toRows)
private def box27031_11_gram49_run0 : Option (Grid 12) := box27031_11_gram49_run0Rows.map Grid.ofRows
private theorem box27031_11_gram49_run0_eq : (box27031_11_gram48_left.bind (run row27031Orientation.signs 17 0x421042a721a771a4a194a974423132a0a470a34071302130a42042a773a032a0a270)) = box27031_11_gram49_run0 := by decide +kernel

private theorem box27031_11_gram49_run : box27031_11_gram48_left.bind (run row27031Orientation.signs 17 0x421042a721a771a4a194a974423132a0a470a34071302130a42042a773a032a0a270) = box27031_11_gram49_run0 :=
  box27031_11_gram49_run0_eq

def box27031_11_gram49 : Tree 12 := .close 17 0x421042a721a771a4a194a974423132a0a470a34071302130a42042a773a032a0a270
private theorem box27031_11_gram49_checked : box27031_11_gram49.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram48_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram49_run (by decide +kernel)

private def box27031_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram48_right.bind (run row27031Orientation.signs 3 0xa430a320a270))).map Grid.toRows)
private def box27031_11_gram50_run0 : Option (Grid 12) := box27031_11_gram50_run0Rows.map Grid.ofRows
private theorem box27031_11_gram50_run0_eq : (box27031_11_gram48_right.bind (run row27031Orientation.signs 3 0xa430a320a270)) = box27031_11_gram50_run0 := by decide +kernel

private theorem box27031_11_gram50_run : box27031_11_gram48_right.bind (run row27031Orientation.signs 3 0xa430a320a270) = box27031_11_gram50_run0 :=
  box27031_11_gram50_run0_eq

private def box27031_11_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram50_run0 0 0 4 7 (-139699185165479) false).map Grid.toRows)
private def box27031_11_gram50_left : Option (Grid 12) := box27031_11_gram50_leftRows.map Grid.ofRows
private theorem box27031_11_gram50_left_eq : splitChild? row27031Orientation.signs box27031_11_gram50_run0 0 0 4 7 (-139699185165479) false = box27031_11_gram50_left := by decide +kernel

private def box27031_11_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram50_run0 0 0 4 7 (-139699185165479) true).map Grid.toRows)
private def box27031_11_gram50_right : Option (Grid 12) := box27031_11_gram50_rightRows.map Grid.ofRows
private theorem box27031_11_gram50_right_eq : splitChild? row27031Orientation.signs box27031_11_gram50_run0 0 0 4 7 (-139699185165479) true = box27031_11_gram50_right := by decide +kernel

private def box27031_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram50_left.bind (run row27031Orientation.signs 5 0xa074a4717140a4977194))).map Grid.toRows)
private def box27031_11_gram51_run0 : Option (Grid 12) := box27031_11_gram51_run0Rows.map Grid.ofRows
private theorem box27031_11_gram51_run0_eq : (box27031_11_gram50_left.bind (run row27031Orientation.signs 5 0xa074a4717140a4977194)) = box27031_11_gram51_run0 := by decide +kernel

private theorem box27031_11_gram51_run : box27031_11_gram50_left.bind (run row27031Orientation.signs 5 0xa074a4717140a4977194) = box27031_11_gram51_run0 :=
  box27031_11_gram51_run0_eq

def box27031_11_gram51 : Tree 12 := .close 5 0xa074a4717140a4977194
private theorem box27031_11_gram51_checked : box27031_11_gram51.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram50_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram51_run (by decide +kernel)

private def box27031_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram50_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_11_gram52_run0 : Option (Grid 12) := box27031_11_gram52_run0Rows.map Grid.ofRows
private theorem box27031_11_gram52_run0_eq : (box27031_11_gram50_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_11_gram52_run0 := by decide +kernel

private theorem box27031_11_gram52_run : box27031_11_gram50_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_11_gram52_run0 :=
  box27031_11_gram52_run0_eq

def box27031_11_gram52 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_11_gram52_checked : box27031_11_gram52.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram50_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram52_run (by decide +kernel)

def box27031_11_gram50 : Tree 12 := .split 3 0xa430a320a270 4 7 (-139699185165479) box27031_11_gram51 box27031_11_gram52
private theorem box27031_11_gram50_checked : box27031_11_gram50.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram48_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram50_run box27031_11_gram50_left_eq box27031_11_gram50_right_eq box27031_11_gram51_checked box27031_11_gram52_checked

def box27031_11_gram48 : Tree 12 := .split 7 0x423032a0a270a430a130a410a310 0 7 (94017899261326) box27031_11_gram49 box27031_11_gram50
private theorem box27031_11_gram48_checked : box27031_11_gram48.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram46_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram48_run box27031_11_gram48_left_eq box27031_11_gram48_right_eq box27031_11_gram49_checked box27031_11_gram50_checked

def box27031_11_gram46 : Tree 12 := .split 0 0x0 0 10 (-138044332486372) box27031_11_gram47 box27031_11_gram48
private theorem box27031_11_gram46_checked : box27031_11_gram46.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram30_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram46_run box27031_11_gram46_left_eq box27031_11_gram46_right_eq box27031_11_gram47_checked box27031_11_gram48_checked

def box27031_11_gram30 : Tree 12 := .split 1 0x7320 4 7 (-162539828117555) box27031_11_gram31 box27031_11_gram46
private theorem box27031_11_gram30_checked : box27031_11_gram30.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram10_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram30_run box27031_11_gram30_left_eq box27031_11_gram30_right_eq box27031_11_gram31_checked box27031_11_gram46_checked

def box27031_11_gram10 : Tree 12 := .split 0 0x0 0 7 (71177256309250) box27031_11_gram11 box27031_11_gram30
private theorem box27031_11_gram10_checked : box27031_11_gram10.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram10_run box27031_11_gram10_left_eq box27031_11_gram10_right_eq box27031_11_gram11_checked box27031_11_gram30_checked

def box27031_11_gram4 : Tree 12 := .split 0 0x0 0 10 (-161436592998150) box27031_11_gram5 box27031_11_gram10
private theorem box27031_11_gram4_checked : box27031_11_gram4.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram4_run box27031_11_gram4_left_eq box27031_11_gram4_right_eq box27031_11_gram5_checked box27031_11_gram10_checked

private theorem box27031_11_gram53_run : box27031_11_gram3_right.bind (run row27031Orientation.signs 0 0x0) = box27031_11_gram3_right :=
  run_from_zero row27031Orientation.signs 0 box27031_11_gram3_right

private def box27031_11_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram3_right 0 0 0 10 (-161436592998150) false).map Grid.toRows)
private def box27031_11_gram53_left : Option (Grid 12) := box27031_11_gram53_leftRows.map Grid.ofRows
private theorem box27031_11_gram53_left_eq : splitChild? row27031Orientation.signs box27031_11_gram3_right 0 0 0 10 (-161436592998150) false = box27031_11_gram53_left := by decide +kernel

private def box27031_11_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram3_right 0 0 0 10 (-161436592998150) true).map Grid.toRows)
private def box27031_11_gram53_right : Option (Grid 12) := box27031_11_gram53_rightRows.map Grid.ofRows
private theorem box27031_11_gram53_right_eq : splitChild? row27031Orientation.signs box27031_11_gram3_right 0 0 0 10 (-161436592998150) true = box27031_11_gram53_right := by decide +kernel

private def box27031_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram53_left.bind (run row27031Orientation.signs 23 0x721070a821a771a571a4a17474a1a471874075408430a230541071a484a180a150a1a341a43171a0a130a320a410))).map Grid.toRows)
private def box27031_11_gram54_run0 : Option (Grid 12) := box27031_11_gram54_run0Rows.map Grid.ofRows
private theorem box27031_11_gram54_run0_eq : (box27031_11_gram53_left.bind (run row27031Orientation.signs 23 0x721070a821a771a571a4a17474a1a471874075408430a230541071a484a180a150a1a341a43171a0a130a320a410)) = box27031_11_gram54_run0 := by decide +kernel

private theorem box27031_11_gram54_run : box27031_11_gram53_left.bind (run row27031Orientation.signs 23 0x721070a821a771a571a4a17474a1a471874075408430a230541071a484a180a150a1a341a43171a0a130a320a410) = box27031_11_gram54_run0 :=
  box27031_11_gram54_run0_eq

def box27031_11_gram54 : Tree 12 := .close 23 0x721070a821a771a571a4a17474a1a471874075408430a230541071a484a180a150a1a341a43171a0a130a320a410
private theorem box27031_11_gram54_checked : box27031_11_gram54.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram53_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram54_run (by decide +kernel)

private def box27031_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram53_right.bind (run row27031Orientation.signs 4 0x73a0a130a410a310))).map Grid.toRows)
private def box27031_11_gram55_run0 : Option (Grid 12) := box27031_11_gram55_run0Rows.map Grid.ofRows
private theorem box27031_11_gram55_run0_eq : (box27031_11_gram53_right.bind (run row27031Orientation.signs 4 0x73a0a130a410a310)) = box27031_11_gram55_run0 := by decide +kernel

private theorem box27031_11_gram55_run : box27031_11_gram53_right.bind (run row27031Orientation.signs 4 0x73a0a130a410a310) = box27031_11_gram55_run0 :=
  box27031_11_gram55_run0_eq

private def box27031_11_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram55_run0 0 0 4 7 (-71177256309251) false).map Grid.toRows)
private def box27031_11_gram55_left : Option (Grid 12) := box27031_11_gram55_leftRows.map Grid.ofRows
private theorem box27031_11_gram55_left_eq : splitChild? row27031Orientation.signs box27031_11_gram55_run0 0 0 4 7 (-71177256309251) false = box27031_11_gram55_left := by decide +kernel

private def box27031_11_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram55_run0 0 0 4 7 (-71177256309251) true).map Grid.toRows)
private def box27031_11_gram55_right : Option (Grid 12) := box27031_11_gram55_rightRows.map Grid.ofRows
private theorem box27031_11_gram55_right_eq : splitChild? row27031Orientation.signs box27031_11_gram55_run0 0 0 4 7 (-71177256309251) true = box27031_11_gram55_right := by decide +kernel

private theorem box27031_11_gram56_run : box27031_11_gram55_left.bind (run row27031Orientation.signs 0 0x0) = box27031_11_gram55_left :=
  run_from_zero row27031Orientation.signs 0 box27031_11_gram55_left

private def box27031_11_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram55_left 0 0 0 7 (71177256309250) false).map Grid.toRows)
private def box27031_11_gram56_left : Option (Grid 12) := box27031_11_gram56_leftRows.map Grid.ofRows
private theorem box27031_11_gram56_left_eq : splitChild? row27031Orientation.signs box27031_11_gram55_left 0 0 0 7 (71177256309250) false = box27031_11_gram56_left := by decide +kernel

private def box27031_11_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram55_left 0 0 0 7 (71177256309250) true).map Grid.toRows)
private def box27031_11_gram56_right : Option (Grid 12) := box27031_11_gram56_rightRows.map Grid.ofRows
private theorem box27031_11_gram56_right_eq : splitChild? row27031Orientation.signs box27031_11_gram55_left 0 0 0 7 (71177256309250) true = box27031_11_gram56_right := by decide +kernel

private def box27031_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram56_left.bind (run row27031Orientation.signs 7 0xa471714071307341a47071407120))).map Grid.toRows)
private def box27031_11_gram57_run0 : Option (Grid 12) := box27031_11_gram57_run0Rows.map Grid.ofRows
private theorem box27031_11_gram57_run0_eq : (box27031_11_gram56_left.bind (run row27031Orientation.signs 7 0xa471714071307341a47071407120)) = box27031_11_gram57_run0 := by decide +kernel

private theorem box27031_11_gram57_run : box27031_11_gram56_left.bind (run row27031Orientation.signs 7 0xa471714071307341a47071407120) = box27031_11_gram57_run0 :=
  box27031_11_gram57_run0_eq

def box27031_11_gram57 : Tree 12 := .close 7 0xa471714071307341a47071407120
private theorem box27031_11_gram57_checked : box27031_11_gram57.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram56_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram57_run (by decide +kernel)

private def box27031_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram56_right.bind (run row27031Orientation.signs 11 0x712021a7a1737143734073a0a340a470a27071407320))).map Grid.toRows)
private def box27031_11_gram58_run0 : Option (Grid 12) := box27031_11_gram58_run0Rows.map Grid.ofRows
private theorem box27031_11_gram58_run0_eq : (box27031_11_gram56_right.bind (run row27031Orientation.signs 11 0x712021a7a1737143734073a0a340a470a27071407320)) = box27031_11_gram58_run0 := by decide +kernel

private theorem box27031_11_gram58_run : box27031_11_gram56_right.bind (run row27031Orientation.signs 11 0x712021a7a1737143734073a0a340a470a27071407320) = box27031_11_gram58_run0 :=
  box27031_11_gram58_run0_eq

def box27031_11_gram58 : Tree 12 := .close 11 0x712021a7a1737143734073a0a340a470a27071407320
private theorem box27031_11_gram58_checked : box27031_11_gram58.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram56_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram58_run (by decide +kernel)

def box27031_11_gram56 : Tree 12 := .split 0 0x0 0 7 (71177256309250) box27031_11_gram57 box27031_11_gram58
private theorem box27031_11_gram56_checked : box27031_11_gram56.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram55_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram56_run box27031_11_gram56_left_eq box27031_11_gram56_right_eq box27031_11_gram57_checked box27031_11_gram58_checked

private def box27031_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram55_right.bind (run row27031Orientation.signs 13 0x743173a0a3707140713071a4a4717341a34071307341a4707140))).map Grid.toRows)
private def box27031_11_gram59_run0 : Option (Grid 12) := box27031_11_gram59_run0Rows.map Grid.ofRows
private theorem box27031_11_gram59_run0_eq : (box27031_11_gram55_right.bind (run row27031Orientation.signs 13 0x743173a0a3707140713071a4a4717341a34071307341a4707140)) = box27031_11_gram59_run0 := by decide +kernel

private theorem box27031_11_gram59_run : box27031_11_gram55_right.bind (run row27031Orientation.signs 13 0x743173a0a3707140713071a4a4717341a34071307341a4707140) = box27031_11_gram59_run0 :=
  box27031_11_gram59_run0_eq

def box27031_11_gram59 : Tree 12 := .close 13 0x743173a0a3707140713071a4a4717341a34071307341a4707140
private theorem box27031_11_gram59_checked : box27031_11_gram59.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram55_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram59_run (by decide +kernel)

def box27031_11_gram55 : Tree 12 := .split 4 0x73a0a130a410a310 4 7 (-71177256309251) box27031_11_gram56 box27031_11_gram59
private theorem box27031_11_gram55_checked : box27031_11_gram55.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram53_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram55_run box27031_11_gram55_left_eq box27031_11_gram55_right_eq box27031_11_gram56_checked box27031_11_gram59_checked

def box27031_11_gram53 : Tree 12 := .split 0 0x0 0 10 (-161436592998150) box27031_11_gram54 box27031_11_gram55
private theorem box27031_11_gram53_checked : box27031_11_gram53.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram53_run box27031_11_gram53_left_eq box27031_11_gram53_right_eq box27031_11_gram54_checked box27031_11_gram55_checked

def box27031_11_gram3 : Tree 12 := .split 1 0x7120 4 7 (-116858542213403) box27031_11_gram4 box27031_11_gram53
theorem box27031_11_gram3_checked : box27031_11_gram3.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram3_run box27031_11_gram3_left_eq box27031_11_gram3_right_eq box27031_11_gram4_checked box27031_11_gram53_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
