module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box04.Bounds

/-! # Gram checks for row 11663 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11663_4_gram54_run : box11663_4_gram53_left.bind (run row11663Orientation.signs 0 0x0) = box11663_4_gram53_left :=
  run_from_zero row11663Orientation.signs 0 box11663_4_gram53_left

private def box11663_4_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram53_left 0 0 8 11 (-64837470614227) false).map Grid.toRows)
private def box11663_4_gram54_left : Option (Grid 12) := box11663_4_gram54_leftRows.map Grid.ofRows
private theorem box11663_4_gram54_left_eq : splitChild? row11663Orientation.signs box11663_4_gram53_left 0 0 8 11 (-64837470614227) false = box11663_4_gram54_left := by decide +kernel

private def box11663_4_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram53_left 0 0 8 11 (-64837470614227) true).map Grid.toRows)
private def box11663_4_gram54_right : Option (Grid 12) := box11663_4_gram54_rightRows.map Grid.ofRows
private theorem box11663_4_gram54_right_eq : splitChild? row11663Orientation.signs box11663_4_gram53_left 0 0 8 11 (-64837470614227) true = box11663_4_gram54_right := by decide +kernel

private def box11663_4_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram54_left.bind (run row11663Orientation.signs 2 0x96b882b6))).map Grid.toRows)
private def box11663_4_gram55_run0 : Option (Grid 12) := box11663_4_gram55_run0Rows.map Grid.ofRows
private theorem box11663_4_gram55_run0_eq : (box11663_4_gram54_left.bind (run row11663Orientation.signs 2 0x96b882b6)) = box11663_4_gram55_run0 := by decide +kernel

private theorem box11663_4_gram55_run : box11663_4_gram54_left.bind (run row11663Orientation.signs 2 0x96b882b6) = box11663_4_gram55_run0 :=
  box11663_4_gram55_run0_eq

private def box11663_4_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram55_run0 0 0 3 11 (64837470614226) false).map Grid.toRows)
private def box11663_4_gram55_left : Option (Grid 12) := box11663_4_gram55_leftRows.map Grid.ofRows
private theorem box11663_4_gram55_left_eq : splitChild? row11663Orientation.signs box11663_4_gram55_run0 0 0 3 11 (64837470614226) false = box11663_4_gram55_left := by decide +kernel

private def box11663_4_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram55_run0 0 0 3 11 (64837470614226) true).map Grid.toRows)
private def box11663_4_gram55_right : Option (Grid 12) := box11663_4_gram55_rightRows.map Grid.ofRows
private theorem box11663_4_gram55_right_eq : splitChild? row11663Orientation.signs box11663_4_gram55_run0 0 0 3 11 (64837470614226) true = box11663_4_gram55_right := by decide +kernel

private theorem box11663_4_gram56_run : box11663_4_gram55_left.bind (run row11663Orientation.signs 0 0x0) = box11663_4_gram55_left :=
  run_from_zero row11663Orientation.signs 0 box11663_4_gram55_left

private def box11663_4_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram55_left 0 0 0 11 (91713778142942) false).map Grid.toRows)
private def box11663_4_gram56_left : Option (Grid 12) := box11663_4_gram56_leftRows.map Grid.ofRows
private theorem box11663_4_gram56_left_eq : splitChild? row11663Orientation.signs box11663_4_gram55_left 0 0 0 11 (91713778142942) false = box11663_4_gram56_left := by decide +kernel

private def box11663_4_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram55_left 0 0 0 11 (91713778142942) true).map Grid.toRows)
private def box11663_4_gram56_right : Option (Grid 12) := box11663_4_gram56_rightRows.map Grid.ofRows
private theorem box11663_4_gram56_right_eq : splitChild? row11663Orientation.signs box11663_4_gram55_left 0 0 0 11 (91713778142942) true = box11663_4_gram56_right := by decide +kernel

private def box11663_4_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram56_left.bind (run row11663Orientation.signs 9 0x82b0b26332b0b26332b081b3b26332b0b130))).map Grid.toRows)
private def box11663_4_gram57_run0 : Option (Grid 12) := box11663_4_gram57_run0Rows.map Grid.ofRows
private theorem box11663_4_gram57_run0_eq : (box11663_4_gram56_left.bind (run row11663Orientation.signs 9 0x82b0b26332b0b26332b081b3b26332b0b130)) = box11663_4_gram57_run0 := by decide +kernel

private theorem box11663_4_gram57_run : box11663_4_gram56_left.bind (run row11663Orientation.signs 9 0x82b0b26332b0b26332b081b3b26332b0b130) = box11663_4_gram57_run0 :=
  box11663_4_gram57_run0_eq

private def box11663_4_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram57_run0 0 0 8 11 (-88303735957386) false).map Grid.toRows)
private def box11663_4_gram57_left : Option (Grid 12) := box11663_4_gram57_leftRows.map Grid.ofRows
private theorem box11663_4_gram57_left_eq : splitChild? row11663Orientation.signs box11663_4_gram57_run0 0 0 8 11 (-88303735957386) false = box11663_4_gram57_left := by decide +kernel

private def box11663_4_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram57_run0 0 0 8 11 (-88303735957386) true).map Grid.toRows)
private def box11663_4_gram57_right : Option (Grid 12) := box11663_4_gram57_rightRows.map Grid.ofRows
private theorem box11663_4_gram57_right_eq : splitChild? row11663Orientation.signs box11663_4_gram57_run0 0 0 8 11 (-88303735957386) true = box11663_4_gram57_right := by decide +kernel

private def box11663_4_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram57_left.bind (run row11663Orientation.signs 18 0x61b991b8b19891b661989183613281306130213093b680b6603232b096b860b8b28681b3))).map Grid.toRows)
private def box11663_4_gram58_run0 : Option (Grid 12) := box11663_4_gram58_run0Rows.map Grid.ofRows
private theorem box11663_4_gram58_run0_eq : (box11663_4_gram57_left.bind (run row11663Orientation.signs 18 0x61b991b8b19891b661989183613281306130213093b680b6603232b096b860b8b28681b3)) = box11663_4_gram58_run0 := by decide +kernel

private theorem box11663_4_gram58_run : box11663_4_gram57_left.bind (run row11663Orientation.signs 18 0x61b991b8b19891b661989183613281306130213093b680b6603232b096b860b8b28681b3) = box11663_4_gram58_run0 :=
  box11663_4_gram58_run0_eq

def box11663_4_gram58 : Tree 12 := .close 18 0x61b991b8b19891b661989183613281306130213093b680b6603232b096b860b8b28681b3
private theorem box11663_4_gram58_checked : box11663_4_gram58.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram57_left = true :=
  Tree.checkToFrom_close_eq box11663_4_gram58_run (by decide +kernel)

private def box11663_4_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram57_right.bind (run row11663Orientation.signs 24 0x213021b9928682b39132923132b02130928682b3b263913232b02130928682b3b26332b061306398918393b893b696b8))).map Grid.toRows)
private def box11663_4_gram59_run0 : Option (Grid 12) := box11663_4_gram59_run0Rows.map Grid.ofRows
private theorem box11663_4_gram59_run0_eq : (box11663_4_gram57_right.bind (run row11663Orientation.signs 24 0x213021b9928682b39132923132b02130928682b3b263913232b02130928682b3b26332b061306398918393b893b696b8)) = box11663_4_gram59_run0 := by decide +kernel

private theorem box11663_4_gram59_run : box11663_4_gram57_right.bind (run row11663Orientation.signs 24 0x213021b9928682b39132923132b02130928682b3b263913232b02130928682b3b26332b061306398918393b893b696b8) = box11663_4_gram59_run0 :=
  box11663_4_gram59_run0_eq

private def box11663_4_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram59_run0 0 0 3 11 (41371205271068) false).map Grid.toRows)
private def box11663_4_gram59_left : Option (Grid 12) := box11663_4_gram59_leftRows.map Grid.ofRows
private theorem box11663_4_gram59_left_eq : splitChild? row11663Orientation.signs box11663_4_gram59_run0 0 0 3 11 (41371205271068) false = box11663_4_gram59_left := by decide +kernel

private def box11663_4_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram59_run0 0 0 3 11 (41371205271068) true).map Grid.toRows)
private def box11663_4_gram59_right : Option (Grid 12) := box11663_4_gram59_rightRows.map Grid.ofRows
private theorem box11663_4_gram59_right_eq : splitChild? row11663Orientation.signs box11663_4_gram59_run0 0 0 3 11 (41371205271068) true = box11663_4_gram59_right := by decide +kernel

private def box11663_4_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram59_left.bind (run row11663Orientation.signs 7 0x92319321321021b992b6b263b230))).map Grid.toRows)
private def box11663_4_gram60_run0 : Option (Grid 12) := box11663_4_gram60_run0Rows.map Grid.ofRows
private theorem box11663_4_gram60_run0_eq : (box11663_4_gram59_left.bind (run row11663Orientation.signs 7 0x92319321321021b992b6b263b230)) = box11663_4_gram60_run0 := by decide +kernel

private theorem box11663_4_gram60_run : box11663_4_gram59_left.bind (run row11663Orientation.signs 7 0x92319321321021b992b6b263b230) = box11663_4_gram60_run0 :=
  box11663_4_gram60_run0_eq

def box11663_4_gram60 : Tree 12 := .close 7 0x92319321321021b992b6b263b230
private theorem box11663_4_gram60_checked : box11663_4_gram60.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram59_left = true :=
  Tree.checkToFrom_close_eq box11663_4_gram60_run (by decide +kernel)

private def box11663_4_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram59_right.bind (run row11663Orientation.signs 22 0x21b991b6928682b3b263923163212130321061b921b993b8619882b6928682b3b26391326132923132b0b130))).map Grid.toRows)
private def box11663_4_gram61_run0 : Option (Grid 12) := box11663_4_gram61_run0Rows.map Grid.ofRows
private theorem box11663_4_gram61_run0_eq : (box11663_4_gram59_right.bind (run row11663Orientation.signs 22 0x21b991b6928682b3b263923163212130321061b921b993b8619882b6928682b3b26391326132923132b0b130)) = box11663_4_gram61_run0 := by decide +kernel

private theorem box11663_4_gram61_run : box11663_4_gram59_right.bind (run row11663Orientation.signs 22 0x21b991b6928682b3b263923163212130321061b921b993b8619882b6928682b3b26391326132923132b0b130) = box11663_4_gram61_run0 :=
  box11663_4_gram61_run0_eq

def box11663_4_gram61 : Tree 12 := .close 22 0x21b991b6928682b3b263923163212130321061b921b993b8619882b6928682b3b26391326132923132b0b130
private theorem box11663_4_gram61_checked : box11663_4_gram61.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram59_right = true :=
  Tree.checkToFrom_close_eq box11663_4_gram61_run (by decide +kernel)

def box11663_4_gram59 : Tree 12 := .split 24 0x213021b9928682b39132923132b02130928682b3b263913232b02130928682b3b26332b061306398918393b893b696b8 3 11 (41371205271068) box11663_4_gram60 box11663_4_gram61
private theorem box11663_4_gram59_checked : box11663_4_gram59.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram57_right = true :=
  Tree.checkToFrom_split_eq box11663_4_gram59_run box11663_4_gram59_left_eq box11663_4_gram59_right_eq box11663_4_gram60_checked box11663_4_gram61_checked

def box11663_4_gram57 : Tree 12 := .split 9 0x82b0b26332b0b26332b081b3b26332b0b130 8 11 (-88303735957386) box11663_4_gram58 box11663_4_gram59
private theorem box11663_4_gram57_checked : box11663_4_gram57.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram56_left = true :=
  Tree.checkToFrom_split_eq box11663_4_gram57_run box11663_4_gram57_left_eq box11663_4_gram57_right_eq box11663_4_gram58_checked box11663_4_gram59_checked

private def box11663_4_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram56_right.bind (run row11663Orientation.signs 8 0x82b6b26332b0b230b26332b0b26332b0))).map Grid.toRows)
private def box11663_4_gram62_run0 : Option (Grid 12) := box11663_4_gram62_run0Rows.map Grid.ofRows
private theorem box11663_4_gram62_run0_eq : (box11663_4_gram56_right.bind (run row11663Orientation.signs 8 0x82b6b26332b0b230b26332b0b26332b0)) = box11663_4_gram62_run0 := by decide +kernel

private theorem box11663_4_gram62_run : box11663_4_gram56_right.bind (run row11663Orientation.signs 8 0x82b6b26332b0b230b26332b0b26332b0) = box11663_4_gram62_run0 :=
  box11663_4_gram62_run0_eq

private def box11663_4_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram62_run0 0 0 8 11 (-88303735957386) false).map Grid.toRows)
private def box11663_4_gram62_left : Option (Grid 12) := box11663_4_gram62_leftRows.map Grid.ofRows
private theorem box11663_4_gram62_left_eq : splitChild? row11663Orientation.signs box11663_4_gram62_run0 0 0 8 11 (-88303735957386) false = box11663_4_gram62_left := by decide +kernel

private def box11663_4_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram62_run0 0 0 8 11 (-88303735957386) true).map Grid.toRows)
private def box11663_4_gram62_right : Option (Grid 12) := box11663_4_gram62_rightRows.map Grid.ofRows
private theorem box11663_4_gram62_right_eq : splitChild? row11663Orientation.signs box11663_4_gram62_run0 0 0 8 11 (-88303735957386) true = box11663_4_gram62_right := by decide +kernel

private def box11663_4_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram62_left.bind (run row11663Orientation.signs 5 0xb32032b882b6b28682b3))).map Grid.toRows)
private def box11663_4_gram63_run0 : Option (Grid 12) := box11663_4_gram63_run0Rows.map Grid.ofRows
private theorem box11663_4_gram63_run0_eq : (box11663_4_gram62_left.bind (run row11663Orientation.signs 5 0xb32032b882b6b28682b3)) = box11663_4_gram63_run0 := by decide +kernel

private theorem box11663_4_gram63_run : box11663_4_gram62_left.bind (run row11663Orientation.signs 5 0xb32032b882b6b28682b3) = box11663_4_gram63_run0 :=
  box11663_4_gram63_run0_eq

def box11663_4_gram63 : Tree 12 := .close 5 0xb32032b882b6b28682b3
private theorem box11663_4_gram63_checked : box11663_4_gram63.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram62_left = true :=
  Tree.checkToFrom_close_eq box11663_4_gram63_run (by decide +kernel)

private def box11663_4_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram62_right.bind (run row11663Orientation.signs 8 0xb32032b882b3b283b26332b0b230b320))).map Grid.toRows)
private def box11663_4_gram64_run0 : Option (Grid 12) := box11663_4_gram64_run0Rows.map Grid.ofRows
private theorem box11663_4_gram64_run0_eq : (box11663_4_gram62_right.bind (run row11663Orientation.signs 8 0xb32032b882b3b283b26332b0b230b320)) = box11663_4_gram64_run0 := by decide +kernel

private theorem box11663_4_gram64_run : box11663_4_gram62_right.bind (run row11663Orientation.signs 8 0xb32032b882b3b283b26332b0b230b320) = box11663_4_gram64_run0 :=
  box11663_4_gram64_run0_eq

def box11663_4_gram64 : Tree 12 := .close 8 0xb32032b882b3b283b26332b0b230b320
private theorem box11663_4_gram64_checked : box11663_4_gram64.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram62_right = true :=
  Tree.checkToFrom_close_eq box11663_4_gram64_run (by decide +kernel)

def box11663_4_gram62 : Tree 12 := .split 8 0x82b6b26332b0b230b26332b0b26332b0 8 11 (-88303735957386) box11663_4_gram63 box11663_4_gram64
private theorem box11663_4_gram62_checked : box11663_4_gram62.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram56_right = true :=
  Tree.checkToFrom_split_eq box11663_4_gram62_run box11663_4_gram62_left_eq box11663_4_gram62_right_eq box11663_4_gram63_checked box11663_4_gram64_checked

def box11663_4_gram56 : Tree 12 := .split 0 0x0 0 11 (91713778142942) box11663_4_gram57 box11663_4_gram62
private theorem box11663_4_gram56_checked : box11663_4_gram56.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram55_left = true :=
  Tree.checkToFrom_split_eq box11663_4_gram56_run box11663_4_gram56_left_eq box11663_4_gram56_right_eq box11663_4_gram57_checked box11663_4_gram62_checked

private def box11663_4_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram55_right.bind (run row11663Orientation.signs 2 0x82b6b263))).map Grid.toRows)
private def box11663_4_gram65_run0 : Option (Grid 12) := box11663_4_gram65_run0Rows.map Grid.ofRows
private theorem box11663_4_gram65_run0_eq : (box11663_4_gram55_right.bind (run row11663Orientation.signs 2 0x82b6b263)) = box11663_4_gram65_run0 := by decide +kernel

private theorem box11663_4_gram65_run : box11663_4_gram55_right.bind (run row11663Orientation.signs 2 0x82b6b263) = box11663_4_gram65_run0 :=
  box11663_4_gram65_run0_eq

private def box11663_4_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram65_run0 0 0 0 11 (91713778142942) false).map Grid.toRows)
private def box11663_4_gram65_left : Option (Grid 12) := box11663_4_gram65_leftRows.map Grid.ofRows
private theorem box11663_4_gram65_left_eq : splitChild? row11663Orientation.signs box11663_4_gram65_run0 0 0 0 11 (91713778142942) false = box11663_4_gram65_left := by decide +kernel

private def box11663_4_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram65_run0 0 0 0 11 (91713778142942) true).map Grid.toRows)
private def box11663_4_gram65_right : Option (Grid 12) := box11663_4_gram65_rightRows.map Grid.ofRows
private theorem box11663_4_gram65_right_eq : splitChild? row11663Orientation.signs box11663_4_gram65_run0 0 0 0 11 (91713778142942) true = box11663_4_gram65_right := by decide +kernel

private def box11663_4_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram65_left.bind (run row11663Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box11663_4_gram66_run0 : Option (Grid 12) := box11663_4_gram66_run0Rows.map Grid.ofRows
private theorem box11663_4_gram66_run0_eq : (box11663_4_gram65_left.bind (run row11663Orientation.signs 1 0x90b6)) = box11663_4_gram66_run0 := by decide +kernel

private theorem box11663_4_gram66_run : box11663_4_gram65_left.bind (run row11663Orientation.signs 1 0x90b6) = box11663_4_gram66_run0 :=
  box11663_4_gram66_run0_eq

private def box11663_4_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram66_run0 0 0 3 11 (88303735957384) false).map Grid.toRows)
private def box11663_4_gram66_left : Option (Grid 12) := box11663_4_gram66_leftRows.map Grid.ofRows
private theorem box11663_4_gram66_left_eq : splitChild? row11663Orientation.signs box11663_4_gram66_run0 0 0 3 11 (88303735957384) false = box11663_4_gram66_left := by decide +kernel

private def box11663_4_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram66_run0 0 0 3 11 (88303735957384) true).map Grid.toRows)
private def box11663_4_gram66_right : Option (Grid 12) := box11663_4_gram66_rightRows.map Grid.ofRows
private theorem box11663_4_gram66_right_eq : splitChild? row11663Orientation.signs box11663_4_gram66_run0 0 0 3 11 (88303735957384) true = box11663_4_gram66_right := by decide +kernel

private def box11663_4_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram66_left.bind (run row11663Orientation.signs 4 0x81b361b370b3b130))).map Grid.toRows)
private def box11663_4_gram67_run0 : Option (Grid 12) := box11663_4_gram67_run0Rows.map Grid.ofRows
private theorem box11663_4_gram67_run0_eq : (box11663_4_gram66_left.bind (run row11663Orientation.signs 4 0x81b361b370b3b130)) = box11663_4_gram67_run0 := by decide +kernel

private theorem box11663_4_gram67_run : box11663_4_gram66_left.bind (run row11663Orientation.signs 4 0x81b361b370b3b130) = box11663_4_gram67_run0 :=
  box11663_4_gram67_run0_eq

private def box11663_4_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram67_run0 0 0 8 11 (-88303735957386) false).map Grid.toRows)
private def box11663_4_gram67_left : Option (Grid 12) := box11663_4_gram67_leftRows.map Grid.ofRows
private theorem box11663_4_gram67_left_eq : splitChild? row11663Orientation.signs box11663_4_gram67_run0 0 0 8 11 (-88303735957386) false = box11663_4_gram67_left := by decide +kernel

private def box11663_4_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram67_run0 0 0 8 11 (-88303735957386) true).map Grid.toRows)
private def box11663_4_gram67_right : Option (Grid 12) := box11663_4_gram67_rightRows.map Grid.ofRows
private theorem box11663_4_gram67_right_eq : splitChild? row11663Orientation.signs box11663_4_gram67_run0 0 0 8 11 (-88303735957386) true = box11663_4_gram67_right := by decide +kernel

private def box11663_4_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram67_left.bind (run row11663Orientation.signs 10 0x81b991b8b19891b661989183938096b890b881b3))).map Grid.toRows)
private def box11663_4_gram68_run0 : Option (Grid 12) := box11663_4_gram68_run0Rows.map Grid.ofRows
private theorem box11663_4_gram68_run0_eq : (box11663_4_gram67_left.bind (run row11663Orientation.signs 10 0x81b991b8b19891b661989183938096b890b881b3)) = box11663_4_gram68_run0 := by decide +kernel

private theorem box11663_4_gram68_run : box11663_4_gram67_left.bind (run row11663Orientation.signs 10 0x81b991b8b19891b661989183938096b890b881b3) = box11663_4_gram68_run0 :=
  box11663_4_gram68_run0_eq

def box11663_4_gram68 : Tree 12 := .close 10 0x81b991b8b19891b661989183938096b890b881b3
private theorem box11663_4_gram68_checked : box11663_4_gram68.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram67_left = true :=
  Tree.checkToFrom_close_eq box11663_4_gram68_run (by decide +kernel)

private def box11663_4_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram67_right.bind (run row11663Orientation.signs 32 0x761061b96198b192913260329231213021b993b893b291329231b286928693b2923182b032b02130b286913282b032b0b286928682b0b28682b02130b28682b093b676b39183b26332b09380b26096b893b863b890b860b8))).map Grid.toRows)
private def box11663_4_gram69_run0 : Option (Grid 12) := box11663_4_gram69_run0Rows.map Grid.ofRows
private theorem box11663_4_gram69_run0_eq : (box11663_4_gram67_right.bind (run row11663Orientation.signs 32 0x761061b96198b192913260329231213021b993b893b291329231b286928693b2923182b032b02130b286913282b032b0b286928682b0b28682b02130b28682b093b676b39183b26332b09380b26096b893b863b890b860b8)) = box11663_4_gram69_run0 := by decide +kernel

private def box11663_4_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram69_run0.bind (run row11663Orientation.signs 12 0x761061b96198b192913260329231213021b993b893b29132))).map Grid.toRows)
private def box11663_4_gram69_run32 : Option (Grid 12) := box11663_4_gram69_run32Rows.map Grid.ofRows
private theorem box11663_4_gram69_run32_eq : (box11663_4_gram69_run0.bind (run row11663Orientation.signs 12 0x761061b96198b192913260329231213021b993b893b29132)) = box11663_4_gram69_run32 := by decide +kernel

private theorem box11663_4_gram69_run : box11663_4_gram67_right.bind (run row11663Orientation.signs 44 0x761061b96198b192913260329231213021b993b893b291329231b286928693b2923182b032b02130b286913282b032b0b286928682b0b28682b02130b28682b093b676b39183b26332b09380b26096b893b863b890b860b8) = box11663_4_gram69_run32 :=
  run_from_eq row11663Orientation.signs 32 12 0x761061b96198b192913260329231213021b993b893b291329231b286928693b2923182b032b02130b286913282b032b0b286928682b0b28682b02130b28682b093b676b39183b26332b09380b26096b893b863b890b860b8 box11663_4_gram69_run0_eq (box11663_4_gram69_run32_eq)

def box11663_4_gram69 : Tree 12 := .close 44 0x761061b96198b192913260329231213021b993b893b291329231b286928693b2923182b032b02130b286913282b032b0b286928682b0b28682b02130b28682b093b676b39183b26332b09380b26096b893b863b890b860b8
private theorem box11663_4_gram69_checked : box11663_4_gram69.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram67_right = true :=
  Tree.checkToFrom_close_eq box11663_4_gram69_run (by decide +kernel)

def box11663_4_gram67 : Tree 12 := .split 4 0x81b361b370b3b130 8 11 (-88303735957386) box11663_4_gram68 box11663_4_gram69
private theorem box11663_4_gram67_checked : box11663_4_gram67.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram66_left = true :=
  Tree.checkToFrom_split_eq box11663_4_gram67_run box11663_4_gram67_left_eq box11663_4_gram67_right_eq box11663_4_gram68_checked box11663_4_gram69_checked

private def box11663_4_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram66_right.bind (run row11663Orientation.signs 32 0x40b990b8b4988491b481908140818431903180314031938081b991b8b19881b991b6439190316170619881b991b671836170873096b860b86198918371837083603293803260b830873093b890b860b887b376b381b380b370b3b130))).map Grid.toRows)
private def box11663_4_gram70_run0 : Option (Grid 12) := box11663_4_gram70_run0Rows.map Grid.ofRows
private theorem box11663_4_gram70_run0_eq : (box11663_4_gram66_right.bind (run row11663Orientation.signs 32 0x40b990b8b4988491b481908140818431903180314031938081b991b8b19881b991b6439190316170619881b991b671836170873096b860b86198918371837083603293803260b830873093b890b860b887b376b381b380b370b3b130)) = box11663_4_gram70_run0 := by decide +kernel

private def box11663_4_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram70_run0.bind (run row11663Orientation.signs 14 0x40b990b8b4988491b481908140818431903180314031938081b991b8))).map Grid.toRows)
private def box11663_4_gram70_run32 : Option (Grid 12) := box11663_4_gram70_run32Rows.map Grid.ofRows
private theorem box11663_4_gram70_run32_eq : (box11663_4_gram70_run0.bind (run row11663Orientation.signs 14 0x40b990b8b4988491b481908140818431903180314031938081b991b8)) = box11663_4_gram70_run32 := by decide +kernel

private theorem box11663_4_gram70_run : box11663_4_gram66_right.bind (run row11663Orientation.signs 46 0x40b990b8b4988491b481908140818431903180314031938081b991b8b19881b991b6439190316170619881b991b671836170873096b860b86198918371837083603293803260b830873093b890b860b887b376b381b380b370b3b130) = box11663_4_gram70_run32 :=
  run_from_eq row11663Orientation.signs 32 14 0x40b990b8b4988491b481908140818431903180314031938081b991b8b19881b991b6439190316170619881b991b671836170873096b860b86198918371837083603293803260b830873093b890b860b887b376b381b380b370b3b130 box11663_4_gram70_run0_eq (box11663_4_gram70_run32_eq)

def box11663_4_gram70 : Tree 12 := .close 46 0x40b990b8b4988491b481908140818431903180314031938081b991b8b19881b991b6439190316170619881b991b671836170873096b860b86198918371837083603293803260b830873093b890b860b887b376b381b380b370b3b130
private theorem box11663_4_gram70_checked : box11663_4_gram70.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram66_right = true :=
  Tree.checkToFrom_close_eq box11663_4_gram70_run (by decide +kernel)

def box11663_4_gram66 : Tree 12 := .split 1 0x90b6 3 11 (88303735957384) box11663_4_gram67 box11663_4_gram70
private theorem box11663_4_gram66_checked : box11663_4_gram66.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram65_left = true :=
  Tree.checkToFrom_split_eq box11663_4_gram66_run box11663_4_gram66_left_eq box11663_4_gram66_right_eq box11663_4_gram67_checked box11663_4_gram70_checked

private theorem box11663_4_gram71_run : box11663_4_gram65_right.bind (run row11663Orientation.signs 0 0x0) = box11663_4_gram65_right :=
  run_from_zero row11663Orientation.signs 0 box11663_4_gram65_right

private def box11663_4_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram65_right 0 0 3 11 (88303735957384) false).map Grid.toRows)
private def box11663_4_gram71_left : Option (Grid 12) := box11663_4_gram71_leftRows.map Grid.ofRows
private theorem box11663_4_gram71_left_eq : splitChild? row11663Orientation.signs box11663_4_gram65_right 0 0 3 11 (88303735957384) false = box11663_4_gram71_left := by decide +kernel

private def box11663_4_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram65_right 0 0 3 11 (88303735957384) true).map Grid.toRows)
private def box11663_4_gram71_right : Option (Grid 12) := box11663_4_gram71_rightRows.map Grid.ofRows
private theorem box11663_4_gram71_right_eq : splitChild? row11663Orientation.signs box11663_4_gram65_right 0 0 3 11 (88303735957384) true = box11663_4_gram71_right := by decide +kernel

private def box11663_4_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram71_left.bind (run row11663Orientation.signs 12 0xb263603232b0b26332b090b681b360b3b26332b0b230b130))).map Grid.toRows)
private def box11663_4_gram72_run0 : Option (Grid 12) := box11663_4_gram72_run0Rows.map Grid.ofRows
private theorem box11663_4_gram72_run0_eq : (box11663_4_gram71_left.bind (run row11663Orientation.signs 12 0xb263603232b0b26332b090b681b360b3b26332b0b230b130)) = box11663_4_gram72_run0 := by decide +kernel

private theorem box11663_4_gram72_run : box11663_4_gram71_left.bind (run row11663Orientation.signs 12 0xb263603232b0b26332b090b681b360b3b26332b0b230b130) = box11663_4_gram72_run0 :=
  box11663_4_gram72_run0_eq

private def box11663_4_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram72_run0 0 0 8 11 (-88303735957386) false).map Grid.toRows)
private def box11663_4_gram72_left : Option (Grid 12) := box11663_4_gram72_leftRows.map Grid.ofRows
private theorem box11663_4_gram72_left_eq : splitChild? row11663Orientation.signs box11663_4_gram72_run0 0 0 8 11 (-88303735957386) false = box11663_4_gram72_left := by decide +kernel

private def box11663_4_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram72_run0 0 0 8 11 (-88303735957386) true).map Grid.toRows)
private def box11663_4_gram72_right : Option (Grid 12) := box11663_4_gram72_rightRows.map Grid.ofRows
private theorem box11663_4_gram72_right_eq : splitChild? row11663Orientation.signs box11663_4_gram72_run0 0 0 8 11 (-88303735957386) true = box11663_4_gram72_right := by decide +kernel

private def box11663_4_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram72_left.bind (run row11663Orientation.signs 23 0x9043409193814381908140818431803181b991b890b8b19880b6b0869183603232b09380813093b890b860b880b6))).map Grid.toRows)
private def box11663_4_gram73_run0 : Option (Grid 12) := box11663_4_gram73_run0Rows.map Grid.ofRows
private theorem box11663_4_gram73_run0_eq : (box11663_4_gram72_left.bind (run row11663Orientation.signs 23 0x9043409193814381908140818431803181b991b890b8b19880b6b0869183603232b09380813093b890b860b880b6)) = box11663_4_gram73_run0 := by decide +kernel

private theorem box11663_4_gram73_run : box11663_4_gram72_left.bind (run row11663Orientation.signs 23 0x9043409193814381908140818431803181b991b890b8b19880b6b0869183603232b09380813093b890b860b880b6) = box11663_4_gram73_run0 :=
  box11663_4_gram73_run0_eq

def box11663_4_gram73 : Tree 12 := .close 23 0x9043409193814381908140818431803181b991b890b8b19880b6b0869183603232b09380813093b890b860b880b6
private theorem box11663_4_gram73_checked : box11663_4_gram73.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram72_left = true :=
  Tree.checkToFrom_close_eq box11663_4_gram73_run (by decide +kernel)

private def box11663_4_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram72_right.bind (run row11663Orientation.signs 25 0x93212130321021b992b6b2969362923193b893b29132923193b292319132213092b69183b26332b093b6b26396b893b863b8))).map Grid.toRows)
private def box11663_4_gram74_run0 : Option (Grid 12) := box11663_4_gram74_run0Rows.map Grid.ofRows
private theorem box11663_4_gram74_run0_eq : (box11663_4_gram72_right.bind (run row11663Orientation.signs 25 0x93212130321021b992b6b2969362923193b893b29132923193b292319132213092b69183b26332b093b6b26396b893b863b8)) = box11663_4_gram74_run0 := by decide +kernel

private theorem box11663_4_gram74_run : box11663_4_gram72_right.bind (run row11663Orientation.signs 25 0x93212130321021b992b6b2969362923193b893b29132923193b292319132213092b69183b26332b093b6b26396b893b863b8) = box11663_4_gram74_run0 :=
  box11663_4_gram74_run0_eq

def box11663_4_gram74 : Tree 12 := .close 25 0x93212130321021b992b6b2969362923193b893b29132923193b292319132213092b69183b26332b093b6b26396b893b863b8
private theorem box11663_4_gram74_checked : box11663_4_gram74.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram72_right = true :=
  Tree.checkToFrom_close_eq box11663_4_gram74_run (by decide +kernel)

def box11663_4_gram72 : Tree 12 := .split 12 0xb263603232b0b26332b090b681b360b3b26332b0b230b130 8 11 (-88303735957386) box11663_4_gram73 box11663_4_gram74
private theorem box11663_4_gram72_checked : box11663_4_gram72.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram71_left = true :=
  Tree.checkToFrom_split_eq box11663_4_gram72_run box11663_4_gram72_left_eq box11663_4_gram72_right_eq box11663_4_gram73_checked box11663_4_gram74_checked

private def box11663_4_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram71_right.bind (run row11663Orientation.signs 4 0x82b690b6b263b130))).map Grid.toRows)
private def box11663_4_gram75_run0 : Option (Grid 12) := box11663_4_gram75_run0Rows.map Grid.ofRows
private theorem box11663_4_gram75_run0_eq : (box11663_4_gram71_right.bind (run row11663Orientation.signs 4 0x82b690b6b263b130)) = box11663_4_gram75_run0 := by decide +kernel

private theorem box11663_4_gram75_run : box11663_4_gram71_right.bind (run row11663Orientation.signs 4 0x82b690b6b263b130) = box11663_4_gram75_run0 :=
  box11663_4_gram75_run0_eq

private def box11663_4_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram75_run0 0 0 8 11 (-88303735957386) false).map Grid.toRows)
private def box11663_4_gram75_left : Option (Grid 12) := box11663_4_gram75_leftRows.map Grid.ofRows
private theorem box11663_4_gram75_left_eq : splitChild? row11663Orientation.signs box11663_4_gram75_run0 0 0 8 11 (-88303735957386) false = box11663_4_gram75_left := by decide +kernel

private def box11663_4_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram75_run0 0 0 8 11 (-88303735957386) true).map Grid.toRows)
private def box11663_4_gram75_right : Option (Grid 12) := box11663_4_gram75_rightRows.map Grid.ofRows
private theorem box11663_4_gram75_right_eq : splitChild? row11663Orientation.signs box11663_4_gram75_run0 0 0 8 11 (-88303735957386) true = box11663_4_gram75_right := by decide +kernel

private def box11663_4_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram75_left.bind (run row11663Orientation.signs 32 0x908440938431403184909310431081b991b890b8b198409880b6b08660328491843190314031932132b09380213081b991b8b1986098b28692864391903182b032b09380b2809130813090b880b6b2869083603282b032b09380b26096b893b890b860b882b680b681b3))).map Grid.toRows)
private def box11663_4_gram76_run0 : Option (Grid 12) := box11663_4_gram76_run0Rows.map Grid.ofRows
private theorem box11663_4_gram76_run0_eq : (box11663_4_gram75_left.bind (run row11663Orientation.signs 32 0x908440938431403184909310431081b991b890b8b198409880b6b08660328491843190314031932132b09380213081b991b8b1986098b28692864391903182b032b09380b2809130813090b880b6b2869083603282b032b09380b26096b893b890b860b882b680b681b3)) = box11663_4_gram76_run0 := by decide +kernel

private def box11663_4_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram76_run0.bind (run row11663Orientation.signs 21 0x908440938431403184909310431081b991b890b8b198409880b6b08660328491843190314031932132b0))).map Grid.toRows)
private def box11663_4_gram76_run32 : Option (Grid 12) := box11663_4_gram76_run32Rows.map Grid.ofRows
private theorem box11663_4_gram76_run32_eq : (box11663_4_gram76_run0.bind (run row11663Orientation.signs 21 0x908440938431403184909310431081b991b890b8b198409880b6b08660328491843190314031932132b0)) = box11663_4_gram76_run32 := by decide +kernel

private theorem box11663_4_gram76_run : box11663_4_gram75_left.bind (run row11663Orientation.signs 53 0x908440938431403184909310431081b991b890b8b198409880b6b08660328491843190314031932132b09380213081b991b8b1986098b28692864391903182b032b09380b2809130813090b880b6b2869083603282b032b09380b26096b893b890b860b882b680b681b3) = box11663_4_gram76_run32 :=
  run_from_eq row11663Orientation.signs 32 21 0x908440938431403184909310431081b991b890b8b198409880b6b08660328491843190314031932132b09380213081b991b8b1986098b28692864391903182b032b09380b2809130813090b880b6b2869083603282b032b09380b26096b893b890b860b882b680b681b3 box11663_4_gram76_run0_eq (box11663_4_gram76_run32_eq)

def box11663_4_gram76 : Tree 12 := .close 53 0x908440938431403184909310431081b991b890b8b198409880b6b08660328491843190314031932132b09380213081b991b8b1986098b28692864391903182b032b09380b2809130813090b880b6b2869083603282b032b09380b26096b893b890b860b882b680b681b3
private theorem box11663_4_gram76_checked : box11663_4_gram76.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram75_left = true :=
  Tree.checkToFrom_close_eq box11663_4_gram76_run (by decide +kernel)

private def box11663_4_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram75_right.bind (run row11663Orientation.signs 18 0xb28682b0b286928682b032b0b28682b0b28682b0b28682b0b28682b0b26096b893b860b8))).map Grid.toRows)
private def box11663_4_gram77_run0 : Option (Grid 12) := box11663_4_gram77_run0Rows.map Grid.ofRows
private theorem box11663_4_gram77_run0_eq : (box11663_4_gram75_right.bind (run row11663Orientation.signs 18 0xb28682b0b286928682b032b0b28682b0b28682b0b28682b0b28682b0b26096b893b860b8)) = box11663_4_gram77_run0 := by decide +kernel

private theorem box11663_4_gram77_run : box11663_4_gram75_right.bind (run row11663Orientation.signs 18 0xb28682b0b286928682b032b0b28682b0b28682b0b28682b0b28682b0b26096b893b860b8) = box11663_4_gram77_run0 :=
  box11663_4_gram77_run0_eq

private def box11663_4_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram77_run0 0 0 0 11 (110700658897981) false).map Grid.toRows)
private def box11663_4_gram77_left : Option (Grid 12) := box11663_4_gram77_leftRows.map Grid.ofRows
private theorem box11663_4_gram77_left_eq : splitChild? row11663Orientation.signs box11663_4_gram77_run0 0 0 0 11 (110700658897981) false = box11663_4_gram77_left := by decide +kernel

private def box11663_4_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram77_run0 0 0 0 11 (110700658897981) true).map Grid.toRows)
private def box11663_4_gram77_right : Option (Grid 12) := box11663_4_gram77_rightRows.map Grid.ofRows
private theorem box11663_4_gram77_right_eq : splitChild? row11663Orientation.signs box11663_4_gram77_run0 0 0 0 11 (110700658897981) true = box11663_4_gram77_right := by decide +kernel

private def box11663_4_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram77_left.bind (run row11663Orientation.signs 32 0x2061603163212130321061b921b96198b28692869132613260329231932182b032b09380213090b6b28692869083932182b032b06170213060b8619880b6b286928681b370b39132603282b032b0b1302130))).map Grid.toRows)
private def box11663_4_gram78_run0 : Option (Grid 12) := box11663_4_gram78_run0Rows.map Grid.ofRows
private theorem box11663_4_gram78_run0_eq : (box11663_4_gram77_left.bind (run row11663Orientation.signs 32 0x2061603163212130321061b921b96198b28692869132613260329231932182b032b09380213090b6b28692869083932182b032b06170213060b8619880b6b286928681b370b39132603282b032b0b1302130)) = box11663_4_gram78_run0 := by decide +kernel

private def box11663_4_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram78_run0.bind (run row11663Orientation.signs 9 0x2061603163212130321061b921b96198b286))).map Grid.toRows)
private def box11663_4_gram78_run32 : Option (Grid 12) := box11663_4_gram78_run32Rows.map Grid.ofRows
private theorem box11663_4_gram78_run32_eq : (box11663_4_gram78_run0.bind (run row11663Orientation.signs 9 0x2061603163212130321061b921b96198b286)) = box11663_4_gram78_run32 := by decide +kernel

private theorem box11663_4_gram78_run : box11663_4_gram77_left.bind (run row11663Orientation.signs 41 0x2061603163212130321061b921b96198b28692869132613260329231932182b032b09380213090b6b28692869083932182b032b06170213060b8619880b6b286928681b370b39132603282b032b0b1302130) = box11663_4_gram78_run32 :=
  run_from_eq row11663Orientation.signs 32 9 0x2061603163212130321061b921b96198b28692869132613260329231932182b032b09380213090b6b28692869083932182b032b06170213060b8619880b6b286928681b370b39132603282b032b0b1302130 box11663_4_gram78_run0_eq (box11663_4_gram78_run32_eq)

def box11663_4_gram78 : Tree 12 := .close 41 0x2061603163212130321061b921b96198b28692869132613260329231932182b032b09380213090b6b28692869083932182b032b06170213060b8619880b6b286928681b370b39132603282b032b0b1302130
private theorem box11663_4_gram78_checked : box11663_4_gram78.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram77_left = true :=
  Tree.checkToFrom_close_eq box11663_4_gram78_run (by decide +kernel)

private def box11663_4_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram77_right.bind (run row11663Orientation.signs 32 0x964343929342634264324361932132b0b2602140642063206198609891b642a56493a29342934093904140319321a4909380431040932163a09243619041923140319321402193802130619890b664934293908321636432613260324391932132b093808130213091b8a0b860b8619890b680b6b286928642a56493a29342939083a073a392913260324391932182b032b093808130213061b890b860b880b6b286928681b370b39132603282b032b0b1302130))).map Grid.toRows)
private def box11663_4_gram79_run0 : Option (Grid 12) := box11663_4_gram79_run0Rows.map Grid.ofRows
private theorem box11663_4_gram79_run0_eq : (box11663_4_gram77_right.bind (run row11663Orientation.signs 32 0x964343929342634264324361932132b0b2602140642063206198609891b642a56493a29342934093904140319321a4909380431040932163a09243619041923140319321402193802130619890b664934293908321636432613260324391932132b093808130213091b8a0b860b8619890b680b6b286928642a56493a29342939083a073a392913260324391932182b032b093808130213061b890b860b880b6b286928681b370b39132603282b032b0b1302130)) = box11663_4_gram79_run0 := by decide +kernel

private def box11663_4_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram79_run0.bind (run row11663Orientation.signs 32 0x964343929342634264324361932132b0b2602140642063206198609891b642a56493a29342934093904140319321a4909380431040932163a09243619041923140319321402193802130619890b664934293908321636432613260324391932132b093808130213091b8a0b860b8619890b680b6))).map Grid.toRows)
private def box11663_4_gram79_run32 : Option (Grid 12) := box11663_4_gram79_run32Rows.map Grid.ofRows
private theorem box11663_4_gram79_run32_eq : (box11663_4_gram79_run0.bind (run row11663Orientation.signs 32 0x964343929342634264324361932132b0b2602140642063206198609891b642a56493a29342934093904140319321a4909380431040932163a09243619041923140319321402193802130619890b664934293908321636432613260324391932132b093808130213091b8a0b860b8619890b680b6)) = box11663_4_gram79_run32 := by decide +kernel

private def box11663_4_gram79_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram79_run32.bind (run row11663Orientation.signs 26 0x964343929342634264324361932132b0b2602140642063206198609891b642a56493a29342934093904140319321a49093804310))).map Grid.toRows)
private def box11663_4_gram79_run64 : Option (Grid 12) := box11663_4_gram79_run64Rows.map Grid.ofRows
private theorem box11663_4_gram79_run64_eq : (box11663_4_gram79_run32.bind (run row11663Orientation.signs 26 0x964343929342634264324361932132b0b2602140642063206198609891b642a56493a29342934093904140319321a49093804310)) = box11663_4_gram79_run64 := by decide +kernel

private theorem box11663_4_gram79_run : box11663_4_gram77_right.bind (run row11663Orientation.signs 90 0x964343929342634264324361932132b0b2602140642063206198609891b642a56493a29342934093904140319321a4909380431040932163a09243619041923140319321402193802130619890b664934293908321636432613260324391932132b093808130213091b8a0b860b8619890b680b6b286928642a56493a29342939083a073a392913260324391932182b032b093808130213061b890b860b880b6b286928681b370b39132603282b032b0b1302130) = box11663_4_gram79_run64 :=
  run_from_eq row11663Orientation.signs 32 58 0x964343929342634264324361932132b0b2602140642063206198609891b642a56493a29342934093904140319321a4909380431040932163a09243619041923140319321402193802130619890b664934293908321636432613260324391932132b093808130213091b8a0b860b8619890b680b6b286928642a56493a29342939083a073a392913260324391932182b032b093808130213061b890b860b880b6b286928681b370b39132603282b032b0b1302130 box11663_4_gram79_run0_eq (run_from_eq row11663Orientation.signs 32 26 0x964343929342634264324361932132b0b2602140642063206198609891b642a56493a29342934093904140319321a4909380431040932163a09243619041923140319321402193802130619890b664934293908321636432613260324391932132b093808130213091b8a0b860b8619890b680b6 box11663_4_gram79_run32_eq (box11663_4_gram79_run64_eq))

def box11663_4_gram79 : Tree 12 := .close 90 0x964343929342634264324361932132b0b2602140642063206198609891b642a56493a29342934093904140319321a4909380431040932163a09243619041923140319321402193802130619890b664934293908321636432613260324391932132b093808130213091b8a0b860b8619890b680b6b286928642a56493a29342939083a073a392913260324391932182b032b093808130213061b890b860b880b6b286928681b370b39132603282b032b0b1302130
private theorem box11663_4_gram79_checked : box11663_4_gram79.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram77_right = true :=
  Tree.checkToFrom_close_eq box11663_4_gram79_run (by decide +kernel)

def box11663_4_gram77 : Tree 12 := .split 18 0xb28682b0b286928682b032b0b28682b0b28682b0b28682b0b28682b0b26096b893b860b8 0 11 (110700658897981) box11663_4_gram78 box11663_4_gram79
private theorem box11663_4_gram77_checked : box11663_4_gram77.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram75_right = true :=
  Tree.checkToFrom_split_eq box11663_4_gram77_run box11663_4_gram77_left_eq box11663_4_gram77_right_eq box11663_4_gram78_checked box11663_4_gram79_checked

def box11663_4_gram75 : Tree 12 := .split 4 0x82b690b6b263b130 8 11 (-88303735957386) box11663_4_gram76 box11663_4_gram77
private theorem box11663_4_gram75_checked : box11663_4_gram75.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram71_right = true :=
  Tree.checkToFrom_split_eq box11663_4_gram75_run box11663_4_gram75_left_eq box11663_4_gram75_right_eq box11663_4_gram76_checked box11663_4_gram77_checked

def box11663_4_gram71 : Tree 12 := .split 0 0x0 3 11 (88303735957384) box11663_4_gram72 box11663_4_gram75
private theorem box11663_4_gram71_checked : box11663_4_gram71.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram65_right = true :=
  Tree.checkToFrom_split_eq box11663_4_gram71_run box11663_4_gram71_left_eq box11663_4_gram71_right_eq box11663_4_gram72_checked box11663_4_gram75_checked

def box11663_4_gram65 : Tree 12 := .split 2 0x82b6b263 0 11 (91713778142942) box11663_4_gram66 box11663_4_gram71
private theorem box11663_4_gram65_checked : box11663_4_gram65.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram55_right = true :=
  Tree.checkToFrom_split_eq box11663_4_gram65_run box11663_4_gram65_left_eq box11663_4_gram65_right_eq box11663_4_gram66_checked box11663_4_gram71_checked

def box11663_4_gram55 : Tree 12 := .split 2 0x96b882b6 3 11 (64837470614226) box11663_4_gram56 box11663_4_gram65
private theorem box11663_4_gram55_checked : box11663_4_gram55.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram54_left = true :=
  Tree.checkToFrom_split_eq box11663_4_gram55_run box11663_4_gram55_left_eq box11663_4_gram55_right_eq box11663_4_gram56_checked box11663_4_gram65_checked

private def box11663_4_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram54_right.bind (run row11663Orientation.signs 11 0x96b893b8b89696b8b89696b8b89696b890b6b89696b8))).map Grid.toRows)
private def box11663_4_gram80_run0 : Option (Grid 12) := box11663_4_gram80_run0Rows.map Grid.ofRows
private theorem box11663_4_gram80_run0_eq : (box11663_4_gram54_right.bind (run row11663Orientation.signs 11 0x96b893b8b89696b8b89696b8b89696b890b6b89696b8)) = box11663_4_gram80_run0 := by decide +kernel

private theorem box11663_4_gram80_run : box11663_4_gram54_right.bind (run row11663Orientation.signs 11 0x96b893b8b89696b8b89696b8b89696b890b6b89696b8) = box11663_4_gram80_run0 :=
  box11663_4_gram80_run0_eq

private def box11663_4_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram80_run0 0 0 3 11 (64837470614226) false).map Grid.toRows)
private def box11663_4_gram80_left : Option (Grid 12) := box11663_4_gram80_leftRows.map Grid.ofRows
private theorem box11663_4_gram80_left_eq : splitChild? row11663Orientation.signs box11663_4_gram80_run0 0 0 3 11 (64837470614226) false = box11663_4_gram80_left := by decide +kernel

private def box11663_4_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram80_run0 0 0 3 11 (64837470614226) true).map Grid.toRows)
private def box11663_4_gram80_right : Option (Grid 12) := box11663_4_gram80_rightRows.map Grid.ofRows
private theorem box11663_4_gram80_right_eq : splitChild? row11663Orientation.signs box11663_4_gram80_run0 0 0 3 11 (64837470614226) true = box11663_4_gram80_right := by decide +kernel

private def box11663_4_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram80_left.bind (run row11663Orientation.signs 32 0x819691868193619391838163613293212130321093b86398b8969286826391632163613221303210619882b681939183b2638163216332b06130213096b893b860b863986198b89681939183b2638163603232b0613096b893b860b86398b896b2636032326096b893b860b8639893b6b896))).map Grid.toRows)
private def box11663_4_gram81_run0 : Option (Grid 12) := box11663_4_gram81_run0Rows.map Grid.ofRows
private theorem box11663_4_gram81_run0_eq : (box11663_4_gram80_left.bind (run row11663Orientation.signs 32 0x819691868193619391838163613293212130321093b86398b8969286826391632163613221303210619882b681939183b2638163216332b06130213096b893b860b863986198b89681939183b2638163603232b0613096b893b860b86398b896b2636032326096b893b860b8639893b6b896)) = box11663_4_gram81_run0 := by decide +kernel

private def box11663_4_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram81_run0.bind (run row11663Orientation.signs 25 0x819691868193619391838163613293212130321093b86398b8969286826391632163613221303210619882b681939183b263))).map Grid.toRows)
private def box11663_4_gram81_run32 : Option (Grid 12) := box11663_4_gram81_run32Rows.map Grid.ofRows
private theorem box11663_4_gram81_run32_eq : (box11663_4_gram81_run0.bind (run row11663Orientation.signs 25 0x819691868193619391838163613293212130321093b86398b8969286826391632163613221303210619882b681939183b263)) = box11663_4_gram81_run32 := by decide +kernel

private theorem box11663_4_gram81_run : box11663_4_gram80_left.bind (run row11663Orientation.signs 57 0x819691868193619391838163613293212130321093b86398b8969286826391632163613221303210619882b681939183b2638163216332b06130213096b893b860b863986198b89681939183b2638163603232b0613096b893b860b86398b896b2636032326096b893b860b8639893b6b896) = box11663_4_gram81_run32 :=
  run_from_eq row11663Orientation.signs 32 25 0x819691868193619391838163613293212130321093b86398b8969286826391632163613221303210619882b681939183b2638163216332b06130213096b893b860b863986198b89681939183b2638163603232b0613096b893b860b86398b896b2636032326096b893b860b8639893b6b896 box11663_4_gram81_run0_eq (box11663_4_gram81_run32_eq)

def box11663_4_gram81 : Tree 12 := .close 57 0x819691868193619391838163613293212130321093b86398b8969286826391632163613221303210619882b681939183b2638163216332b06130213096b893b860b863986198b89681939183b2638163603232b0613096b893b860b86398b896b2636032326096b893b860b8639893b6b896
private theorem box11663_4_gram81_checked : box11663_4_gram81.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram80_left = true :=
  Tree.checkToFrom_close_eq box11663_4_gram81_run (by decide +kernel)

private def box11663_4_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram80_right.bind (run row11663Orientation.signs 32 0x93212130931090b632969286219392639132603292319031932132b021409130213082b9609892b690b6b296b096b286928660329041923140318290329021304310609882b690b692864263406360324361923190314031829032909130213064b996b893b863986198609890b6b8969286923190318290b480326091302130609882b690b68163603243919231903140318490326091306130213096b893b86398609890b6b8968493b263926360324391903140313260913096b893b890b863986098b8966032439190313260913096b893b890b860b8639892b6b896918396b893b893b6b89681b363b8b130))).map Grid.toRows)
private def box11663_4_gram82_run0 : Option (Grid 12) := box11663_4_gram82_run0Rows.map Grid.ofRows
private theorem box11663_4_gram82_run0_eq : (box11663_4_gram80_right.bind (run row11663Orientation.signs 32 0x93212130931090b632969286219392639132603292319031932132b021409130213082b9609892b690b6b296b096b286928660329041923140318290329021304310609882b690b692864263406360324361923190314031829032909130213064b996b893b863986198609890b6b8969286923190318290b480326091302130609882b690b68163603243919231903140318490326091306130213096b893b86398609890b6b8968493b263926360324391903140313260913096b893b890b863986098b8966032439190313260913096b893b890b860b8639892b6b896918396b893b893b6b89681b363b8b130)) = box11663_4_gram82_run0 := by decide +kernel

private def box11663_4_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram82_run0.bind (run row11663Orientation.signs 32 0x93212130931090b632969286219392639132603292319031932132b021409130213082b9609892b690b6b296b096b286928660329041923140318290329021304310609882b690b692864263406360324361923190314031829032909130213064b996b893b863986198609890b6b8969286923190318290b480326091302130609882b690b68163603243919231903140318490326091306130213096b893b86398609890b6b8968493b2639263))).map Grid.toRows)
private def box11663_4_gram82_run32 : Option (Grid 12) := box11663_4_gram82_run32Rows.map Grid.ofRows
private theorem box11663_4_gram82_run32_eq : (box11663_4_gram82_run0.bind (run row11663Orientation.signs 32 0x93212130931090b632969286219392639132603292319031932132b021409130213082b9609892b690b6b296b096b286928660329041923140318290329021304310609882b690b692864263406360324361923190314031829032909130213064b996b893b863986198609890b6b8969286923190318290b480326091302130609882b690b68163603243919231903140318490326091306130213096b893b86398609890b6b8968493b2639263)) = box11663_4_gram82_run32 := by decide +kernel

private def box11663_4_gram82_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram82_run32.bind (run row11663Orientation.signs 32 0x93212130931090b632969286219392639132603292319031932132b021409130213082b9609892b690b6b296b096b286928660329041923140318290329021304310609882b690b692864263406360324361923190314031829032909130213064b996b893b863986198609890b6))).map Grid.toRows)
private def box11663_4_gram82_run64 : Option (Grid 12) := box11663_4_gram82_run64Rows.map Grid.ofRows
private theorem box11663_4_gram82_run64_eq : (box11663_4_gram82_run32.bind (run row11663Orientation.signs 32 0x93212130931090b632969286219392639132603292319031932132b021409130213082b9609892b690b6b296b096b286928660329041923140318290329021304310609882b690b692864263406360324361923190314031829032909130213064b996b893b863986198609890b6)) = box11663_4_gram82_run64 := by decide +kernel

private def box11663_4_gram82_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram82_run64.bind (run row11663Orientation.signs 23 0x93212130931090b632969286219392639132603292319031932132b021409130213082b9609892b690b6b296b096))).map Grid.toRows)
private def box11663_4_gram82_run96 : Option (Grid 12) := box11663_4_gram82_run96Rows.map Grid.ofRows
private theorem box11663_4_gram82_run96_eq : (box11663_4_gram82_run64.bind (run row11663Orientation.signs 23 0x93212130931090b632969286219392639132603292319031932132b021409130213082b9609892b690b6b296b096)) = box11663_4_gram82_run96 := by decide +kernel

private theorem box11663_4_gram82_run : box11663_4_gram80_right.bind (run row11663Orientation.signs 119 0x93212130931090b632969286219392639132603292319031932132b021409130213082b9609892b690b6b296b096b286928660329041923140318290329021304310609882b690b692864263406360324361923190314031829032909130213064b996b893b863986198609890b6b8969286923190318290b480326091302130609882b690b68163603243919231903140318490326091306130213096b893b86398609890b6b8968493b263926360324391903140313260913096b893b890b863986098b8966032439190313260913096b893b890b860b8639892b6b896918396b893b893b6b89681b363b8b130) = box11663_4_gram82_run96 :=
  run_from_eq row11663Orientation.signs 32 87 0x93212130931090b632969286219392639132603292319031932132b021409130213082b9609892b690b6b296b096b286928660329041923140318290329021304310609882b690b692864263406360324361923190314031829032909130213064b996b893b863986198609890b6b8969286923190318290b480326091302130609882b690b68163603243919231903140318490326091306130213096b893b86398609890b6b8968493b263926360324391903140313260913096b893b890b863986098b8966032439190313260913096b893b890b860b8639892b6b896918396b893b893b6b89681b363b8b130 box11663_4_gram82_run0_eq (run_from_eq row11663Orientation.signs 32 55 0x93212130931090b632969286219392639132603292319031932132b021409130213082b9609892b690b6b296b096b286928660329041923140318290329021304310609882b690b692864263406360324361923190314031829032909130213064b996b893b863986198609890b6b8969286923190318290b480326091302130609882b690b68163603243919231903140318490326091306130213096b893b86398609890b6b8968493b2639263 box11663_4_gram82_run32_eq (run_from_eq row11663Orientation.signs 32 23 0x93212130931090b632969286219392639132603292319031932132b021409130213082b9609892b690b6b296b096b286928660329041923140318290329021304310609882b690b692864263406360324361923190314031829032909130213064b996b893b863986198609890b6 box11663_4_gram82_run64_eq (box11663_4_gram82_run96_eq)))

def box11663_4_gram82 : Tree 12 := .close 119 0x93212130931090b632969286219392639132603292319031932132b021409130213082b9609892b690b6b296b096b286928660329041923140318290329021304310609882b690b692864263406360324361923190314031829032909130213064b996b893b863986198609890b6b8969286923190318290b480326091302130609882b690b68163603243919231903140318490326091306130213096b893b86398609890b6b8968493b263926360324391903140313260913096b893b890b863986098b8966032439190313260913096b893b890b860b8639892b6b896918396b893b893b6b89681b363b8b130
private theorem box11663_4_gram82_checked : box11663_4_gram82.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram80_right = true :=
  Tree.checkToFrom_close_eq box11663_4_gram82_run (by decide +kernel)

def box11663_4_gram80 : Tree 12 := .split 11 0x96b893b8b89696b8b89696b8b89696b890b6b89696b8 3 11 (64837470614226) box11663_4_gram81 box11663_4_gram82
private theorem box11663_4_gram80_checked : box11663_4_gram80.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram54_right = true :=
  Tree.checkToFrom_split_eq box11663_4_gram80_run box11663_4_gram80_left_eq box11663_4_gram80_right_eq box11663_4_gram81_checked box11663_4_gram82_checked

def box11663_4_gram54 : Tree 12 := .split 0 0x0 8 11 (-64837470614227) box11663_4_gram55 box11663_4_gram80
theorem box11663_4_gram54_checked : box11663_4_gram54.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram53_left = true :=
  Tree.checkToFrom_split_eq box11663_4_gram54_run box11663_4_gram54_left_eq box11663_4_gram54_right_eq box11663_4_gram55_checked box11663_4_gram80_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
