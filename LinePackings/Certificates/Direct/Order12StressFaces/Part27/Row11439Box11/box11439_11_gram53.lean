module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box11.Bounds

/-! # Gram checks for row 11439 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11439_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram3_right.bind (run row11439Orientation.signs 1 0x4053))).map Grid.toRows)
private def box11439_11_gram53_run0 : Option (Grid 12) := box11439_11_gram53_run0Rows.map Grid.ofRows
private theorem box11439_11_gram53_run0_eq : (box11439_11_gram3_right.bind (run row11439Orientation.signs 1 0x4053)) = box11439_11_gram53_run0 := by decide +kernel

private theorem box11439_11_gram53_run : box11439_11_gram3_right.bind (run row11439Orientation.signs 1 0x4053) = box11439_11_gram53_run0 :=
  box11439_11_gram53_run0_eq

private def box11439_11_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram53_run0 0 0 3 10 (-162539828117555) false).map Grid.toRows)
private def box11439_11_gram53_left : Option (Grid 12) := box11439_11_gram53_leftRows.map Grid.ofRows
private theorem box11439_11_gram53_left_eq : splitChild? row11439Orientation.signs box11439_11_gram53_run0 0 0 3 10 (-162539828117555) false = box11439_11_gram53_left := by decide +kernel

private def box11439_11_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram53_run0 0 0 3 10 (-162539828117555) true).map Grid.toRows)
private def box11439_11_gram53_right : Option (Grid 12) := box11439_11_gram53_rightRows.map Grid.ofRows
private theorem box11439_11_gram53_right_eq : splitChild? row11439Orientation.signs box11439_11_gram53_run0 0 0 3 10 (-162539828117555) true = box11439_11_gram53_right := by decide +kernel

private def box11439_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram53_left.bind (run row11439Orientation.signs 3 0x708387a3a753))).map Grid.toRows)
private def box11439_11_gram54_run0 : Option (Grid 12) := box11439_11_gram54_run0Rows.map Grid.ofRows
private theorem box11439_11_gram54_run0_eq : (box11439_11_gram53_left.bind (run row11439Orientation.signs 3 0x708387a3a753)) = box11439_11_gram54_run0 := by decide +kernel

private theorem box11439_11_gram54_run : box11439_11_gram53_left.bind (run row11439Orientation.signs 3 0x708387a3a753) = box11439_11_gram54_run0 :=
  box11439_11_gram54_run0_eq

private def box11439_11_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram54_run0 0 0 3 5 (-70761308236843) false).map Grid.toRows)
private def box11439_11_gram54_left : Option (Grid 12) := box11439_11_gram54_leftRows.map Grid.ofRows
private theorem box11439_11_gram54_left_eq : splitChild? row11439Orientation.signs box11439_11_gram54_run0 0 0 3 5 (-70761308236843) false = box11439_11_gram54_left := by decide +kernel

private def box11439_11_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram54_run0 0 0 3 5 (-70761308236843) true).map Grid.toRows)
private def box11439_11_gram54_right : Option (Grid 12) := box11439_11_gram54_rightRows.map Grid.ofRows
private theorem box11439_11_gram54_right_eq : splitChild? row11439Orientation.signs box11439_11_gram54_run0 0 0 3 5 (-70761308236843) true = box11439_11_gram54_right := by decide +kernel

private def box11439_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram54_left.bind (run row11439Orientation.signs 2 0x53a88530))).map Grid.toRows)
private def box11439_11_gram55_run0 : Option (Grid 12) := box11439_11_gram55_run0Rows.map Grid.ofRows
private theorem box11439_11_gram55_run0_eq : (box11439_11_gram54_left.bind (run row11439Orientation.signs 2 0x53a88530)) = box11439_11_gram55_run0 := by decide +kernel

private theorem box11439_11_gram55_run : box11439_11_gram54_left.bind (run row11439Orientation.signs 2 0x53a88530) = box11439_11_gram55_run0 :=
  box11439_11_gram55_run0_eq

def box11439_11_gram55 : Tree 12 := .close 2 0x53a88530
private theorem box11439_11_gram55_checked : box11439_11_gram55.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram54_left = true :=
  Tree.checkToFrom_close_eq box11439_11_gram55_run (by decide +kernel)

private theorem box11439_11_gram56_run : box11439_11_gram54_right.bind (run row11439Orientation.signs 0 0x0) = box11439_11_gram54_right :=
  run_from_zero row11439Orientation.signs 0 box11439_11_gram54_right

private def box11439_11_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram54_right 0 0 0 5 (148124485764585) false).map Grid.toRows)
private def box11439_11_gram56_left : Option (Grid 12) := box11439_11_gram56_leftRows.map Grid.ofRows
private theorem box11439_11_gram56_left_eq : splitChild? row11439Orientation.signs box11439_11_gram54_right 0 0 0 5 (148124485764585) false = box11439_11_gram56_left := by decide +kernel

private def box11439_11_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram54_right 0 0 0 5 (148124485764585) true).map Grid.toRows)
private def box11439_11_gram56_right : Option (Grid 12) := box11439_11_gram56_rightRows.map Grid.ofRows
private theorem box11439_11_gram56_right_eq : splitChild? row11439Orientation.signs box11439_11_gram54_right 0 0 0 5 (148124485764585) true = box11439_11_gram56_right := by decide +kernel

private theorem box11439_11_gram57_run : box11439_11_gram56_left.bind (run row11439Orientation.signs 0 0x0) = box11439_11_gram56_left :=
  run_from_zero row11439Orientation.signs 0 box11439_11_gram56_left

private def box11439_11_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram56_left 0 0 3 10 (-185380471069631) false).map Grid.toRows)
private def box11439_11_gram57_left : Option (Grid 12) := box11439_11_gram57_leftRows.map Grid.ofRows
private theorem box11439_11_gram57_left_eq : splitChild? row11439Orientation.signs box11439_11_gram56_left 0 0 3 10 (-185380471069631) false = box11439_11_gram57_left := by decide +kernel

private def box11439_11_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram56_left 0 0 3 10 (-185380471069631) true).map Grid.toRows)
private def box11439_11_gram57_right : Option (Grid 12) := box11439_11_gram57_rightRows.map Grid.ofRows
private theorem box11439_11_gram57_right_eq : splitChild? row11439Orientation.signs box11439_11_gram56_left 0 0 3 10 (-185380471069631) true = box11439_11_gram57_right := by decide +kernel

private def box11439_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram57_left.bind (run row11439Orientation.signs 2 0xa076a753))).map Grid.toRows)
private def box11439_11_gram58_run0 : Option (Grid 12) := box11439_11_gram58_run0Rows.map Grid.ofRows
private theorem box11439_11_gram58_run0_eq : (box11439_11_gram57_left.bind (run row11439Orientation.signs 2 0xa076a753)) = box11439_11_gram58_run0 := by decide +kernel

private theorem box11439_11_gram58_run : box11439_11_gram57_left.bind (run row11439Orientation.signs 2 0xa076a753) = box11439_11_gram58_run0 :=
  box11439_11_gram58_run0_eq

def box11439_11_gram58 : Tree 12 := .close 2 0xa076a753
private theorem box11439_11_gram58_checked : box11439_11_gram58.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram57_left = true :=
  Tree.checkToFrom_close_eq box11439_11_gram58_run (by decide +kernel)

private theorem box11439_11_gram59_run : box11439_11_gram57_right.bind (run row11439Orientation.signs 0 0x0) = box11439_11_gram57_right :=
  run_from_zero row11439Orientation.signs 0 box11439_11_gram57_right

private def box11439_11_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram57_right 0 0 3 5 (-49386135925245) false).map Grid.toRows)
private def box11439_11_gram59_left : Option (Grid 12) := box11439_11_gram59_leftRows.map Grid.ofRows
private theorem box11439_11_gram59_left_eq : splitChild? row11439Orientation.signs box11439_11_gram57_right 0 0 3 5 (-49386135925245) false = box11439_11_gram59_left := by decide +kernel

private def box11439_11_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram57_right 0 0 3 5 (-49386135925245) true).map Grid.toRows)
private def box11439_11_gram59_right : Option (Grid 12) := box11439_11_gram59_rightRows.map Grid.ofRows
private theorem box11439_11_gram59_right_eq : splitChild? row11439Orientation.signs box11439_11_gram57_right 0 0 3 5 (-49386135925245) true = box11439_11_gram59_right := by decide +kernel

private def box11439_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram59_left.bind (run row11439Orientation.signs 2 0x53a88530))).map Grid.toRows)
private def box11439_11_gram60_run0 : Option (Grid 12) := box11439_11_gram60_run0Rows.map Grid.ofRows
private theorem box11439_11_gram60_run0_eq : (box11439_11_gram59_left.bind (run row11439Orientation.signs 2 0x53a88530)) = box11439_11_gram60_run0 := by decide +kernel

private theorem box11439_11_gram60_run : box11439_11_gram59_left.bind (run row11439Orientation.signs 2 0x53a88530) = box11439_11_gram60_run0 :=
  box11439_11_gram60_run0_eq

def box11439_11_gram60 : Tree 12 := .close 2 0x53a88530
private theorem box11439_11_gram60_checked : box11439_11_gram60.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram59_left = true :=
  Tree.checkToFrom_close_eq box11439_11_gram60_run (by decide +kernel)

private def box11439_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram59_right.bind (run row11439Orientation.signs 2 0xa076a753))).map Grid.toRows)
private def box11439_11_gram61_run0 : Option (Grid 12) := box11439_11_gram61_run0Rows.map Grid.ofRows
private theorem box11439_11_gram61_run0_eq : (box11439_11_gram59_right.bind (run row11439Orientation.signs 2 0xa076a753)) = box11439_11_gram61_run0 := by decide +kernel

private theorem box11439_11_gram61_run : box11439_11_gram59_right.bind (run row11439Orientation.signs 2 0xa076a753) = box11439_11_gram61_run0 :=
  box11439_11_gram61_run0_eq

def box11439_11_gram61 : Tree 12 := .close 2 0xa076a753
private theorem box11439_11_gram61_checked : box11439_11_gram61.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram59_right = true :=
  Tree.checkToFrom_close_eq box11439_11_gram61_run (by decide +kernel)

def box11439_11_gram59 : Tree 12 := .split 0 0x0 3 5 (-49386135925245) box11439_11_gram60 box11439_11_gram61
private theorem box11439_11_gram59_checked : box11439_11_gram59.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram57_right = true :=
  Tree.checkToFrom_split_eq box11439_11_gram59_run box11439_11_gram59_left_eq box11439_11_gram59_right_eq box11439_11_gram60_checked box11439_11_gram61_checked

def box11439_11_gram57 : Tree 12 := .split 0 0x0 3 10 (-185380471069631) box11439_11_gram58 box11439_11_gram59
private theorem box11439_11_gram57_checked : box11439_11_gram57.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram56_left = true :=
  Tree.checkToFrom_split_eq box11439_11_gram57_run box11439_11_gram57_left_eq box11439_11_gram57_right_eq box11439_11_gram58_checked box11439_11_gram59_checked

private def box11439_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram56_right.bind (run row11439Orientation.signs 1 0x7150))).map Grid.toRows)
private def box11439_11_gram62_run0 : Option (Grid 12) := box11439_11_gram62_run0Rows.map Grid.ofRows
private theorem box11439_11_gram62_run0_eq : (box11439_11_gram56_right.bind (run row11439Orientation.signs 1 0x7150)) = box11439_11_gram62_run0 := by decide +kernel

private theorem box11439_11_gram62_run : box11439_11_gram56_right.bind (run row11439Orientation.signs 1 0x7150) = box11439_11_gram62_run0 :=
  box11439_11_gram62_run0_eq

def box11439_11_gram62 : Tree 12 := .close 1 0x7150
private theorem box11439_11_gram62_checked : box11439_11_gram62.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram56_right = true :=
  Tree.checkToFrom_close_eq box11439_11_gram62_run (by decide +kernel)

def box11439_11_gram56 : Tree 12 := .split 0 0x0 0 5 (148124485764585) box11439_11_gram57 box11439_11_gram62
private theorem box11439_11_gram56_checked : box11439_11_gram56.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram54_right = true :=
  Tree.checkToFrom_split_eq box11439_11_gram56_run box11439_11_gram56_left_eq box11439_11_gram56_right_eq box11439_11_gram57_checked box11439_11_gram62_checked

def box11439_11_gram54 : Tree 12 := .split 3 0x708387a3a753 3 5 (-70761308236843) box11439_11_gram55 box11439_11_gram56
private theorem box11439_11_gram54_checked : box11439_11_gram54.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram53_left = true :=
  Tree.checkToFrom_split_eq box11439_11_gram54_run box11439_11_gram54_left_eq box11439_11_gram54_right_eq box11439_11_gram55_checked box11439_11_gram56_checked

private def box11439_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram53_right.bind (run row11439Orientation.signs 4 0x4031431040314310))).map Grid.toRows)
private def box11439_11_gram63_run0 : Option (Grid 12) := box11439_11_gram63_run0Rows.map Grid.ofRows
private theorem box11439_11_gram63_run0_eq : (box11439_11_gram53_right.bind (run row11439Orientation.signs 4 0x4031431040314310)) = box11439_11_gram63_run0 := by decide +kernel

private theorem box11439_11_gram63_run : box11439_11_gram53_right.bind (run row11439Orientation.signs 4 0x4031431040314310) = box11439_11_gram63_run0 :=
  box11439_11_gram63_run0_eq

private def box11439_11_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram63_run0 0 0 3 5 (-70761308236843) false).map Grid.toRows)
private def box11439_11_gram63_left : Option (Grid 12) := box11439_11_gram63_leftRows.map Grid.ofRows
private theorem box11439_11_gram63_left_eq : splitChild? row11439Orientation.signs box11439_11_gram63_run0 0 0 3 5 (-70761308236843) false = box11439_11_gram63_left := by decide +kernel

private def box11439_11_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram63_run0 0 0 3 5 (-70761308236843) true).map Grid.toRows)
private def box11439_11_gram63_right : Option (Grid 12) := box11439_11_gram63_rightRows.map Grid.ofRows
private theorem box11439_11_gram63_right_eq : splitChild? row11439Orientation.signs box11439_11_gram63_run0 0 0 3 5 (-70761308236843) true = box11439_11_gram63_right := by decide +kernel

private def box11439_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram63_left.bind (run row11439Orientation.signs 3 0x513053a88530))).map Grid.toRows)
private def box11439_11_gram64_run0 : Option (Grid 12) := box11439_11_gram64_run0Rows.map Grid.ofRows
private theorem box11439_11_gram64_run0_eq : (box11439_11_gram63_left.bind (run row11439Orientation.signs 3 0x513053a88530)) = box11439_11_gram64_run0 := by decide +kernel

private theorem box11439_11_gram64_run : box11439_11_gram63_left.bind (run row11439Orientation.signs 3 0x513053a88530) = box11439_11_gram64_run0 :=
  box11439_11_gram64_run0_eq

def box11439_11_gram64 : Tree 12 := .close 3 0x513053a88530
private theorem box11439_11_gram64_checked : box11439_11_gram64.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram63_left = true :=
  Tree.checkToFrom_close_eq box11439_11_gram64_run (by decide +kernel)

private def box11439_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram63_right.bind (run row11439Orientation.signs 1 0x7053))).map Grid.toRows)
private def box11439_11_gram65_run0 : Option (Grid 12) := box11439_11_gram65_run0Rows.map Grid.ofRows
private theorem box11439_11_gram65_run0_eq : (box11439_11_gram63_right.bind (run row11439Orientation.signs 1 0x7053)) = box11439_11_gram65_run0 := by decide +kernel

private theorem box11439_11_gram65_run : box11439_11_gram63_right.bind (run row11439Orientation.signs 1 0x7053) = box11439_11_gram65_run0 :=
  box11439_11_gram65_run0_eq

private def box11439_11_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram65_run0 0 0 0 5 (157688169436294) false).map Grid.toRows)
private def box11439_11_gram65_left : Option (Grid 12) := box11439_11_gram65_leftRows.map Grid.ofRows
private theorem box11439_11_gram65_left_eq : splitChild? row11439Orientation.signs box11439_11_gram65_run0 0 0 0 5 (157688169436294) false = box11439_11_gram65_left := by decide +kernel

private def box11439_11_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram65_run0 0 0 0 5 (157688169436294) true).map Grid.toRows)
private def box11439_11_gram65_right : Option (Grid 12) := box11439_11_gram65_rightRows.map Grid.ofRows
private theorem box11439_11_gram65_right_eq : splitChild? row11439Orientation.signs box11439_11_gram65_run0 0 0 0 5 (157688169436294) true = box11439_11_gram65_right := by decide +kernel

private theorem box11439_11_gram66_run : box11439_11_gram65_left.bind (run row11439Orientation.signs 0 0x0) = box11439_11_gram65_left :=
  run_from_zero row11439Orientation.signs 0 box11439_11_gram65_left

private def box11439_11_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram65_left 0 0 3 10 (-139699185165479) false).map Grid.toRows)
private def box11439_11_gram66_left : Option (Grid 12) := box11439_11_gram66_leftRows.map Grid.ofRows
private theorem box11439_11_gram66_left_eq : splitChild? row11439Orientation.signs box11439_11_gram65_left 0 0 3 10 (-139699185165479) false = box11439_11_gram66_left := by decide +kernel

private def box11439_11_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram65_left 0 0 3 10 (-139699185165479) true).map Grid.toRows)
private def box11439_11_gram66_right : Option (Grid 12) := box11439_11_gram66_rightRows.map Grid.ofRows
private theorem box11439_11_gram66_right_eq : splitChild? row11439Orientation.signs box11439_11_gram65_left 0 0 3 10 (-139699185165479) true = box11439_11_gram66_right := by decide +kernel

private def box11439_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram66_left.bind (run row11439Orientation.signs 11 0x425040a1a183a0737083a0528170a27676a587a3a753))).map Grid.toRows)
private def box11439_11_gram67_run0 : Option (Grid 12) := box11439_11_gram67_run0Rows.map Grid.ofRows
private theorem box11439_11_gram67_run0_eq : (box11439_11_gram66_left.bind (run row11439Orientation.signs 11 0x425040a1a183a0737083a0528170a27676a587a3a753)) = box11439_11_gram67_run0 := by decide +kernel

private theorem box11439_11_gram67_run : box11439_11_gram66_left.bind (run row11439Orientation.signs 11 0x425040a1a183a0737083a0528170a27676a587a3a753) = box11439_11_gram67_run0 :=
  box11439_11_gram67_run0_eq

private def box11439_11_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram67_run0 0 0 3 5 (-48128639320971) false).map Grid.toRows)
private def box11439_11_gram67_left : Option (Grid 12) := box11439_11_gram67_leftRows.map Grid.ofRows
private theorem box11439_11_gram67_left_eq : splitChild? row11439Orientation.signs box11439_11_gram67_run0 0 0 3 5 (-48128639320971) false = box11439_11_gram67_left := by decide +kernel

private def box11439_11_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram67_run0 0 0 3 5 (-48128639320971) true).map Grid.toRows)
private def box11439_11_gram67_right : Option (Grid 12) := box11439_11_gram67_rightRows.map Grid.ofRows
private theorem box11439_11_gram67_right_eq : splitChild? row11439Orientation.signs box11439_11_gram67_run0 0 0 3 5 (-48128639320971) true = box11439_11_gram67_right := by decide +kernel

private def box11439_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram67_left.bind (run row11439Orientation.signs 17 0x80a5a0835082a052805282508530823082a550838053a2433240431085a340538530))).map Grid.toRows)
private def box11439_11_gram68_run0 : Option (Grid 12) := box11439_11_gram68_run0Rows.map Grid.ofRows
private theorem box11439_11_gram68_run0_eq : (box11439_11_gram67_left.bind (run row11439Orientation.signs 17 0x80a5a0835082a052805282508530823082a550838053a2433240431085a340538530)) = box11439_11_gram68_run0 := by decide +kernel

private theorem box11439_11_gram68_run : box11439_11_gram67_left.bind (run row11439Orientation.signs 17 0x80a5a0835082a052805282508530823082a550838053a2433240431085a340538530) = box11439_11_gram68_run0 :=
  box11439_11_gram68_run0_eq

def box11439_11_gram68 : Tree 12 := .close 17 0x80a5a0835082a052805282508530823082a550838053a2433240431085a340538530
private theorem box11439_11_gram68_checked : box11439_11_gram68.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram67_left = true :=
  Tree.checkToFrom_close_eq box11439_11_gram68_run (by decide +kernel)

private def box11439_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram67_right.bind (run row11439Orientation.signs 2 0xa076a753))).map Grid.toRows)
private def box11439_11_gram69_run0 : Option (Grid 12) := box11439_11_gram69_run0Rows.map Grid.ofRows
private theorem box11439_11_gram69_run0_eq : (box11439_11_gram67_right.bind (run row11439Orientation.signs 2 0xa076a753)) = box11439_11_gram69_run0 := by decide +kernel

private theorem box11439_11_gram69_run : box11439_11_gram67_right.bind (run row11439Orientation.signs 2 0xa076a753) = box11439_11_gram69_run0 :=
  box11439_11_gram69_run0_eq

def box11439_11_gram69 : Tree 12 := .close 2 0xa076a753
private theorem box11439_11_gram69_checked : box11439_11_gram69.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram67_right = true :=
  Tree.checkToFrom_close_eq box11439_11_gram69_run (by decide +kernel)

def box11439_11_gram67 : Tree 12 := .split 11 0x425040a1a183a0737083a0528170a27676a587a3a753 3 5 (-48128639320971) box11439_11_gram68 box11439_11_gram69
private theorem box11439_11_gram67_checked : box11439_11_gram67.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram66_left = true :=
  Tree.checkToFrom_split_eq box11439_11_gram67_run box11439_11_gram67_left_eq box11439_11_gram67_right_eq box11439_11_gram68_checked box11439_11_gram69_checked

private def box11439_11_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram66_right.bind (run row11439Orientation.signs 3 0x708387a385a3))).map Grid.toRows)
private def box11439_11_gram70_run0 : Option (Grid 12) := box11439_11_gram70_run0Rows.map Grid.ofRows
private theorem box11439_11_gram70_run0_eq : (box11439_11_gram66_right.bind (run row11439Orientation.signs 3 0x708387a385a3)) = box11439_11_gram70_run0 := by decide +kernel

private theorem box11439_11_gram70_run : box11439_11_gram66_right.bind (run row11439Orientation.signs 3 0x708387a385a3) = box11439_11_gram70_run0 :=
  box11439_11_gram70_run0_eq

private def box11439_11_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram70_run0 0 0 3 5 (-48128639320971) false).map Grid.toRows)
private def box11439_11_gram70_left : Option (Grid 12) := box11439_11_gram70_leftRows.map Grid.ofRows
private theorem box11439_11_gram70_left_eq : splitChild? row11439Orientation.signs box11439_11_gram70_run0 0 0 3 5 (-48128639320971) false = box11439_11_gram70_left := by decide +kernel

private def box11439_11_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram70_run0 0 0 3 5 (-48128639320971) true).map Grid.toRows)
private def box11439_11_gram70_right : Option (Grid 12) := box11439_11_gram70_rightRows.map Grid.ofRows
private theorem box11439_11_gram70_right_eq : splitChild? row11439Orientation.signs box11439_11_gram70_run0 0 0 3 5 (-48128639320971) true = box11439_11_gram70_right := by decide +kernel

private def box11439_11_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram70_left.bind (run row11439Orientation.signs 32 0x852082a580a3a083a05280528271a241823132408530823081302130431082a532a5a18350838053a2434031327081704250431085a37083a073a7538753425370534053403143508530))).map Grid.toRows)
private def box11439_11_gram71_run0 : Option (Grid 12) := box11439_11_gram71_run0Rows.map Grid.ofRows
private theorem box11439_11_gram71_run0_eq : (box11439_11_gram70_left.bind (run row11439Orientation.signs 32 0x852082a580a3a083a05280528271a241823132408530823081302130431082a532a5a18350838053a2434031327081704250431085a37083a073a7538753425370534053403143508530)) = box11439_11_gram71_run0 := by decide +kernel

private def box11439_11_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram71_run0.bind (run row11439Orientation.signs 5 0x852082a580a3a083a052))).map Grid.toRows)
private def box11439_11_gram71_run32 : Option (Grid 12) := box11439_11_gram71_run32Rows.map Grid.ofRows
private theorem box11439_11_gram71_run32_eq : (box11439_11_gram71_run0.bind (run row11439Orientation.signs 5 0x852082a580a3a083a052)) = box11439_11_gram71_run32 := by decide +kernel

private theorem box11439_11_gram71_run : box11439_11_gram70_left.bind (run row11439Orientation.signs 37 0x852082a580a3a083a05280528271a241823132408530823081302130431082a532a5a18350838053a2434031327081704250431085a37083a073a7538753425370534053403143508530) = box11439_11_gram71_run32 :=
  run_from_eq row11439Orientation.signs 32 5 0x852082a580a3a083a05280528271a241823132408530823081302130431082a532a5a18350838053a2434031327081704250431085a37083a073a7538753425370534053403143508530 box11439_11_gram71_run0_eq (box11439_11_gram71_run32_eq)

def box11439_11_gram71 : Tree 12 := .close 37 0x852082a580a3a083a05280528271a241823132408530823081302130431082a532a5a18350838053a2434031327081704250431085a37083a073a7538753425370534053403143508530
private theorem box11439_11_gram71_checked : box11439_11_gram71.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram70_left = true :=
  Tree.checkToFrom_close_eq box11439_11_gram71_run (by decide +kernel)

private def box11439_11_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram70_right.bind (run row11439Orientation.signs 22 0x423043204210425340a132414021a130213032a52175a1835183a05232708170a27676a585a3a073a7537053))).map Grid.toRows)
private def box11439_11_gram72_run0 : Option (Grid 12) := box11439_11_gram72_run0Rows.map Grid.ofRows
private theorem box11439_11_gram72_run0_eq : (box11439_11_gram70_right.bind (run row11439Orientation.signs 22 0x423043204210425340a132414021a130213032a52175a1835183a05232708170a27676a585a3a073a7537053)) = box11439_11_gram72_run0 := by decide +kernel

private theorem box11439_11_gram72_run : box11439_11_gram70_right.bind (run row11439Orientation.signs 22 0x423043204210425340a132414021a130213032a52175a1835183a05232708170a27676a585a3a073a7537053) = box11439_11_gram72_run0 :=
  box11439_11_gram72_run0_eq

def box11439_11_gram72 : Tree 12 := .close 22 0x423043204210425340a132414021a130213032a52175a1835183a05232708170a27676a585a3a073a7537053
private theorem box11439_11_gram72_checked : box11439_11_gram72.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram70_right = true :=
  Tree.checkToFrom_close_eq box11439_11_gram72_run (by decide +kernel)

def box11439_11_gram70 : Tree 12 := .split 3 0x708387a385a3 3 5 (-48128639320971) box11439_11_gram71 box11439_11_gram72
private theorem box11439_11_gram70_checked : box11439_11_gram70.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram66_right = true :=
  Tree.checkToFrom_split_eq box11439_11_gram70_run box11439_11_gram70_left_eq box11439_11_gram70_right_eq box11439_11_gram71_checked box11439_11_gram72_checked

def box11439_11_gram66 : Tree 12 := .split 0 0x0 3 10 (-139699185165479) box11439_11_gram67 box11439_11_gram70
private theorem box11439_11_gram66_checked : box11439_11_gram66.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram65_left = true :=
  Tree.checkToFrom_split_eq box11439_11_gram66_run box11439_11_gram66_left_eq box11439_11_gram66_right_eq box11439_11_gram67_checked box11439_11_gram70_checked

private def box11439_11_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram65_right.bind (run row11439Orientation.signs 2 0x53a88530))).map Grid.toRows)
private def box11439_11_gram73_run0 : Option (Grid 12) := box11439_11_gram73_run0Rows.map Grid.ofRows
private theorem box11439_11_gram73_run0_eq : (box11439_11_gram65_right.bind (run row11439Orientation.signs 2 0x53a88530)) = box11439_11_gram73_run0 := by decide +kernel

private theorem box11439_11_gram73_run : box11439_11_gram65_right.bind (run row11439Orientation.signs 2 0x53a88530) = box11439_11_gram73_run0 :=
  box11439_11_gram73_run0_eq

def box11439_11_gram73 : Tree 12 := .close 2 0x53a88530
private theorem box11439_11_gram73_checked : box11439_11_gram73.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram65_right = true :=
  Tree.checkToFrom_close_eq box11439_11_gram73_run (by decide +kernel)

def box11439_11_gram65 : Tree 12 := .split 1 0x7053 0 5 (157688169436294) box11439_11_gram66 box11439_11_gram73
private theorem box11439_11_gram65_checked : box11439_11_gram65.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram63_right = true :=
  Tree.checkToFrom_split_eq box11439_11_gram65_run box11439_11_gram65_left_eq box11439_11_gram65_right_eq box11439_11_gram66_checked box11439_11_gram73_checked

def box11439_11_gram63 : Tree 12 := .split 4 0x4031431040314310 3 5 (-70761308236843) box11439_11_gram64 box11439_11_gram65
private theorem box11439_11_gram63_checked : box11439_11_gram63.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram53_right = true :=
  Tree.checkToFrom_split_eq box11439_11_gram63_run box11439_11_gram63_left_eq box11439_11_gram63_right_eq box11439_11_gram64_checked box11439_11_gram65_checked

def box11439_11_gram53 : Tree 12 := .split 1 0x4053 3 10 (-162539828117555) box11439_11_gram54 box11439_11_gram63
theorem box11439_11_gram53_checked : box11439_11_gram53.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box11439_11_gram53_run box11439_11_gram53_left_eq box11439_11_gram53_right_eq box11439_11_gram54_checked box11439_11_gram63_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
