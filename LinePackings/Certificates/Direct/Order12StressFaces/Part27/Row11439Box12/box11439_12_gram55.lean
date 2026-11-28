module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box12.Bounds

/-! # Gram checks for row 11439 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11439_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram3_right.bind (run row11439Orientation.signs 1 0x4053))).map Grid.toRows)
private def box11439_12_gram55_run0 : Option (Grid 12) := box11439_12_gram55_run0Rows.map Grid.ofRows
private theorem box11439_12_gram55_run0_eq : (box11439_12_gram3_right.bind (run row11439Orientation.signs 1 0x4053)) = box11439_12_gram55_run0 := by decide +kernel

private theorem box11439_12_gram55_run : box11439_12_gram3_right.bind (run row11439Orientation.signs 1 0x4053) = box11439_12_gram55_run0 :=
  box11439_12_gram55_run0_eq

private def box11439_12_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram55_run0 0 0 3 10 (-163089952817595) false).map Grid.toRows)
private def box11439_12_gram55_left : Option (Grid 12) := box11439_12_gram55_leftRows.map Grid.ofRows
private theorem box11439_12_gram55_left_eq : splitChild? row11439Orientation.signs box11439_12_gram55_run0 0 0 3 10 (-163089952817595) false = box11439_12_gram55_left := by decide +kernel

private def box11439_12_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram55_run0 0 0 3 10 (-163089952817595) true).map Grid.toRows)
private def box11439_12_gram55_right : Option (Grid 12) := box11439_12_gram55_rightRows.map Grid.ofRows
private theorem box11439_12_gram55_right_eq : splitChild? row11439Orientation.signs box11439_12_gram55_run0 0 0 3 10 (-163089952817595) true = box11439_12_gram55_right := by decide +kernel

private def box11439_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram55_left.bind (run row11439Orientation.signs 4 0x5072708387a3a753))).map Grid.toRows)
private def box11439_12_gram56_run0 : Option (Grid 12) := box11439_12_gram56_run0Rows.map Grid.ofRows
private theorem box11439_12_gram56_run0_eq : (box11439_12_gram55_left.bind (run row11439Orientation.signs 4 0x5072708387a3a753)) = box11439_12_gram56_run0 := by decide +kernel

private theorem box11439_12_gram56_run : box11439_12_gram55_left.bind (run row11439Orientation.signs 4 0x5072708387a3a753) = box11439_12_gram56_run0 :=
  box11439_12_gram56_run0_eq

private def box11439_12_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram56_run0 0 0 3 5 (-71108139688007) false).map Grid.toRows)
private def box11439_12_gram56_left : Option (Grid 12) := box11439_12_gram56_leftRows.map Grid.ofRows
private theorem box11439_12_gram56_left_eq : splitChild? row11439Orientation.signs box11439_12_gram56_run0 0 0 3 5 (-71108139688007) false = box11439_12_gram56_left := by decide +kernel

private def box11439_12_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram56_run0 0 0 3 5 (-71108139688007) true).map Grid.toRows)
private def box11439_12_gram56_right : Option (Grid 12) := box11439_12_gram56_rightRows.map Grid.ofRows
private theorem box11439_12_gram56_right_eq : splitChild? row11439Orientation.signs box11439_12_gram56_run0 0 0 3 5 (-71108139688007) true = box11439_12_gram56_right := by decide +kernel

private def box11439_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram56_left.bind (run row11439Orientation.signs 3 0xa38585a38530))).map Grid.toRows)
private def box11439_12_gram57_run0 : Option (Grid 12) := box11439_12_gram57_run0Rows.map Grid.ofRows
private theorem box11439_12_gram57_run0_eq : (box11439_12_gram56_left.bind (run row11439Orientation.signs 3 0xa38585a38530)) = box11439_12_gram57_run0 := by decide +kernel

private theorem box11439_12_gram57_run : box11439_12_gram56_left.bind (run row11439Orientation.signs 3 0xa38585a38530) = box11439_12_gram57_run0 :=
  box11439_12_gram57_run0_eq

def box11439_12_gram57 : Tree 12 := .close 3 0xa38585a38530
private theorem box11439_12_gram57_checked : box11439_12_gram57.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram56_left = true :=
  Tree.checkToFrom_close_eq box11439_12_gram57_run (by decide +kernel)

private theorem box11439_12_gram58_run : box11439_12_gram56_right.bind (run row11439Orientation.signs 0 0x0) = box11439_12_gram56_right :=
  run_from_zero row11439Orientation.signs 0 box11439_12_gram56_right

private def box11439_12_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram56_right 0 0 0 5 (147778044198634) false).map Grid.toRows)
private def box11439_12_gram58_left : Option (Grid 12) := box11439_12_gram58_leftRows.map Grid.ofRows
private theorem box11439_12_gram58_left_eq : splitChild? row11439Orientation.signs box11439_12_gram56_right 0 0 0 5 (147778044198634) false = box11439_12_gram58_left := by decide +kernel

private def box11439_12_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram56_right 0 0 0 5 (147778044198634) true).map Grid.toRows)
private def box11439_12_gram58_right : Option (Grid 12) := box11439_12_gram58_rightRows.map Grid.ofRows
private theorem box11439_12_gram58_right_eq : splitChild? row11439Orientation.signs box11439_12_gram56_right 0 0 0 5 (147778044198634) true = box11439_12_gram58_right := by decide +kernel

private theorem box11439_12_gram59_run : box11439_12_gram58_left.bind (run row11439Orientation.signs 0 0x0) = box11439_12_gram58_left :=
  run_from_zero row11439Orientation.signs 0 box11439_12_gram58_left

private def box11439_12_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram58_left 0 0 3 10 (-185840251373118) false).map Grid.toRows)
private def box11439_12_gram59_left : Option (Grid 12) := box11439_12_gram59_leftRows.map Grid.ofRows
private theorem box11439_12_gram59_left_eq : splitChild? row11439Orientation.signs box11439_12_gram58_left 0 0 3 10 (-185840251373118) false = box11439_12_gram59_left := by decide +kernel

private def box11439_12_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram58_left 0 0 3 10 (-185840251373118) true).map Grid.toRows)
private def box11439_12_gram59_right : Option (Grid 12) := box11439_12_gram59_rightRows.map Grid.ofRows
private theorem box11439_12_gram59_right_eq : splitChild? row11439Orientation.signs box11439_12_gram58_left 0 0 3 10 (-185840251373118) true = box11439_12_gram59_right := by decide +kernel

private def box11439_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram59_left.bind (run row11439Orientation.signs 2 0xa076a753))).map Grid.toRows)
private def box11439_12_gram60_run0 : Option (Grid 12) := box11439_12_gram60_run0Rows.map Grid.ofRows
private theorem box11439_12_gram60_run0_eq : (box11439_12_gram59_left.bind (run row11439Orientation.signs 2 0xa076a753)) = box11439_12_gram60_run0 := by decide +kernel

private theorem box11439_12_gram60_run : box11439_12_gram59_left.bind (run row11439Orientation.signs 2 0xa076a753) = box11439_12_gram60_run0 :=
  box11439_12_gram60_run0_eq

def box11439_12_gram60 : Tree 12 := .close 2 0xa076a753
private theorem box11439_12_gram60_checked : box11439_12_gram60.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram59_left = true :=
  Tree.checkToFrom_close_eq box11439_12_gram60_run (by decide +kernel)

private theorem box11439_12_gram61_run : box11439_12_gram59_right.bind (run row11439Orientation.signs 0 0x0) = box11439_12_gram59_right :=
  run_from_zero row11439Orientation.signs 0 box11439_12_gram59_right

private def box11439_12_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram59_right 0 0 3 5 (-49989662030614) false).map Grid.toRows)
private def box11439_12_gram61_left : Option (Grid 12) := box11439_12_gram61_leftRows.map Grid.ofRows
private theorem box11439_12_gram61_left_eq : splitChild? row11439Orientation.signs box11439_12_gram59_right 0 0 3 5 (-49989662030614) false = box11439_12_gram61_left := by decide +kernel

private def box11439_12_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram59_right 0 0 3 5 (-49989662030614) true).map Grid.toRows)
private def box11439_12_gram61_right : Option (Grid 12) := box11439_12_gram61_rightRows.map Grid.ofRows
private theorem box11439_12_gram61_right_eq : splitChild? row11439Orientation.signs box11439_12_gram59_right 0 0 3 5 (-49989662030614) true = box11439_12_gram61_right := by decide +kernel

private def box11439_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram61_left.bind (run row11439Orientation.signs 2 0x53a88530))).map Grid.toRows)
private def box11439_12_gram62_run0 : Option (Grid 12) := box11439_12_gram62_run0Rows.map Grid.ofRows
private theorem box11439_12_gram62_run0_eq : (box11439_12_gram61_left.bind (run row11439Orientation.signs 2 0x53a88530)) = box11439_12_gram62_run0 := by decide +kernel

private theorem box11439_12_gram62_run : box11439_12_gram61_left.bind (run row11439Orientation.signs 2 0x53a88530) = box11439_12_gram62_run0 :=
  box11439_12_gram62_run0_eq

def box11439_12_gram62 : Tree 12 := .close 2 0x53a88530
private theorem box11439_12_gram62_checked : box11439_12_gram62.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram61_left = true :=
  Tree.checkToFrom_close_eq box11439_12_gram62_run (by decide +kernel)

private def box11439_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram61_right.bind (run row11439Orientation.signs 2 0xa076a753))).map Grid.toRows)
private def box11439_12_gram63_run0 : Option (Grid 12) := box11439_12_gram63_run0Rows.map Grid.ofRows
private theorem box11439_12_gram63_run0_eq : (box11439_12_gram61_right.bind (run row11439Orientation.signs 2 0xa076a753)) = box11439_12_gram63_run0 := by decide +kernel

private theorem box11439_12_gram63_run : box11439_12_gram61_right.bind (run row11439Orientation.signs 2 0xa076a753) = box11439_12_gram63_run0 :=
  box11439_12_gram63_run0_eq

def box11439_12_gram63 : Tree 12 := .close 2 0xa076a753
private theorem box11439_12_gram63_checked : box11439_12_gram63.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram61_right = true :=
  Tree.checkToFrom_close_eq box11439_12_gram63_run (by decide +kernel)

def box11439_12_gram61 : Tree 12 := .split 0 0x0 3 5 (-49989662030614) box11439_12_gram62 box11439_12_gram63
private theorem box11439_12_gram61_checked : box11439_12_gram61.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram59_right = true :=
  Tree.checkToFrom_split_eq box11439_12_gram61_run box11439_12_gram61_left_eq box11439_12_gram61_right_eq box11439_12_gram62_checked box11439_12_gram63_checked

def box11439_12_gram59 : Tree 12 := .split 0 0x0 3 10 (-185840251373118) box11439_12_gram60 box11439_12_gram61
private theorem box11439_12_gram59_checked : box11439_12_gram59.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram58_left = true :=
  Tree.checkToFrom_split_eq box11439_12_gram59_run box11439_12_gram59_left_eq box11439_12_gram59_right_eq box11439_12_gram60_checked box11439_12_gram61_checked

private def box11439_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram58_right.bind (run row11439Orientation.signs 1 0x7150))).map Grid.toRows)
private def box11439_12_gram64_run0 : Option (Grid 12) := box11439_12_gram64_run0Rows.map Grid.ofRows
private theorem box11439_12_gram64_run0_eq : (box11439_12_gram58_right.bind (run row11439Orientation.signs 1 0x7150)) = box11439_12_gram64_run0 := by decide +kernel

private theorem box11439_12_gram64_run : box11439_12_gram58_right.bind (run row11439Orientation.signs 1 0x7150) = box11439_12_gram64_run0 :=
  box11439_12_gram64_run0_eq

def box11439_12_gram64 : Tree 12 := .close 1 0x7150
private theorem box11439_12_gram64_checked : box11439_12_gram64.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram58_right = true :=
  Tree.checkToFrom_close_eq box11439_12_gram64_run (by decide +kernel)

def box11439_12_gram58 : Tree 12 := .split 0 0x0 0 5 (147778044198634) box11439_12_gram59 box11439_12_gram64
private theorem box11439_12_gram58_checked : box11439_12_gram58.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram56_right = true :=
  Tree.checkToFrom_split_eq box11439_12_gram58_run box11439_12_gram58_left_eq box11439_12_gram58_right_eq box11439_12_gram59_checked box11439_12_gram64_checked

def box11439_12_gram56 : Tree 12 := .split 4 0x5072708387a3a753 3 5 (-71108139688007) box11439_12_gram57 box11439_12_gram58
private theorem box11439_12_gram56_checked : box11439_12_gram56.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram55_left = true :=
  Tree.checkToFrom_split_eq box11439_12_gram56_run box11439_12_gram56_left_eq box11439_12_gram56_right_eq box11439_12_gram57_checked box11439_12_gram58_checked

private def box11439_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram55_right.bind (run row11439Orientation.signs 4 0x4031431040314310))).map Grid.toRows)
private def box11439_12_gram65_run0 : Option (Grid 12) := box11439_12_gram65_run0Rows.map Grid.ofRows
private theorem box11439_12_gram65_run0_eq : (box11439_12_gram55_right.bind (run row11439Orientation.signs 4 0x4031431040314310)) = box11439_12_gram65_run0 := by decide +kernel

private theorem box11439_12_gram65_run : box11439_12_gram55_right.bind (run row11439Orientation.signs 4 0x4031431040314310) = box11439_12_gram65_run0 :=
  box11439_12_gram65_run0_eq

private def box11439_12_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram65_run0 0 0 3 5 (-71108139688007) false).map Grid.toRows)
private def box11439_12_gram65_left : Option (Grid 12) := box11439_12_gram65_leftRows.map Grid.ofRows
private theorem box11439_12_gram65_left_eq : splitChild? row11439Orientation.signs box11439_12_gram65_run0 0 0 3 5 (-71108139688007) false = box11439_12_gram65_left := by decide +kernel

private def box11439_12_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram65_run0 0 0 3 5 (-71108139688007) true).map Grid.toRows)
private def box11439_12_gram65_right : Option (Grid 12) := box11439_12_gram65_rightRows.map Grid.ofRows
private theorem box11439_12_gram65_right_eq : splitChild? row11439Orientation.signs box11439_12_gram65_run0 0 0 3 5 (-71108139688007) true = box11439_12_gram65_right := by decide +kernel

private def box11439_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram65_left.bind (run row11439Orientation.signs 3 0x513053a88530))).map Grid.toRows)
private def box11439_12_gram66_run0 : Option (Grid 12) := box11439_12_gram66_run0Rows.map Grid.ofRows
private theorem box11439_12_gram66_run0_eq : (box11439_12_gram65_left.bind (run row11439Orientation.signs 3 0x513053a88530)) = box11439_12_gram66_run0 := by decide +kernel

private theorem box11439_12_gram66_run : box11439_12_gram65_left.bind (run row11439Orientation.signs 3 0x513053a88530) = box11439_12_gram66_run0 :=
  box11439_12_gram66_run0_eq

def box11439_12_gram66 : Tree 12 := .close 3 0x513053a88530
private theorem box11439_12_gram66_checked : box11439_12_gram66.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram65_left = true :=
  Tree.checkToFrom_close_eq box11439_12_gram66_run (by decide +kernel)

private def box11439_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram65_right.bind (run row11439Orientation.signs 1 0x7053))).map Grid.toRows)
private def box11439_12_gram67_run0 : Option (Grid 12) := box11439_12_gram67_run0Rows.map Grid.ofRows
private theorem box11439_12_gram67_run0_eq : (box11439_12_gram65_right.bind (run row11439Orientation.signs 1 0x7053)) = box11439_12_gram67_run0 := by decide +kernel

private theorem box11439_12_gram67_run : box11439_12_gram65_right.bind (run row11439Orientation.signs 1 0x7053) = box11439_12_gram67_run0 :=
  box11439_12_gram67_run0_eq

private def box11439_12_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram67_run0 0 0 0 5 (157284396116449) false).map Grid.toRows)
private def box11439_12_gram67_left : Option (Grid 12) := box11439_12_gram67_leftRows.map Grid.ofRows
private theorem box11439_12_gram67_left_eq : splitChild? row11439Orientation.signs box11439_12_gram67_run0 0 0 0 5 (157284396116449) false = box11439_12_gram67_left := by decide +kernel

private def box11439_12_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram67_run0 0 0 0 5 (157284396116449) true).map Grid.toRows)
private def box11439_12_gram67_right : Option (Grid 12) := box11439_12_gram67_rightRows.map Grid.ofRows
private theorem box11439_12_gram67_right_eq : splitChild? row11439Orientation.signs box11439_12_gram67_run0 0 0 0 5 (157284396116449) true = box11439_12_gram67_right := by decide +kernel

private theorem box11439_12_gram68_run : box11439_12_gram67_left.bind (run row11439Orientation.signs 0 0x0) = box11439_12_gram67_left :=
  run_from_zero row11439Orientation.signs 0 box11439_12_gram67_left

private def box11439_12_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram67_left 0 0 3 10 (-140339654262072) false).map Grid.toRows)
private def box11439_12_gram68_left : Option (Grid 12) := box11439_12_gram68_leftRows.map Grid.ofRows
private theorem box11439_12_gram68_left_eq : splitChild? row11439Orientation.signs box11439_12_gram67_left 0 0 3 10 (-140339654262072) false = box11439_12_gram68_left := by decide +kernel

private def box11439_12_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram67_left 0 0 3 10 (-140339654262072) true).map Grid.toRows)
private def box11439_12_gram68_right : Option (Grid 12) := box11439_12_gram68_rightRows.map Grid.ofRows
private theorem box11439_12_gram68_right_eq : splitChild? row11439Orientation.signs box11439_12_gram67_left 0 0 3 10 (-140339654262072) true = box11439_12_gram68_right := by decide +kernel

private def box11439_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram68_left.bind (run row11439Orientation.signs 14 0x4250a05240a1a276a05276a1a276a183a07381707083807387a3a753))).map Grid.toRows)
private def box11439_12_gram69_run0 : Option (Grid 12) := box11439_12_gram69_run0Rows.map Grid.ofRows
private theorem box11439_12_gram69_run0_eq : (box11439_12_gram68_left.bind (run row11439Orientation.signs 14 0x4250a05240a1a276a05276a1a276a183a07381707083807387a3a753)) = box11439_12_gram69_run0 := by decide +kernel

private theorem box11439_12_gram69_run : box11439_12_gram68_left.bind (run row11439Orientation.signs 14 0x4250a05240a1a276a05276a1a276a183a07381707083807387a3a753) = box11439_12_gram69_run0 :=
  box11439_12_gram69_run0_eq

private def box11439_12_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram69_run0 0 0 3 5 (-48848150586233) false).map Grid.toRows)
private def box11439_12_gram69_left : Option (Grid 12) := box11439_12_gram69_leftRows.map Grid.ofRows
private theorem box11439_12_gram69_left_eq : splitChild? row11439Orientation.signs box11439_12_gram69_run0 0 0 3 5 (-48848150586233) false = box11439_12_gram69_left := by decide +kernel

private def box11439_12_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram69_run0 0 0 3 5 (-48848150586233) true).map Grid.toRows)
private def box11439_12_gram69_right : Option (Grid 12) := box11439_12_gram69_rightRows.map Grid.ofRows
private theorem box11439_12_gram69_right_eq : splitChild? row11439Orientation.signs box11439_12_gram69_run0 0 0 3 5 (-48848150586233) true = box11439_12_gram69_right := by decide +kernel

private def box11439_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram69_left.bind (run row11439Orientation.signs 19 0x8052825082408530823082a55083805340a1425032404310a27676a585a3a753425340538530))).map Grid.toRows)
private def box11439_12_gram70_run0 : Option (Grid 12) := box11439_12_gram70_run0Rows.map Grid.ofRows
private theorem box11439_12_gram70_run0_eq : (box11439_12_gram69_left.bind (run row11439Orientation.signs 19 0x8052825082408530823082a55083805340a1425032404310a27676a585a3a753425340538530)) = box11439_12_gram70_run0 := by decide +kernel

private theorem box11439_12_gram70_run : box11439_12_gram69_left.bind (run row11439Orientation.signs 19 0x8052825082408530823082a55083805340a1425032404310a27676a585a3a753425340538530) = box11439_12_gram70_run0 :=
  box11439_12_gram70_run0_eq

def box11439_12_gram70 : Tree 12 := .close 19 0x8052825082408530823082a55083805340a1425032404310a27676a585a3a753425340538530
private theorem box11439_12_gram70_checked : box11439_12_gram70.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram69_left = true :=
  Tree.checkToFrom_close_eq box11439_12_gram70_run (by decide +kernel)

private def box11439_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram69_right.bind (run row11439Orientation.signs 2 0xa076a753))).map Grid.toRows)
private def box11439_12_gram71_run0 : Option (Grid 12) := box11439_12_gram71_run0Rows.map Grid.ofRows
private theorem box11439_12_gram71_run0_eq : (box11439_12_gram69_right.bind (run row11439Orientation.signs 2 0xa076a753)) = box11439_12_gram71_run0 := by decide +kernel

private theorem box11439_12_gram71_run : box11439_12_gram69_right.bind (run row11439Orientation.signs 2 0xa076a753) = box11439_12_gram71_run0 :=
  box11439_12_gram71_run0_eq

def box11439_12_gram71 : Tree 12 := .close 2 0xa076a753
private theorem box11439_12_gram71_checked : box11439_12_gram71.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram69_right = true :=
  Tree.checkToFrom_close_eq box11439_12_gram71_run (by decide +kernel)

def box11439_12_gram69 : Tree 12 := .split 14 0x4250a05240a1a276a05276a1a276a183a07381707083807387a3a753 3 5 (-48848150586233) box11439_12_gram70 box11439_12_gram71
private theorem box11439_12_gram69_checked : box11439_12_gram69.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram68_left = true :=
  Tree.checkToFrom_split_eq box11439_12_gram69_run box11439_12_gram69_left_eq box11439_12_gram69_right_eq box11439_12_gram70_checked box11439_12_gram71_checked

private def box11439_12_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram68_right.bind (run row11439Orientation.signs 3 0x708387a385a3))).map Grid.toRows)
private def box11439_12_gram72_run0 : Option (Grid 12) := box11439_12_gram72_run0Rows.map Grid.ofRows
private theorem box11439_12_gram72_run0_eq : (box11439_12_gram68_right.bind (run row11439Orientation.signs 3 0x708387a385a3)) = box11439_12_gram72_run0 := by decide +kernel

private theorem box11439_12_gram72_run : box11439_12_gram68_right.bind (run row11439Orientation.signs 3 0x708387a385a3) = box11439_12_gram72_run0 :=
  box11439_12_gram72_run0_eq

private def box11439_12_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram72_run0 0 0 3 5 (-48848150586233) false).map Grid.toRows)
private def box11439_12_gram72_left : Option (Grid 12) := box11439_12_gram72_leftRows.map Grid.ofRows
private theorem box11439_12_gram72_left_eq : splitChild? row11439Orientation.signs box11439_12_gram72_run0 0 0 3 5 (-48848150586233) false = box11439_12_gram72_left := by decide +kernel

private def box11439_12_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram72_run0 0 0 3 5 (-48848150586233) true).map Grid.toRows)
private def box11439_12_gram72_right : Option (Grid 12) := box11439_12_gram72_rightRows.map Grid.ofRows
private theorem box11439_12_gram72_right_eq : splitChild? row11439Orientation.signs box11439_12_gram72_run0 0 0 3 5 (-48848150586233) true = box11439_12_gram72_right := by decide +kernel

private def box11439_12_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram72_left.bind (run row11439Orientation.signs 32 0x852050a882a5a083a05280528271a2418231853082308130213082a532a5a18350838053a243327081704250431085a37083a073a7538753425370534053403143508530))).map Grid.toRows)
private def box11439_12_gram73_run0 : Option (Grid 12) := box11439_12_gram73_run0Rows.map Grid.ofRows
private theorem box11439_12_gram73_run0_eq : (box11439_12_gram72_left.bind (run row11439Orientation.signs 32 0x852050a882a5a083a05280528271a2418231853082308130213082a532a5a18350838053a243327081704250431085a37083a073a7538753425370534053403143508530)) = box11439_12_gram73_run0 := by decide +kernel

private def box11439_12_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram73_run0.bind (run row11439Orientation.signs 2 0x852050a8))).map Grid.toRows)
private def box11439_12_gram73_run32 : Option (Grid 12) := box11439_12_gram73_run32Rows.map Grid.ofRows
private theorem box11439_12_gram73_run32_eq : (box11439_12_gram73_run0.bind (run row11439Orientation.signs 2 0x852050a8)) = box11439_12_gram73_run32 := by decide +kernel

private theorem box11439_12_gram73_run : box11439_12_gram72_left.bind (run row11439Orientation.signs 34 0x852050a882a5a083a05280528271a2418231853082308130213082a532a5a18350838053a243327081704250431085a37083a073a7538753425370534053403143508530) = box11439_12_gram73_run32 :=
  run_from_eq row11439Orientation.signs 32 2 0x852050a882a5a083a05280528271a2418231853082308130213082a532a5a18350838053a243327081704250431085a37083a073a7538753425370534053403143508530 box11439_12_gram73_run0_eq (box11439_12_gram73_run32_eq)

def box11439_12_gram73 : Tree 12 := .close 34 0x852050a882a5a083a05280528271a2418231853082308130213082a532a5a18350838053a243327081704250431085a37083a073a7538753425370534053403143508530
private theorem box11439_12_gram73_checked : box11439_12_gram73.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram72_left = true :=
  Tree.checkToFrom_close_eq box11439_12_gram73_run (by decide +kernel)

private def box11439_12_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram72_right.bind (run row11439Orientation.signs 32 0x10a3a043a052a1425032a2413241a43021304320421042532153a152513240a132414021213032a5a1835183a05232708170a27676a585a3a073a75387537053))).map Grid.toRows)
private def box11439_12_gram74_run0 : Option (Grid 12) := box11439_12_gram74_run0Rows.map Grid.ofRows
private theorem box11439_12_gram74_run0_eq : (box11439_12_gram72_right.bind (run row11439Orientation.signs 32 0x10a3a043a052a1425032a2413241a43021304320421042532153a152513240a132414021213032a5a1835183a05232708170a27676a585a3a073a75387537053)) = box11439_12_gram74_run0 := by decide +kernel

private theorem box11439_12_gram74_run : box11439_12_gram72_right.bind (run row11439Orientation.signs 32 0x10a3a043a052a1425032a2413241a43021304320421042532153a152513240a132414021213032a5a1835183a05232708170a27676a585a3a073a75387537053) = box11439_12_gram74_run0 :=
  box11439_12_gram74_run0_eq

def box11439_12_gram74 : Tree 12 := .close 32 0x10a3a043a052a1425032a2413241a43021304320421042532153a152513240a132414021213032a5a1835183a05232708170a27676a585a3a073a75387537053
private theorem box11439_12_gram74_checked : box11439_12_gram74.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram72_right = true :=
  Tree.checkToFrom_close_eq box11439_12_gram74_run (by decide +kernel)

def box11439_12_gram72 : Tree 12 := .split 3 0x708387a385a3 3 5 (-48848150586233) box11439_12_gram73 box11439_12_gram74
private theorem box11439_12_gram72_checked : box11439_12_gram72.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram68_right = true :=
  Tree.checkToFrom_split_eq box11439_12_gram72_run box11439_12_gram72_left_eq box11439_12_gram72_right_eq box11439_12_gram73_checked box11439_12_gram74_checked

def box11439_12_gram68 : Tree 12 := .split 0 0x0 3 10 (-140339654262072) box11439_12_gram69 box11439_12_gram72
private theorem box11439_12_gram68_checked : box11439_12_gram68.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram67_left = true :=
  Tree.checkToFrom_split_eq box11439_12_gram68_run box11439_12_gram68_left_eq box11439_12_gram68_right_eq box11439_12_gram69_checked box11439_12_gram72_checked

private def box11439_12_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram67_right.bind (run row11439Orientation.signs 2 0x53a88530))).map Grid.toRows)
private def box11439_12_gram75_run0 : Option (Grid 12) := box11439_12_gram75_run0Rows.map Grid.ofRows
private theorem box11439_12_gram75_run0_eq : (box11439_12_gram67_right.bind (run row11439Orientation.signs 2 0x53a88530)) = box11439_12_gram75_run0 := by decide +kernel

private theorem box11439_12_gram75_run : box11439_12_gram67_right.bind (run row11439Orientation.signs 2 0x53a88530) = box11439_12_gram75_run0 :=
  box11439_12_gram75_run0_eq

def box11439_12_gram75 : Tree 12 := .close 2 0x53a88530
private theorem box11439_12_gram75_checked : box11439_12_gram75.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram67_right = true :=
  Tree.checkToFrom_close_eq box11439_12_gram75_run (by decide +kernel)

def box11439_12_gram67 : Tree 12 := .split 1 0x7053 0 5 (157284396116449) box11439_12_gram68 box11439_12_gram75
private theorem box11439_12_gram67_checked : box11439_12_gram67.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram65_right = true :=
  Tree.checkToFrom_split_eq box11439_12_gram67_run box11439_12_gram67_left_eq box11439_12_gram67_right_eq box11439_12_gram68_checked box11439_12_gram75_checked

def box11439_12_gram65 : Tree 12 := .split 4 0x4031431040314310 3 5 (-71108139688007) box11439_12_gram66 box11439_12_gram67
private theorem box11439_12_gram65_checked : box11439_12_gram65.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram55_right = true :=
  Tree.checkToFrom_split_eq box11439_12_gram65_run box11439_12_gram65_left_eq box11439_12_gram65_right_eq box11439_12_gram66_checked box11439_12_gram67_checked

def box11439_12_gram55 : Tree 12 := .split 1 0x4053 3 10 (-163089952817595) box11439_12_gram56 box11439_12_gram65
theorem box11439_12_gram55_checked : box11439_12_gram55.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box11439_12_gram55_run box11439_12_gram55_left_eq box11439_12_gram55_right_eq box11439_12_gram56_checked box11439_12_gram65_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
