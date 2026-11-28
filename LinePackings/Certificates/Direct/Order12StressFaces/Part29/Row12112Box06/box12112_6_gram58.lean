module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box06.Bounds

/-! # Gram checks for row 12112 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_6_gram58_run : box12112_6_gram57_left.bind (run row12112Orientation.signs 0 0x0) = box12112_6_gram57_left :=
  run_from_zero row12112Orientation.signs 0 box12112_6_gram57_left

private def box12112_6_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram57_left 0 0 2 8 (-158017747898744) false).map Grid.toRows)
private def box12112_6_gram58_left : Option (Grid 12) := box12112_6_gram58_leftRows.map Grid.ofRows
private theorem box12112_6_gram58_left_eq : splitChild? row12112Orientation.signs box12112_6_gram57_left 0 0 2 8 (-158017747898744) false = box12112_6_gram58_left := by decide +kernel

private def box12112_6_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram57_left 0 0 2 8 (-158017747898744) true).map Grid.toRows)
private def box12112_6_gram58_right : Option (Grid 12) := box12112_6_gram58_rightRows.map Grid.ofRows
private theorem box12112_6_gram58_right_eq : splitChild? row12112Orientation.signs box12112_6_gram57_left 0 0 2 8 (-158017747898744) true = box12112_6_gram58_right := by decide +kernel

private theorem box12112_6_gram59_run : box12112_6_gram58_left.bind (run row12112Orientation.signs 0 0x0) = box12112_6_gram58_left :=
  run_from_zero row12112Orientation.signs 0 box12112_6_gram58_left

private def box12112_6_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram58_left 0 0 2 3 (47158011418269) false).map Grid.toRows)
private def box12112_6_gram59_left : Option (Grid 12) := box12112_6_gram59_leftRows.map Grid.ofRows
private theorem box12112_6_gram59_left_eq : splitChild? row12112Orientation.signs box12112_6_gram58_left 0 0 2 3 (47158011418269) false = box12112_6_gram59_left := by decide +kernel

private def box12112_6_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram58_left 0 0 2 3 (47158011418269) true).map Grid.toRows)
private def box12112_6_gram59_right : Option (Grid 12) := box12112_6_gram59_rightRows.map Grid.ofRows
private theorem box12112_6_gram59_right_eq : splitChild? row12112Orientation.signs box12112_6_gram58_left 0 0 2 3 (47158011418269) true = box12112_6_gram59_right := by decide +kernel

private def box12112_6_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram59_left.bind (run row12112Orientation.signs 3 0x728386326032))).map Grid.toRows)
private def box12112_6_gram60_run0 : Option (Grid 12) := box12112_6_gram60_run0Rows.map Grid.ofRows
private theorem box12112_6_gram60_run0_eq : (box12112_6_gram59_left.bind (run row12112Orientation.signs 3 0x728386326032)) = box12112_6_gram60_run0 := by decide +kernel

private theorem box12112_6_gram60_run : box12112_6_gram59_left.bind (run row12112Orientation.signs 3 0x728386326032) = box12112_6_gram60_run0 :=
  box12112_6_gram60_run0_eq

private def box12112_6_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram60_run0 0 0 3 6 (-60601895148135) false).map Grid.toRows)
private def box12112_6_gram60_left : Option (Grid 12) := box12112_6_gram60_leftRows.map Grid.ofRows
private theorem box12112_6_gram60_left_eq : splitChild? row12112Orientation.signs box12112_6_gram60_run0 0 0 3 6 (-60601895148135) false = box12112_6_gram60_left := by decide +kernel

private def box12112_6_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram60_run0 0 0 3 6 (-60601895148135) true).map Grid.toRows)
private def box12112_6_gram60_right : Option (Grid 12) := box12112_6_gram60_rightRows.map Grid.ofRows
private theorem box12112_6_gram60_right_eq : splitChild? row12112Orientation.signs box12112_6_gram60_run0 0 0 3 6 (-60601895148135) true = box12112_6_gram60_right := by decide +kernel

private def box12112_6_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram60_left.bind (run row12112Orientation.signs 3 0x867372638632))).map Grid.toRows)
private def box12112_6_gram61_run0 : Option (Grid 12) := box12112_6_gram61_run0Rows.map Grid.ofRows
private theorem box12112_6_gram61_run0_eq : (box12112_6_gram60_left.bind (run row12112Orientation.signs 3 0x867372638632)) = box12112_6_gram61_run0 := by decide +kernel

private theorem box12112_6_gram61_run : box12112_6_gram60_left.bind (run row12112Orientation.signs 3 0x867372638632) = box12112_6_gram61_run0 :=
  box12112_6_gram61_run0_eq

private def box12112_6_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram61_run0 0 0 2 8 (-180993824145406) false).map Grid.toRows)
private def box12112_6_gram61_left : Option (Grid 12) := box12112_6_gram61_leftRows.map Grid.ofRows
private theorem box12112_6_gram61_left_eq : splitChild? row12112Orientation.signs box12112_6_gram61_run0 0 0 2 8 (-180993824145406) false = box12112_6_gram61_left := by decide +kernel

private def box12112_6_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram61_run0 0 0 2 8 (-180993824145406) true).map Grid.toRows)
private def box12112_6_gram61_right : Option (Grid 12) := box12112_6_gram61_rightRows.map Grid.ofRows
private theorem box12112_6_gram61_right_eq : splitChild? row12112Orientation.signs box12112_6_gram61_run0 0 0 2 8 (-180993824145406) true = box12112_6_gram61_right := by decide +kernel

private def box12112_6_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram61_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_6_gram62_run0 : Option (Grid 12) := box12112_6_gram62_run0Rows.map Grid.ofRows
private theorem box12112_6_gram62_run0_eq : (box12112_6_gram61_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_6_gram62_run0 := by decide +kernel

private theorem box12112_6_gram62_run : box12112_6_gram61_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_6_gram62_run0 :=
  box12112_6_gram62_run0_eq

def box12112_6_gram62 : Tree 12 := .close 1 0x8120
private theorem box12112_6_gram62_checked : box12112_6_gram62.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram61_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram62_run (by decide +kernel)

private def box12112_6_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram61_right.bind (run row12112Orientation.signs 1 0x9286))).map Grid.toRows)
private def box12112_6_gram63_run0 : Option (Grid 12) := box12112_6_gram63_run0Rows.map Grid.ofRows
private theorem box12112_6_gram63_run0_eq : (box12112_6_gram61_right.bind (run row12112Orientation.signs 1 0x9286)) = box12112_6_gram63_run0 := by decide +kernel

private theorem box12112_6_gram63_run : box12112_6_gram61_right.bind (run row12112Orientation.signs 1 0x9286) = box12112_6_gram63_run0 :=
  box12112_6_gram63_run0_eq

private def box12112_6_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram63_run0 0 0 2 3 (31993138287455) false).map Grid.toRows)
private def box12112_6_gram63_left : Option (Grid 12) := box12112_6_gram63_leftRows.map Grid.ofRows
private theorem box12112_6_gram63_left_eq : splitChild? row12112Orientation.signs box12112_6_gram63_run0 0 0 2 3 (31993138287455) false = box12112_6_gram63_left := by decide +kernel

private def box12112_6_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram63_run0 0 0 2 3 (31993138287455) true).map Grid.toRows)
private def box12112_6_gram63_right : Option (Grid 12) := box12112_6_gram63_rightRows.map Grid.ofRows
private theorem box12112_6_gram63_right_eq : splitChild? row12112Orientation.signs box12112_6_gram63_run0 0 0 2 3 (31993138287455) true = box12112_6_gram63_right := by decide +kernel

private def box12112_6_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram63_left.bind (run row12112Orientation.signs 7 0x9285956395829362653292712130))).map Grid.toRows)
private def box12112_6_gram64_run0 : Option (Grid 12) := box12112_6_gram64_run0Rows.map Grid.ofRows
private theorem box12112_6_gram64_run0_eq : (box12112_6_gram63_left.bind (run row12112Orientation.signs 7 0x9285956395829362653292712130)) = box12112_6_gram64_run0 := by decide +kernel

private theorem box12112_6_gram64_run : box12112_6_gram63_left.bind (run row12112Orientation.signs 7 0x9285956395829362653292712130) = box12112_6_gram64_run0 :=
  box12112_6_gram64_run0_eq

def box12112_6_gram64 : Tree 12 := .close 7 0x9285956395829362653292712130
private theorem box12112_6_gram64_checked : box12112_6_gram64.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram63_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram64_run (by decide +kernel)

private def box12112_6_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram63_right.bind (run row12112Orientation.signs 8 0x92859563958295629362653292712130))).map Grid.toRows)
private def box12112_6_gram65_run0 : Option (Grid 12) := box12112_6_gram65_run0Rows.map Grid.ofRows
private theorem box12112_6_gram65_run0_eq : (box12112_6_gram63_right.bind (run row12112Orientation.signs 8 0x92859563958295629362653292712130)) = box12112_6_gram65_run0 := by decide +kernel

private theorem box12112_6_gram65_run : box12112_6_gram63_right.bind (run row12112Orientation.signs 8 0x92859563958295629362653292712130) = box12112_6_gram65_run0 :=
  box12112_6_gram65_run0_eq

def box12112_6_gram65 : Tree 12 := .close 8 0x92859563958295629362653292712130
private theorem box12112_6_gram65_checked : box12112_6_gram65.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram63_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram65_run (by decide +kernel)

def box12112_6_gram63 : Tree 12 := .split 1 0x9286 2 3 (31993138287455) box12112_6_gram64 box12112_6_gram65
private theorem box12112_6_gram63_checked : box12112_6_gram63.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram61_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram63_run box12112_6_gram63_left_eq box12112_6_gram63_right_eq box12112_6_gram64_checked box12112_6_gram65_checked

def box12112_6_gram61 : Tree 12 := .split 3 0x867372638632 2 8 (-180993824145406) box12112_6_gram62 box12112_6_gram63
private theorem box12112_6_gram61_checked : box12112_6_gram61.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram60_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram61_run box12112_6_gram61_left_eq box12112_6_gram61_right_eq box12112_6_gram62_checked box12112_6_gram63_checked

private def box12112_6_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram60_right.bind (run row12112Orientation.signs 6 0x756376838673726365326130))).map Grid.toRows)
private def box12112_6_gram66_run0 : Option (Grid 12) := box12112_6_gram66_run0Rows.map Grid.ofRows
private theorem box12112_6_gram66_run0_eq : (box12112_6_gram60_right.bind (run row12112Orientation.signs 6 0x756376838673726365326130)) = box12112_6_gram66_run0 := by decide +kernel

private theorem box12112_6_gram66_run : box12112_6_gram60_right.bind (run row12112Orientation.signs 6 0x756376838673726365326130) = box12112_6_gram66_run0 :=
  box12112_6_gram66_run0_eq

private def box12112_6_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram66_run0 0 0 2 8 (-181549328355761) false).map Grid.toRows)
private def box12112_6_gram66_left : Option (Grid 12) := box12112_6_gram66_leftRows.map Grid.ofRows
private theorem box12112_6_gram66_left_eq : splitChild? row12112Orientation.signs box12112_6_gram66_run0 0 0 2 8 (-181549328355761) false = box12112_6_gram66_left := by decide +kernel

private def box12112_6_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram66_run0 0 0 2 8 (-181549328355761) true).map Grid.toRows)
private def box12112_6_gram66_right : Option (Grid 12) := box12112_6_gram66_rightRows.map Grid.ofRows
private theorem box12112_6_gram66_right_eq : splitChild? row12112Orientation.signs box12112_6_gram66_run0 0 0 2 8 (-181549328355761) true = box12112_6_gram66_right := by decide +kernel

private def box12112_6_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram66_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_6_gram67_run0 : Option (Grid 12) := box12112_6_gram67_run0Rows.map Grid.ofRows
private theorem box12112_6_gram67_run0_eq : (box12112_6_gram66_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_6_gram67_run0 := by decide +kernel

private theorem box12112_6_gram67_run : box12112_6_gram66_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_6_gram67_run0 :=
  box12112_6_gram67_run0_eq

def box12112_6_gram67 : Tree 12 := .close 1 0x8120
private theorem box12112_6_gram67_checked : box12112_6_gram67.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram66_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram67_run (by decide +kernel)

private theorem box12112_6_gram68_run : box12112_6_gram66_right.bind (run row12112Orientation.signs 0 0x0) = box12112_6_gram66_right :=
  run_from_zero row12112Orientation.signs 0 box12112_6_gram66_right

private def box12112_6_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram66_right 0 0 2 3 (31993138287455) false).map Grid.toRows)
private def box12112_6_gram68_left : Option (Grid 12) := box12112_6_gram68_leftRows.map Grid.ofRows
private theorem box12112_6_gram68_left_eq : splitChild? row12112Orientation.signs box12112_6_gram66_right 0 0 2 3 (31993138287455) false = box12112_6_gram68_left := by decide +kernel

private def box12112_6_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram66_right 0 0 2 3 (31993138287455) true).map Grid.toRows)
private def box12112_6_gram68_right : Option (Grid 12) := box12112_6_gram68_rightRows.map Grid.ofRows
private theorem box12112_6_gram68_right_eq : splitChild? row12112Orientation.signs box12112_6_gram66_right 0 0 2 3 (31993138287455) true = box12112_6_gram68_right := by decide +kernel

private def box12112_6_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram68_left.bind (run row12112Orientation.signs 6 0x958272857532728392712130))).map Grid.toRows)
private def box12112_6_gram69_run0 : Option (Grid 12) := box12112_6_gram69_run0Rows.map Grid.ofRows
private theorem box12112_6_gram69_run0_eq : (box12112_6_gram68_left.bind (run row12112Orientation.signs 6 0x958272857532728392712130)) = box12112_6_gram69_run0 := by decide +kernel

private theorem box12112_6_gram69_run : box12112_6_gram68_left.bind (run row12112Orientation.signs 6 0x958272857532728392712130) = box12112_6_gram69_run0 :=
  box12112_6_gram69_run0_eq

private def box12112_6_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram69_run0 0 0 3 6 (-48525404059003) false).map Grid.toRows)
private def box12112_6_gram69_left : Option (Grid 12) := box12112_6_gram69_leftRows.map Grid.ofRows
private theorem box12112_6_gram69_left_eq : splitChild? row12112Orientation.signs box12112_6_gram69_run0 0 0 3 6 (-48525404059003) false = box12112_6_gram69_left := by decide +kernel

private def box12112_6_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram69_run0 0 0 3 6 (-48525404059003) true).map Grid.toRows)
private def box12112_6_gram69_right : Option (Grid 12) := box12112_6_gram69_rightRows.map Grid.ofRows
private theorem box12112_6_gram69_right_eq : splitChild? row12112Orientation.signs box12112_6_gram69_run0 0 0 3 6 (-48525404059003) true = box12112_6_gram69_right := by decide +kernel

private def box12112_6_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram69_left.bind (run row12112Orientation.signs 5 0x92868695928595636532))).map Grid.toRows)
private def box12112_6_gram70_run0 : Option (Grid 12) := box12112_6_gram70_run0Rows.map Grid.ofRows
private theorem box12112_6_gram70_run0_eq : (box12112_6_gram69_left.bind (run row12112Orientation.signs 5 0x92868695928595636532)) = box12112_6_gram70_run0 := by decide +kernel

private theorem box12112_6_gram70_run : box12112_6_gram69_left.bind (run row12112Orientation.signs 5 0x92868695928595636532) = box12112_6_gram70_run0 :=
  box12112_6_gram70_run0_eq

def box12112_6_gram70 : Tree 12 := .close 5 0x92868695928595636532
private theorem box12112_6_gram70_checked : box12112_6_gram70.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram69_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram70_run (by decide +kernel)

private def box12112_6_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram69_right.bind (run row12112Orientation.signs 2 0x65326132))).map Grid.toRows)
private def box12112_6_gram71_run0 : Option (Grid 12) := box12112_6_gram71_run0Rows.map Grid.ofRows
private theorem box12112_6_gram71_run0_eq : (box12112_6_gram69_right.bind (run row12112Orientation.signs 2 0x65326132)) = box12112_6_gram71_run0 := by decide +kernel

private theorem box12112_6_gram71_run : box12112_6_gram69_right.bind (run row12112Orientation.signs 2 0x65326132) = box12112_6_gram71_run0 :=
  box12112_6_gram71_run0_eq

private def box12112_6_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram71_run0 0 0 2 8 (-169783538127253) false).map Grid.toRows)
private def box12112_6_gram71_left : Option (Grid 12) := box12112_6_gram71_leftRows.map Grid.ofRows
private theorem box12112_6_gram71_left_eq : splitChild? row12112Orientation.signs box12112_6_gram71_run0 0 0 2 8 (-169783538127253) false = box12112_6_gram71_left := by decide +kernel

private def box12112_6_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram71_run0 0 0 2 8 (-169783538127253) true).map Grid.toRows)
private def box12112_6_gram71_right : Option (Grid 12) := box12112_6_gram71_rightRows.map Grid.ofRows
private theorem box12112_6_gram71_right_eq : splitChild? row12112Orientation.signs box12112_6_gram71_run0 0 0 2 8 (-169783538127253) true = box12112_6_gram71_right := by decide +kernel

private def box12112_6_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram71_left.bind (run row12112Orientation.signs 20 0x31203296928686938673216376919271976161979176936595829172713292867683728386528632))).map Grid.toRows)
private def box12112_6_gram72_run0 : Option (Grid 12) := box12112_6_gram72_run0Rows.map Grid.ofRows
private theorem box12112_6_gram72_run0_eq : (box12112_6_gram71_left.bind (run row12112Orientation.signs 20 0x31203296928686938673216376919271976161979176936595829172713292867683728386528632)) = box12112_6_gram72_run0 := by decide +kernel

private theorem box12112_6_gram72_run : box12112_6_gram71_left.bind (run row12112Orientation.signs 20 0x31203296928686938673216376919271976161979176936595829172713292867683728386528632) = box12112_6_gram72_run0 :=
  box12112_6_gram72_run0_eq

def box12112_6_gram72 : Tree 12 := .close 20 0x31203296928686938673216376919271976161979176936595829172713292867683728386528632
private theorem box12112_6_gram72_checked : box12112_6_gram72.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram71_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram72_run (by decide +kernel)

private def box12112_6_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram71_right.bind (run row12112Orientation.signs 5 0x91727132928672858652))).map Grid.toRows)
private def box12112_6_gram73_run0 : Option (Grid 12) := box12112_6_gram73_run0Rows.map Grid.ofRows
private theorem box12112_6_gram73_run0_eq : (box12112_6_gram71_right.bind (run row12112Orientation.signs 5 0x91727132928672858652)) = box12112_6_gram73_run0 := by decide +kernel

private theorem box12112_6_gram73_run : box12112_6_gram71_right.bind (run row12112Orientation.signs 5 0x91727132928672858652) = box12112_6_gram73_run0 :=
  box12112_6_gram73_run0_eq

private def box12112_6_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram73_run0 0 0 2 3 (24410701722048) false).map Grid.toRows)
private def box12112_6_gram73_left : Option (Grid 12) := box12112_6_gram73_leftRows.map Grid.ofRows
private theorem box12112_6_gram73_left_eq : splitChild? row12112Orientation.signs box12112_6_gram73_run0 0 0 2 3 (24410701722048) false = box12112_6_gram73_left := by decide +kernel

private def box12112_6_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram73_run0 0 0 2 3 (24410701722048) true).map Grid.toRows)
private def box12112_6_gram73_right : Option (Grid 12) := box12112_6_gram73_rightRows.map Grid.ofRows
private theorem box12112_6_gram73_right_eq : splitChild? row12112Orientation.signs box12112_6_gram73_run0 0 0 2 3 (24410701722048) true = box12112_6_gram73_right := by decide +kernel

private def box12112_6_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram73_left.bind (run row12112Orientation.signs 13 0x9865869365939563958293629286928393628632653292712130))).map Grid.toRows)
private def box12112_6_gram74_run0 : Option (Grid 12) := box12112_6_gram74_run0Rows.map Grid.ofRows
private theorem box12112_6_gram74_run0_eq : (box12112_6_gram73_left.bind (run row12112Orientation.signs 13 0x9865869365939563958293629286928393628632653292712130)) = box12112_6_gram74_run0 := by decide +kernel

private theorem box12112_6_gram74_run : box12112_6_gram73_left.bind (run row12112Orientation.signs 13 0x9865869365939563958293629286928393628632653292712130) = box12112_6_gram74_run0 :=
  box12112_6_gram74_run0_eq

def box12112_6_gram74 : Tree 12 := .close 13 0x9865869365939563958293629286928393628632653292712130
private theorem box12112_6_gram74_checked : box12112_6_gram74.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram73_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram74_run (by decide +kernel)

private def box12112_6_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram73_right.bind (run row12112Orientation.signs 8 0x92859283956395629362653292712130))).map Grid.toRows)
private def box12112_6_gram75_run0 : Option (Grid 12) := box12112_6_gram75_run0Rows.map Grid.ofRows
private theorem box12112_6_gram75_run0_eq : (box12112_6_gram73_right.bind (run row12112Orientation.signs 8 0x92859283956395629362653292712130)) = box12112_6_gram75_run0 := by decide +kernel

private theorem box12112_6_gram75_run : box12112_6_gram73_right.bind (run row12112Orientation.signs 8 0x92859283956395629362653292712130) = box12112_6_gram75_run0 :=
  box12112_6_gram75_run0_eq

def box12112_6_gram75 : Tree 12 := .close 8 0x92859283956395629362653292712130
private theorem box12112_6_gram75_checked : box12112_6_gram75.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram73_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram75_run (by decide +kernel)

def box12112_6_gram73 : Tree 12 := .split 5 0x91727132928672858652 2 3 (24410701722048) box12112_6_gram74 box12112_6_gram75
private theorem box12112_6_gram73_checked : box12112_6_gram73.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram71_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram73_run box12112_6_gram73_left_eq box12112_6_gram73_right_eq box12112_6_gram74_checked box12112_6_gram75_checked

def box12112_6_gram71 : Tree 12 := .split 2 0x65326132 2 8 (-169783538127253) box12112_6_gram72 box12112_6_gram73
private theorem box12112_6_gram71_checked : box12112_6_gram71.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram69_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram71_run box12112_6_gram71_left_eq box12112_6_gram71_right_eq box12112_6_gram72_checked box12112_6_gram73_checked

def box12112_6_gram69 : Tree 12 := .split 6 0x958272857532728392712130 3 6 (-48525404059003) box12112_6_gram70 box12112_6_gram71
private theorem box12112_6_gram69_checked : box12112_6_gram69.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram68_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram69_run box12112_6_gram69_left_eq box12112_6_gram69_right_eq box12112_6_gram70_checked box12112_6_gram71_checked

private def box12112_6_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram68_right.bind (run row12112Orientation.signs 7 0x8296928692639362863292712130))).map Grid.toRows)
private def box12112_6_gram76_run0 : Option (Grid 12) := box12112_6_gram76_run0Rows.map Grid.ofRows
private theorem box12112_6_gram76_run0_eq : (box12112_6_gram68_right.bind (run row12112Orientation.signs 7 0x8296928692639362863292712130)) = box12112_6_gram76_run0 := by decide +kernel

private theorem box12112_6_gram76_run : box12112_6_gram68_right.bind (run row12112Orientation.signs 7 0x8296928692639362863292712130) = box12112_6_gram76_run0 :=
  box12112_6_gram76_run0_eq

def box12112_6_gram76 : Tree 12 := .close 7 0x8296928692639362863292712130
private theorem box12112_6_gram76_checked : box12112_6_gram76.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram68_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram76_run (by decide +kernel)

def box12112_6_gram68 : Tree 12 := .split 0 0x0 2 3 (31993138287455) box12112_6_gram69 box12112_6_gram76
private theorem box12112_6_gram68_checked : box12112_6_gram68.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram66_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram68_run box12112_6_gram68_left_eq box12112_6_gram68_right_eq box12112_6_gram69_checked box12112_6_gram76_checked

def box12112_6_gram66 : Tree 12 := .split 6 0x756376838673726365326130 2 8 (-181549328355761) box12112_6_gram67 box12112_6_gram68
private theorem box12112_6_gram66_checked : box12112_6_gram66.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram60_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram66_run box12112_6_gram66_left_eq box12112_6_gram66_right_eq box12112_6_gram67_checked box12112_6_gram68_checked

def box12112_6_gram60 : Tree 12 := .split 3 0x728386326032 3 6 (-60601895148135) box12112_6_gram61 box12112_6_gram66
private theorem box12112_6_gram60_checked : box12112_6_gram60.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram59_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram60_run box12112_6_gram60_left_eq box12112_6_gram60_right_eq box12112_6_gram61_checked box12112_6_gram66_checked

private def box12112_6_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram59_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_6_gram77_run0 : Option (Grid 12) := box12112_6_gram77_run0Rows.map Grid.ofRows
private theorem box12112_6_gram77_run0_eq : (box12112_6_gram59_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_6_gram77_run0 := by decide +kernel

private theorem box12112_6_gram77_run : box12112_6_gram59_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_6_gram77_run0 :=
  box12112_6_gram77_run0_eq

def box12112_6_gram77 : Tree 12 := .close 1 0x8032
private theorem box12112_6_gram77_checked : box12112_6_gram77.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram59_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram77_run (by decide +kernel)

def box12112_6_gram59 : Tree 12 := .split 0 0x0 2 3 (47158011418269) box12112_6_gram60 box12112_6_gram77
private theorem box12112_6_gram59_checked : box12112_6_gram59.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram58_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram59_run box12112_6_gram59_left_eq box12112_6_gram59_right_eq box12112_6_gram60_checked box12112_6_gram77_checked

private theorem box12112_6_gram78_run : box12112_6_gram58_right.bind (run row12112Orientation.signs 0 0x0) = box12112_6_gram58_right :=
  run_from_zero row12112Orientation.signs 0 box12112_6_gram58_right

private def box12112_6_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram58_right 0 0 2 3 (47158011418269) false).map Grid.toRows)
private def box12112_6_gram78_left : Option (Grid 12) := box12112_6_gram78_leftRows.map Grid.ofRows
private theorem box12112_6_gram78_left_eq : splitChild? row12112Orientation.signs box12112_6_gram58_right 0 0 2 3 (47158011418269) false = box12112_6_gram78_left := by decide +kernel

private def box12112_6_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram58_right 0 0 2 3 (47158011418269) true).map Grid.toRows)
private def box12112_6_gram78_right : Option (Grid 12) := box12112_6_gram78_rightRows.map Grid.ofRows
private theorem box12112_6_gram78_right_eq : splitChild? row12112Orientation.signs box12112_6_gram58_right 0 0 2 3 (47158011418269) true = box12112_6_gram78_right := by decide +kernel

private theorem box12112_6_gram79_run : box12112_6_gram78_left.bind (run row12112Orientation.signs 0 0x0) = box12112_6_gram78_left :=
  run_from_zero row12112Orientation.signs 0 box12112_6_gram78_left

private def box12112_6_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram78_left 0 0 3 6 (-60601895148135) false).map Grid.toRows)
private def box12112_6_gram79_left : Option (Grid 12) := box12112_6_gram79_leftRows.map Grid.ofRows
private theorem box12112_6_gram79_left_eq : splitChild? row12112Orientation.signs box12112_6_gram78_left 0 0 3 6 (-60601895148135) false = box12112_6_gram79_left := by decide +kernel

private def box12112_6_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram78_left 0 0 3 6 (-60601895148135) true).map Grid.toRows)
private def box12112_6_gram79_right : Option (Grid 12) := box12112_6_gram79_rightRows.map Grid.ofRows
private theorem box12112_6_gram79_right_eq : splitChild? row12112Orientation.signs box12112_6_gram78_left 0 0 3 6 (-60601895148135) true = box12112_6_gram79_right := by decide +kernel

private def box12112_6_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram79_left.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_6_gram80_run0 : Option (Grid 12) := box12112_6_gram80_run0Rows.map Grid.ofRows
private theorem box12112_6_gram80_run0_eq : (box12112_6_gram79_left.bind (run row12112Orientation.signs 1 0x7263)) = box12112_6_gram80_run0 := by decide +kernel

private theorem box12112_6_gram80_run : box12112_6_gram79_left.bind (run row12112Orientation.signs 1 0x7263) = box12112_6_gram80_run0 :=
  box12112_6_gram80_run0_eq

private def box12112_6_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram80_run0 0 0 2 8 (-134486167441727) false).map Grid.toRows)
private def box12112_6_gram80_left : Option (Grid 12) := box12112_6_gram80_leftRows.map Grid.ofRows
private theorem box12112_6_gram80_left_eq : splitChild? row12112Orientation.signs box12112_6_gram80_run0 0 0 2 8 (-134486167441727) false = box12112_6_gram80_left := by decide +kernel

private def box12112_6_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram80_run0 0 0 2 8 (-134486167441727) true).map Grid.toRows)
private def box12112_6_gram80_right : Option (Grid 12) := box12112_6_gram80_rightRows.map Grid.ofRows
private theorem box12112_6_gram80_right_eq : splitChild? row12112Orientation.signs box12112_6_gram80_run0 0 0 2 8 (-134486167441727) true = box12112_6_gram80_right := by decide +kernel

private def box12112_6_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram80_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_6_gram81_run0 : Option (Grid 12) := box12112_6_gram81_run0Rows.map Grid.ofRows
private theorem box12112_6_gram81_run0_eq : (box12112_6_gram80_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_6_gram81_run0 := by decide +kernel

private theorem box12112_6_gram81_run : box12112_6_gram80_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_6_gram81_run0 :=
  box12112_6_gram81_run0_eq

private def box12112_6_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram81_run0 0 0 2 3 (31993138287455) false).map Grid.toRows)
private def box12112_6_gram81_left : Option (Grid 12) := box12112_6_gram81_leftRows.map Grid.ofRows
private theorem box12112_6_gram81_left_eq : splitChild? row12112Orientation.signs box12112_6_gram81_run0 0 0 2 3 (31993138287455) false = box12112_6_gram81_left := by decide +kernel

private def box12112_6_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram81_run0 0 0 2 3 (31993138287455) true).map Grid.toRows)
private def box12112_6_gram81_right : Option (Grid 12) := box12112_6_gram81_rightRows.map Grid.ofRows
private theorem box12112_6_gram81_right_eq : splitChild? row12112Orientation.signs box12112_6_gram81_run0 0 0 2 3 (31993138287455) true = box12112_6_gram81_right := by decide +kernel

private def box12112_6_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram81_left.bind (run row12112Orientation.signs 8 0x82969285956393628652653292712130))).map Grid.toRows)
private def box12112_6_gram82_run0 : Option (Grid 12) := box12112_6_gram82_run0Rows.map Grid.ofRows
private theorem box12112_6_gram82_run0_eq : (box12112_6_gram81_left.bind (run row12112Orientation.signs 8 0x82969285956393628652653292712130)) = box12112_6_gram82_run0 := by decide +kernel

private theorem box12112_6_gram82_run : box12112_6_gram81_left.bind (run row12112Orientation.signs 8 0x82969285956393628652653292712130) = box12112_6_gram82_run0 :=
  box12112_6_gram82_run0_eq

def box12112_6_gram82 : Tree 12 := .close 8 0x82969285956393628652653292712130
private theorem box12112_6_gram82_checked : box12112_6_gram82.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram81_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram82_run (by decide +kernel)

private def box12112_6_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram81_right.bind (run row12112Orientation.signs 10 0x9286869592859563958295628632653292712130))).map Grid.toRows)
private def box12112_6_gram83_run0 : Option (Grid 12) := box12112_6_gram83_run0Rows.map Grid.ofRows
private theorem box12112_6_gram83_run0_eq : (box12112_6_gram81_right.bind (run row12112Orientation.signs 10 0x9286869592859563958295628632653292712130)) = box12112_6_gram83_run0 := by decide +kernel

private theorem box12112_6_gram83_run : box12112_6_gram81_right.bind (run row12112Orientation.signs 10 0x9286869592859563958295628632653292712130) = box12112_6_gram83_run0 :=
  box12112_6_gram83_run0_eq

def box12112_6_gram83 : Tree 12 := .close 10 0x9286869592859563958295628632653292712130
private theorem box12112_6_gram83_checked : box12112_6_gram83.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram81_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram83_run (by decide +kernel)

def box12112_6_gram81 : Tree 12 := .split 1 0x7283 2 3 (31993138287455) box12112_6_gram82 box12112_6_gram83
private theorem box12112_6_gram81_checked : box12112_6_gram81.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram80_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram81_run box12112_6_gram81_left_eq box12112_6_gram81_right_eq box12112_6_gram82_checked box12112_6_gram83_checked

private def box12112_6_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram80_right.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_6_gram84_run0 : Option (Grid 12) := box12112_6_gram84_run0Rows.map Grid.ofRows
private theorem box12112_6_gram84_run0_eq : (box12112_6_gram80_right.bind (run row12112Orientation.signs 1 0x7283)) = box12112_6_gram84_run0 := by decide +kernel

private theorem box12112_6_gram84_run : box12112_6_gram80_right.bind (run row12112Orientation.signs 1 0x7283) = box12112_6_gram84_run0 :=
  box12112_6_gram84_run0_eq

private def box12112_6_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram84_run0 0 0 2 3 (31993138287455) false).map Grid.toRows)
private def box12112_6_gram84_left : Option (Grid 12) := box12112_6_gram84_leftRows.map Grid.ofRows
private theorem box12112_6_gram84_left_eq : splitChild? row12112Orientation.signs box12112_6_gram84_run0 0 0 2 3 (31993138287455) false = box12112_6_gram84_left := by decide +kernel

private def box12112_6_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram84_run0 0 0 2 3 (31993138287455) true).map Grid.toRows)
private def box12112_6_gram84_right : Option (Grid 12) := box12112_6_gram84_rightRows.map Grid.ofRows
private theorem box12112_6_gram84_right_eq : splitChild? row12112Orientation.signs box12112_6_gram84_run0 0 0 2 3 (31993138287455) true = box12112_6_gram84_right := by decide +kernel

private def box12112_6_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram84_left.bind (run row12112Orientation.signs 20 0x92869285869295628652659892859563865265985398956395829362653292859563538286326532))).map Grid.toRows)
private def box12112_6_gram85_run0 : Option (Grid 12) := box12112_6_gram85_run0Rows.map Grid.ofRows
private theorem box12112_6_gram85_run0_eq : (box12112_6_gram84_left.bind (run row12112Orientation.signs 20 0x92869285869295628652659892859563865265985398956395829362653292859563538286326532)) = box12112_6_gram85_run0 := by decide +kernel

private theorem box12112_6_gram85_run : box12112_6_gram84_left.bind (run row12112Orientation.signs 20 0x92869285869295628652659892859563865265985398956395829362653292859563538286326532) = box12112_6_gram85_run0 :=
  box12112_6_gram85_run0_eq

def box12112_6_gram85 : Tree 12 := .close 20 0x92869285869295628652659892859563865265985398956395829362653292859563538286326532
private theorem box12112_6_gram85_checked : box12112_6_gram85.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram84_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram85_run (by decide +kernel)

private def box12112_6_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram84_right.bind (run row12112Orientation.signs 11 0x82969285956395829562926393628632653292712130))).map Grid.toRows)
private def box12112_6_gram86_run0 : Option (Grid 12) := box12112_6_gram86_run0Rows.map Grid.ofRows
private theorem box12112_6_gram86_run0_eq : (box12112_6_gram84_right.bind (run row12112Orientation.signs 11 0x82969285956395829562926393628632653292712130)) = box12112_6_gram86_run0 := by decide +kernel

private theorem box12112_6_gram86_run : box12112_6_gram84_right.bind (run row12112Orientation.signs 11 0x82969285956395829562926393628632653292712130) = box12112_6_gram86_run0 :=
  box12112_6_gram86_run0_eq

def box12112_6_gram86 : Tree 12 := .close 11 0x82969285956395829562926393628632653292712130
private theorem box12112_6_gram86_checked : box12112_6_gram86.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram84_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram86_run (by decide +kernel)

def box12112_6_gram84 : Tree 12 := .split 1 0x7283 2 3 (31993138287455) box12112_6_gram85 box12112_6_gram86
private theorem box12112_6_gram84_checked : box12112_6_gram84.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram80_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram84_run box12112_6_gram84_left_eq box12112_6_gram84_right_eq box12112_6_gram85_checked box12112_6_gram86_checked

def box12112_6_gram80 : Tree 12 := .split 1 0x7263 2 8 (-134486167441727) box12112_6_gram81 box12112_6_gram84
private theorem box12112_6_gram80_checked : box12112_6_gram80.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram79_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram80_run box12112_6_gram80_left_eq box12112_6_gram80_right_eq box12112_6_gram81_checked box12112_6_gram84_checked

private def box12112_6_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram79_right.bind (run row12112Orientation.signs 2 0x72636532))).map Grid.toRows)
private def box12112_6_gram87_run0 : Option (Grid 12) := box12112_6_gram87_run0Rows.map Grid.ofRows
private theorem box12112_6_gram87_run0_eq : (box12112_6_gram79_right.bind (run row12112Orientation.signs 2 0x72636532)) = box12112_6_gram87_run0 := by decide +kernel

private theorem box12112_6_gram87_run : box12112_6_gram79_right.bind (run row12112Orientation.signs 2 0x72636532) = box12112_6_gram87_run0 :=
  box12112_6_gram87_run0_eq

private def box12112_6_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram87_run0 0 0 2 8 (-134486167441727) false).map Grid.toRows)
private def box12112_6_gram87_left : Option (Grid 12) := box12112_6_gram87_leftRows.map Grid.ofRows
private theorem box12112_6_gram87_left_eq : splitChild? row12112Orientation.signs box12112_6_gram87_run0 0 0 2 8 (-134486167441727) false = box12112_6_gram87_left := by decide +kernel

private def box12112_6_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram87_run0 0 0 2 8 (-134486167441727) true).map Grid.toRows)
private def box12112_6_gram87_right : Option (Grid 12) := box12112_6_gram87_rightRows.map Grid.ofRows
private theorem box12112_6_gram87_right_eq : splitChild? row12112Orientation.signs box12112_6_gram87_run0 0 0 2 8 (-134486167441727) true = box12112_6_gram87_right := by decide +kernel

private def box12112_6_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram87_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_6_gram88_run0 : Option (Grid 12) := box12112_6_gram88_run0Rows.map Grid.ofRows
private theorem box12112_6_gram88_run0_eq : (box12112_6_gram87_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_6_gram88_run0 := by decide +kernel

private theorem box12112_6_gram88_run : box12112_6_gram87_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_6_gram88_run0 :=
  box12112_6_gram88_run0_eq

private def box12112_6_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram88_run0 0 0 2 3 (31993138287455) false).map Grid.toRows)
private def box12112_6_gram88_left : Option (Grid 12) := box12112_6_gram88_leftRows.map Grid.ofRows
private theorem box12112_6_gram88_left_eq : splitChild? row12112Orientation.signs box12112_6_gram88_run0 0 0 2 3 (31993138287455) false = box12112_6_gram88_left := by decide +kernel

private def box12112_6_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram88_run0 0 0 2 3 (31993138287455) true).map Grid.toRows)
private def box12112_6_gram88_right : Option (Grid 12) := box12112_6_gram88_rightRows.map Grid.ofRows
private theorem box12112_6_gram88_right_eq : splitChild? row12112Orientation.signs box12112_6_gram88_run0 0 0 2 3 (31993138287455) true = box12112_6_gram88_right := by decide +kernel

private def box12112_6_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram88_left.bind (run row12112Orientation.signs 4 0x9582728392712130))).map Grid.toRows)
private def box12112_6_gram89_run0 : Option (Grid 12) := box12112_6_gram89_run0Rows.map Grid.ofRows
private theorem box12112_6_gram89_run0_eq : (box12112_6_gram88_left.bind (run row12112Orientation.signs 4 0x9582728392712130)) = box12112_6_gram89_run0 := by decide +kernel

private theorem box12112_6_gram89_run : box12112_6_gram88_left.bind (run row12112Orientation.signs 4 0x9582728392712130) = box12112_6_gram89_run0 :=
  box12112_6_gram89_run0_eq

private def box12112_6_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram89_run0 0 0 3 6 (-48525404059003) false).map Grid.toRows)
private def box12112_6_gram89_left : Option (Grid 12) := box12112_6_gram89_leftRows.map Grid.ofRows
private theorem box12112_6_gram89_left_eq : splitChild? row12112Orientation.signs box12112_6_gram89_run0 0 0 3 6 (-48525404059003) false = box12112_6_gram89_left := by decide +kernel

private def box12112_6_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram89_run0 0 0 3 6 (-48525404059003) true).map Grid.toRows)
private def box12112_6_gram89_right : Option (Grid 12) := box12112_6_gram89_rightRows.map Grid.ofRows
private theorem box12112_6_gram89_right_eq : splitChild? row12112Orientation.signs box12112_6_gram89_run0 0 0 3 6 (-48525404059003) true = box12112_6_gram89_right := by decide +kernel

private def box12112_6_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram89_left.bind (run row12112Orientation.signs 7 0x6532659853989563936286326532))).map Grid.toRows)
private def box12112_6_gram90_run0 : Option (Grid 12) := box12112_6_gram90_run0Rows.map Grid.ofRows
private theorem box12112_6_gram90_run0_eq : (box12112_6_gram89_left.bind (run row12112Orientation.signs 7 0x6532659853989563936286326532)) = box12112_6_gram90_run0 := by decide +kernel

private theorem box12112_6_gram90_run : box12112_6_gram89_left.bind (run row12112Orientation.signs 7 0x6532659853989563936286326532) = box12112_6_gram90_run0 :=
  box12112_6_gram90_run0_eq

def box12112_6_gram90 : Tree 12 := .close 7 0x6532659853989563936286326532
private theorem box12112_6_gram90_checked : box12112_6_gram90.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram89_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram90_run (by decide +kernel)

private def box12112_6_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram89_right.bind (run row12112Orientation.signs 14 0x8673b263b372b263b372b263b372b263b372b2767683863276326532))).map Grid.toRows)
private def box12112_6_gram91_run0 : Option (Grid 12) := box12112_6_gram91_run0Rows.map Grid.ofRows
private theorem box12112_6_gram91_run0_eq : (box12112_6_gram89_right.bind (run row12112Orientation.signs 14 0x8673b263b372b263b372b263b372b263b372b2767683863276326532)) = box12112_6_gram91_run0 := by decide +kernel

private theorem box12112_6_gram91_run : box12112_6_gram89_right.bind (run row12112Orientation.signs 14 0x8673b263b372b263b372b263b372b263b372b2767683863276326532) = box12112_6_gram91_run0 :=
  box12112_6_gram91_run0_eq

private def box12112_6_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram91_run0 0 0 2 8 (-146251957670236) false).map Grid.toRows)
private def box12112_6_gram91_left : Option (Grid 12) := box12112_6_gram91_leftRows.map Grid.ofRows
private theorem box12112_6_gram91_left_eq : splitChild? row12112Orientation.signs box12112_6_gram91_run0 0 0 2 8 (-146251957670236) false = box12112_6_gram91_left := by decide +kernel

private def box12112_6_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram91_run0 0 0 2 8 (-146251957670236) true).map Grid.toRows)
private def box12112_6_gram91_right : Option (Grid 12) := box12112_6_gram91_rightRows.map Grid.ofRows
private theorem box12112_6_gram91_right_eq : splitChild? row12112Orientation.signs box12112_6_gram91_run0 0 0 2 8 (-146251957670236) true = box12112_6_gram91_right := by decide +kernel

private def box12112_6_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram91_left.bind (run row12112Orientation.signs 15 0x976276327296927676b39263b3729283b263b37293629271928672838632))).map Grid.toRows)
private def box12112_6_gram92_run0 : Option (Grid 12) := box12112_6_gram92_run0Rows.map Grid.ofRows
private theorem box12112_6_gram92_run0_eq : (box12112_6_gram91_left.bind (run row12112Orientation.signs 15 0x976276327296927676b39263b3729283b263b37293629271928672838632)) = box12112_6_gram92_run0 := by decide +kernel

private theorem box12112_6_gram92_run : box12112_6_gram91_left.bind (run row12112Orientation.signs 15 0x976276327296927676b39263b3729283b263b37293629271928672838632) = box12112_6_gram92_run0 :=
  box12112_6_gram92_run0_eq

def box12112_6_gram92 : Tree 12 := .close 15 0x976276327296927676b39263b3729283b263b37293629271928672838632
private theorem box12112_6_gram92_checked : box12112_6_gram92.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram91_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram92_run (by decide +kernel)

private def box12112_6_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram91_right.bind (run row12112Orientation.signs 10 0x92869276928576b37683728395635382b3728632))).map Grid.toRows)
private def box12112_6_gram93_run0 : Option (Grid 12) := box12112_6_gram93_run0Rows.map Grid.ofRows
private theorem box12112_6_gram93_run0_eq : (box12112_6_gram91_right.bind (run row12112Orientation.signs 10 0x92869276928576b37683728395635382b3728632)) = box12112_6_gram93_run0 := by decide +kernel

private theorem box12112_6_gram93_run : box12112_6_gram91_right.bind (run row12112Orientation.signs 10 0x92869276928576b37683728395635382b3728632) = box12112_6_gram93_run0 :=
  box12112_6_gram93_run0_eq

def box12112_6_gram93 : Tree 12 := .close 10 0x92869276928576b37683728395635382b3728632
private theorem box12112_6_gram93_checked : box12112_6_gram93.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram91_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram93_run (by decide +kernel)

def box12112_6_gram91 : Tree 12 := .split 14 0x8673b263b372b263b372b263b372b263b372b2767683863276326532 2 8 (-146251957670236) box12112_6_gram92 box12112_6_gram93
private theorem box12112_6_gram91_checked : box12112_6_gram91.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram89_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram91_run box12112_6_gram91_left_eq box12112_6_gram91_right_eq box12112_6_gram92_checked box12112_6_gram93_checked

def box12112_6_gram89 : Tree 12 := .split 4 0x9582728392712130 3 6 (-48525404059003) box12112_6_gram90 box12112_6_gram91
private theorem box12112_6_gram89_checked : box12112_6_gram89.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram88_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram89_run box12112_6_gram89_left_eq box12112_6_gram89_right_eq box12112_6_gram90_checked box12112_6_gram91_checked

private def box12112_6_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram88_right.bind (run row12112Orientation.signs 8 0x95829562926393628632653292712130))).map Grid.toRows)
private def box12112_6_gram94_run0 : Option (Grid 12) := box12112_6_gram94_run0Rows.map Grid.ofRows
private theorem box12112_6_gram94_run0_eq : (box12112_6_gram88_right.bind (run row12112Orientation.signs 8 0x95829562926393628632653292712130)) = box12112_6_gram94_run0 := by decide +kernel

private theorem box12112_6_gram94_run : box12112_6_gram88_right.bind (run row12112Orientation.signs 8 0x95829562926393628632653292712130) = box12112_6_gram94_run0 :=
  box12112_6_gram94_run0_eq

private def box12112_6_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram94_run0 0 0 3 6 (-48525404059003) false).map Grid.toRows)
private def box12112_6_gram94_left : Option (Grid 12) := box12112_6_gram94_leftRows.map Grid.ofRows
private theorem box12112_6_gram94_left_eq : splitChild? row12112Orientation.signs box12112_6_gram94_run0 0 0 3 6 (-48525404059003) false = box12112_6_gram94_left := by decide +kernel

private def box12112_6_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram94_run0 0 0 3 6 (-48525404059003) true).map Grid.toRows)
private def box12112_6_gram94_right : Option (Grid 12) := box12112_6_gram94_rightRows.map Grid.ofRows
private theorem box12112_6_gram94_right_eq : splitChild? row12112Orientation.signs box12112_6_gram94_run0 0 0 3 6 (-48525404059003) true = box12112_6_gram94_right := by decide +kernel

private def box12112_6_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram94_left.bind (run row12112Orientation.signs 5 0x92868695928595638632))).map Grid.toRows)
private def box12112_6_gram95_run0 : Option (Grid 12) := box12112_6_gram95_run0Rows.map Grid.ofRows
private theorem box12112_6_gram95_run0_eq : (box12112_6_gram94_left.bind (run row12112Orientation.signs 5 0x92868695928595638632)) = box12112_6_gram95_run0 := by decide +kernel

private theorem box12112_6_gram95_run : box12112_6_gram94_left.bind (run row12112Orientation.signs 5 0x92868695928595638632) = box12112_6_gram95_run0 :=
  box12112_6_gram95_run0_eq

def box12112_6_gram95 : Tree 12 := .close 5 0x92868695928595638632
private theorem box12112_6_gram95_checked : box12112_6_gram95.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram94_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram95_run (by decide +kernel)

private def box12112_6_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram94_right.bind (run row12112Orientation.signs 7 0x8296928686959285956393626532))).map Grid.toRows)
private def box12112_6_gram96_run0 : Option (Grid 12) := box12112_6_gram96_run0Rows.map Grid.ofRows
private theorem box12112_6_gram96_run0_eq : (box12112_6_gram94_right.bind (run row12112Orientation.signs 7 0x8296928686959285956393626532)) = box12112_6_gram96_run0 := by decide +kernel

private theorem box12112_6_gram96_run : box12112_6_gram94_right.bind (run row12112Orientation.signs 7 0x8296928686959285956393626532) = box12112_6_gram96_run0 :=
  box12112_6_gram96_run0_eq

def box12112_6_gram96 : Tree 12 := .close 7 0x8296928686959285956393626532
private theorem box12112_6_gram96_checked : box12112_6_gram96.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram94_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram96_run (by decide +kernel)

def box12112_6_gram94 : Tree 12 := .split 8 0x95829562926393628632653292712130 3 6 (-48525404059003) box12112_6_gram95 box12112_6_gram96
private theorem box12112_6_gram94_checked : box12112_6_gram94.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram88_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram94_run box12112_6_gram94_left_eq box12112_6_gram94_right_eq box12112_6_gram95_checked box12112_6_gram96_checked

def box12112_6_gram88 : Tree 12 := .split 1 0x7283 2 3 (31993138287455) box12112_6_gram89 box12112_6_gram94
private theorem box12112_6_gram88_checked : box12112_6_gram88.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram87_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram88_run box12112_6_gram88_left_eq box12112_6_gram88_right_eq box12112_6_gram89_checked box12112_6_gram94_checked

private def box12112_6_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram87_right.bind (run row12112Orientation.signs 3 0xb17372838652))).map Grid.toRows)
private def box12112_6_gram97_run0 : Option (Grid 12) := box12112_6_gram97_run0Rows.map Grid.ofRows
private theorem box12112_6_gram97_run0_eq : (box12112_6_gram87_right.bind (run row12112Orientation.signs 3 0xb17372838652)) = box12112_6_gram97_run0 := by decide +kernel

private theorem box12112_6_gram97_run : box12112_6_gram87_right.bind (run row12112Orientation.signs 3 0xb17372838652) = box12112_6_gram97_run0 :=
  box12112_6_gram97_run0_eq

private def box12112_6_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram97_run0 0 0 2 3 (31993138287455) false).map Grid.toRows)
private def box12112_6_gram97_left : Option (Grid 12) := box12112_6_gram97_leftRows.map Grid.ofRows
private theorem box12112_6_gram97_left_eq : splitChild? row12112Orientation.signs box12112_6_gram97_run0 0 0 2 3 (31993138287455) false = box12112_6_gram97_left := by decide +kernel

private def box12112_6_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram97_run0 0 0 2 3 (31993138287455) true).map Grid.toRows)
private def box12112_6_gram97_right : Option (Grid 12) := box12112_6_gram97_rightRows.map Grid.ofRows
private theorem box12112_6_gram97_right_eq : splitChild? row12112Orientation.signs box12112_6_gram97_run0 0 0 2 3 (31993138287455) true = box12112_6_gram97_right := by decide +kernel

private def box12112_6_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram97_left.bind (run row12112Orientation.signs 26 0x2087829672969286927686b376b3b873b387b873b832b387b873b2639263b372b8329283b263b37293629286b276768372838632))).map Grid.toRows)
private def box12112_6_gram98_run0 : Option (Grid 12) := box12112_6_gram98_run0Rows.map Grid.ofRows
private theorem box12112_6_gram98_run0_eq : (box12112_6_gram97_left.bind (run row12112Orientation.signs 26 0x2087829672969286927686b376b3b873b387b873b832b387b873b2639263b372b8329283b263b37293629286b276768372838632)) = box12112_6_gram98_run0 := by decide +kernel

private theorem box12112_6_gram98_run : box12112_6_gram97_left.bind (run row12112Orientation.signs 26 0x2087829672969286927686b376b3b873b387b873b832b387b873b2639263b372b8329283b263b37293629286b276768372838632) = box12112_6_gram98_run0 :=
  box12112_6_gram98_run0_eq

def box12112_6_gram98 : Tree 12 := .close 26 0x2087829672969286927686b376b3b873b387b873b832b387b873b2639263b372b8329283b263b37293629286b276768372838632
private theorem box12112_6_gram98_checked : box12112_6_gram98.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram97_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram98_run (by decide +kernel)

private def box12112_6_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram97_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b372b263b372b27676837283863292712130))).map Grid.toRows)
private def box12112_6_gram99_run0 : Option (Grid 12) := box12112_6_gram99_run0Rows.map Grid.ofRows
private theorem box12112_6_gram99_run0_eq : (box12112_6_gram97_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b372b263b372b27676837283863292712130)) = box12112_6_gram99_run0 := by decide +kernel

private theorem box12112_6_gram99_run : box12112_6_gram97_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b372b263b372b27676837283863292712130) = box12112_6_gram99_run0 :=
  box12112_6_gram99_run0_eq

private def box12112_6_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram99_run0 0 0 3 6 (-48525404059003) false).map Grid.toRows)
private def box12112_6_gram99_left : Option (Grid 12) := box12112_6_gram99_leftRows.map Grid.ofRows
private theorem box12112_6_gram99_left_eq : splitChild? row12112Orientation.signs box12112_6_gram99_run0 0 0 3 6 (-48525404059003) false = box12112_6_gram99_left := by decide +kernel

private def box12112_6_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram99_run0 0 0 3 6 (-48525404059003) true).map Grid.toRows)
private def box12112_6_gram99_right : Option (Grid 12) := box12112_6_gram99_rightRows.map Grid.ofRows
private theorem box12112_6_gram99_right_eq : splitChild? row12112Orientation.signs box12112_6_gram99_run0 0 0 3 6 (-48525404059003) true = box12112_6_gram99_right := by decide +kernel

private def box12112_6_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram99_left.bind (run row12112Orientation.signs 8 0x986286328296927676b3926393628632))).map Grid.toRows)
private def box12112_6_gram100_run0 : Option (Grid 12) := box12112_6_gram100_run0Rows.map Grid.ofRows
private theorem box12112_6_gram100_run0_eq : (box12112_6_gram99_left.bind (run row12112Orientation.signs 8 0x986286328296927676b3926393628632)) = box12112_6_gram100_run0 := by decide +kernel

private theorem box12112_6_gram100_run : box12112_6_gram99_left.bind (run row12112Orientation.signs 8 0x986286328296927676b3926393628632) = box12112_6_gram100_run0 :=
  box12112_6_gram100_run0_eq

def box12112_6_gram100 : Tree 12 := .close 8 0x986286328296927676b3926393628632
private theorem box12112_6_gram100_checked : box12112_6_gram100.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram99_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram100_run (by decide +kernel)

private def box12112_6_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram99_right.bind (run row12112Orientation.signs 29 0xb194b983b873b372b962b321b194b983b873b263b3729172b9629362b132713292868673b2637263b37276b3b263b372b2639263b37293628632))).map Grid.toRows)
private def box12112_6_gram101_run0 : Option (Grid 12) := box12112_6_gram101_run0Rows.map Grid.ofRows
private theorem box12112_6_gram101_run0_eq : (box12112_6_gram99_right.bind (run row12112Orientation.signs 29 0xb194b983b873b372b962b321b194b983b873b263b3729172b9629362b132713292868673b2637263b37276b3b263b372b2639263b37293628632)) = box12112_6_gram101_run0 := by decide +kernel

private theorem box12112_6_gram101_run : box12112_6_gram99_right.bind (run row12112Orientation.signs 29 0xb194b983b873b372b962b321b194b983b873b263b3729172b9629362b132713292868673b2637263b37276b3b263b372b2639263b37293628632) = box12112_6_gram101_run0 :=
  box12112_6_gram101_run0_eq

def box12112_6_gram101 : Tree 12 := .close 29 0xb194b983b873b372b962b321b194b983b873b263b3729172b9629362b132713292868673b2637263b37276b3b263b372b2639263b37293628632
private theorem box12112_6_gram101_checked : box12112_6_gram101.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram99_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram101_run (by decide +kernel)

def box12112_6_gram99 : Tree 12 := .split 18 0xb263b372b263b372b263b372b263b372b263b372b263b372b27676837283863292712130 3 6 (-48525404059003) box12112_6_gram100 box12112_6_gram101
private theorem box12112_6_gram99_checked : box12112_6_gram99.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram97_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram99_run box12112_6_gram99_left_eq box12112_6_gram99_right_eq box12112_6_gram100_checked box12112_6_gram101_checked

def box12112_6_gram97 : Tree 12 := .split 3 0xb17372838652 2 3 (31993138287455) box12112_6_gram98 box12112_6_gram99
private theorem box12112_6_gram97_checked : box12112_6_gram97.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram87_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram97_run box12112_6_gram97_left_eq box12112_6_gram97_right_eq box12112_6_gram98_checked box12112_6_gram99_checked

def box12112_6_gram87 : Tree 12 := .split 2 0x72636532 2 8 (-134486167441727) box12112_6_gram88 box12112_6_gram97
private theorem box12112_6_gram87_checked : box12112_6_gram87.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram79_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram87_run box12112_6_gram87_left_eq box12112_6_gram87_right_eq box12112_6_gram88_checked box12112_6_gram97_checked

def box12112_6_gram79 : Tree 12 := .split 0 0x0 3 6 (-60601895148135) box12112_6_gram80 box12112_6_gram87
private theorem box12112_6_gram79_checked : box12112_6_gram79.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram78_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram79_run box12112_6_gram79_left_eq box12112_6_gram79_right_eq box12112_6_gram80_checked box12112_6_gram87_checked

private def box12112_6_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram78_right.bind (run row12112Orientation.signs 5 0x92719172728372632130))).map Grid.toRows)
private def box12112_6_gram102_run0 : Option (Grid 12) := box12112_6_gram102_run0Rows.map Grid.ofRows
private theorem box12112_6_gram102_run0_eq : (box12112_6_gram78_right.bind (run row12112Orientation.signs 5 0x92719172728372632130)) = box12112_6_gram102_run0 := by decide +kernel

private theorem box12112_6_gram102_run : box12112_6_gram78_right.bind (run row12112Orientation.signs 5 0x92719172728372632130) = box12112_6_gram102_run0 :=
  box12112_6_gram102_run0_eq

private def box12112_6_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram102_run0 0 0 3 6 (-60601895148135) false).map Grid.toRows)
private def box12112_6_gram102_left : Option (Grid 12) := box12112_6_gram102_leftRows.map Grid.ofRows
private theorem box12112_6_gram102_left_eq : splitChild? row12112Orientation.signs box12112_6_gram102_run0 0 0 3 6 (-60601895148135) false = box12112_6_gram102_left := by decide +kernel

private def box12112_6_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram102_run0 0 0 3 6 (-60601895148135) true).map Grid.toRows)
private def box12112_6_gram102_right : Option (Grid 12) := box12112_6_gram102_rightRows.map Grid.ofRows
private theorem box12112_6_gram102_right_eq : splitChild? row12112Orientation.signs box12112_6_gram102_run0 0 0 3 6 (-60601895148135) true = box12112_6_gram102_right := by decide +kernel

private def box12112_6_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram102_left.bind (run row12112Orientation.signs 17 0x98628652659882969285956286329271659882967283863282968673956286326532))).map Grid.toRows)
private def box12112_6_gram103_run0 : Option (Grid 12) := box12112_6_gram103_run0Rows.map Grid.ofRows
private theorem box12112_6_gram103_run0_eq : (box12112_6_gram102_left.bind (run row12112Orientation.signs 17 0x98628652659882969285956286329271659882967283863282968673956286326532)) = box12112_6_gram103_run0 := by decide +kernel

private theorem box12112_6_gram103_run : box12112_6_gram102_left.bind (run row12112Orientation.signs 17 0x98628652659882969285956286329271659882967283863282968673956286326532) = box12112_6_gram103_run0 :=
  box12112_6_gram103_run0_eq

def box12112_6_gram103 : Tree 12 := .close 17 0x98628652659882969285956286329271659882967283863282968673956286326532
private theorem box12112_6_gram103_checked : box12112_6_gram103.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram102_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram103_run (by decide +kernel)

private def box12112_6_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram102_right.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12112_6_gram104_run0 : Option (Grid 12) := box12112_6_gram104_run0Rows.map Grid.ofRows
private theorem box12112_6_gram104_run0_eq : (box12112_6_gram102_right.bind (run row12112Orientation.signs 1 0x8673)) = box12112_6_gram104_run0 := by decide +kernel

private theorem box12112_6_gram104_run : box12112_6_gram102_right.bind (run row12112Orientation.signs 1 0x8673) = box12112_6_gram104_run0 :=
  box12112_6_gram104_run0_eq

private def box12112_6_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram104_run0 0 0 2 8 (-134486167441727) false).map Grid.toRows)
private def box12112_6_gram104_left : Option (Grid 12) := box12112_6_gram104_leftRows.map Grid.ofRows
private theorem box12112_6_gram104_left_eq : splitChild? row12112Orientation.signs box12112_6_gram104_run0 0 0 2 8 (-134486167441727) false = box12112_6_gram104_left := by decide +kernel

private def box12112_6_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram104_run0 0 0 2 8 (-134486167441727) true).map Grid.toRows)
private def box12112_6_gram104_right : Option (Grid 12) := box12112_6_gram104_rightRows.map Grid.ofRows
private theorem box12112_6_gram104_right_eq : splitChild? row12112Orientation.signs box12112_6_gram104_run0 0 0 2 8 (-134486167441727) true = box12112_6_gram104_right := by decide +kernel

private def box12112_6_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram104_left.bind (run row12112Orientation.signs 6 0x829686329271829672838632))).map Grid.toRows)
private def box12112_6_gram105_run0 : Option (Grid 12) := box12112_6_gram105_run0Rows.map Grid.ofRows
private theorem box12112_6_gram105_run0_eq : (box12112_6_gram104_left.bind (run row12112Orientation.signs 6 0x829686329271829672838632)) = box12112_6_gram105_run0 := by decide +kernel

private theorem box12112_6_gram105_run : box12112_6_gram104_left.bind (run row12112Orientation.signs 6 0x829686329271829672838632) = box12112_6_gram105_run0 :=
  box12112_6_gram105_run0_eq

def box12112_6_gram105 : Tree 12 := .close 6 0x829686329271829672838632
private theorem box12112_6_gram105_checked : box12112_6_gram105.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram104_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram105_run (by decide +kernel)

private theorem box12112_6_gram106_run : box12112_6_gram104_right.bind (run row12112Orientation.signs 0 0x0) = box12112_6_gram104_right :=
  run_from_zero row12112Orientation.signs 0 box12112_6_gram104_right

private def box12112_6_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram104_right 0 0 2 3 (62322884549082) false).map Grid.toRows)
private def box12112_6_gram106_left : Option (Grid 12) := box12112_6_gram106_leftRows.map Grid.ofRows
private theorem box12112_6_gram106_left_eq : splitChild? row12112Orientation.signs box12112_6_gram104_right 0 0 2 3 (62322884549082) false = box12112_6_gram106_left := by decide +kernel

private def box12112_6_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram104_right 0 0 2 3 (62322884549082) true).map Grid.toRows)
private def box12112_6_gram106_right : Option (Grid 12) := box12112_6_gram106_rightRows.map Grid.ofRows
private theorem box12112_6_gram106_right_eq : splitChild? row12112Orientation.signs box12112_6_gram104_right 0 0 2 3 (62322884549082) true = box12112_6_gram106_right := by decide +kernel

private def box12112_6_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram106_left.bind (run row12112Orientation.signs 13 0x9562927190717132703290317283918393628632653281322130))).map Grid.toRows)
private def box12112_6_gram107_run0 : Option (Grid 12) := box12112_6_gram107_run0Rows.map Grid.ofRows
private theorem box12112_6_gram107_run0_eq : (box12112_6_gram106_left.bind (run row12112Orientation.signs 13 0x9562927190717132703290317283918393628632653281322130)) = box12112_6_gram107_run0 := by decide +kernel

private theorem box12112_6_gram107_run : box12112_6_gram106_left.bind (run row12112Orientation.signs 13 0x9562927190717132703290317283918393628632653281322130) = box12112_6_gram107_run0 :=
  box12112_6_gram107_run0_eq

private def box12112_6_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram107_run0 0 0 3 6 (-48525404059003) false).map Grid.toRows)
private def box12112_6_gram107_left : Option (Grid 12) := box12112_6_gram107_leftRows.map Grid.ofRows
private theorem box12112_6_gram107_left_eq : splitChild? row12112Orientation.signs box12112_6_gram107_run0 0 0 3 6 (-48525404059003) false = box12112_6_gram107_left := by decide +kernel

private def box12112_6_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram107_run0 0 0 3 6 (-48525404059003) true).map Grid.toRows)
private def box12112_6_gram107_right : Option (Grid 12) := box12112_6_gram107_rightRows.map Grid.ofRows
private theorem box12112_6_gram107_right_eq : splitChild? row12112Orientation.signs box12112_6_gram107_run0 0 0 3 6 (-48525404059003) true = box12112_6_gram107_right := by decide +kernel

private def box12112_6_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram107_left.bind (run row12112Orientation.signs 4 0x8296928595638632))).map Grid.toRows)
private def box12112_6_gram108_run0 : Option (Grid 12) := box12112_6_gram108_run0Rows.map Grid.ofRows
private theorem box12112_6_gram108_run0_eq : (box12112_6_gram107_left.bind (run row12112Orientation.signs 4 0x8296928595638632)) = box12112_6_gram108_run0 := by decide +kernel

private theorem box12112_6_gram108_run : box12112_6_gram107_left.bind (run row12112Orientation.signs 4 0x8296928595638632) = box12112_6_gram108_run0 :=
  box12112_6_gram108_run0_eq

def box12112_6_gram108 : Tree 12 := .close 4 0x8296928595638632
private theorem box12112_6_gram108_checked : box12112_6_gram108.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram107_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram108_run (by decide +kernel)

private def box12112_6_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram107_right.bind (run row12112Orientation.signs 14 0x82969286928595628652869065989285867390739563763265326032))).map Grid.toRows)
private def box12112_6_gram109_run0 : Option (Grid 12) := box12112_6_gram109_run0Rows.map Grid.ofRows
private theorem box12112_6_gram109_run0_eq : (box12112_6_gram107_right.bind (run row12112Orientation.signs 14 0x82969286928595628652869065989285867390739563763265326032)) = box12112_6_gram109_run0 := by decide +kernel

private theorem box12112_6_gram109_run : box12112_6_gram107_right.bind (run row12112Orientation.signs 14 0x82969286928595628652869065989285867390739563763265326032) = box12112_6_gram109_run0 :=
  box12112_6_gram109_run0_eq

def box12112_6_gram109 : Tree 12 := .close 14 0x82969286928595628652869065989285867390739563763265326032
private theorem box12112_6_gram109_checked : box12112_6_gram109.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram107_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram109_run (by decide +kernel)

def box12112_6_gram107 : Tree 12 := .split 13 0x9562927190717132703290317283918393628632653281322130 3 6 (-48525404059003) box12112_6_gram108 box12112_6_gram109
private theorem box12112_6_gram107_checked : box12112_6_gram107.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram106_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram107_run box12112_6_gram107_left_eq box12112_6_gram107_right_eq box12112_6_gram108_checked box12112_6_gram109_checked

private def box12112_6_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram106_right.bind (run row12112Orientation.signs 20 0x98656593958265829382956286529271659882969285728391839562936286326532813292712130))).map Grid.toRows)
private def box12112_6_gram110_run0 : Option (Grid 12) := box12112_6_gram110_run0Rows.map Grid.ofRows
private theorem box12112_6_gram110_run0_eq : (box12112_6_gram106_right.bind (run row12112Orientation.signs 20 0x98656593958265829382956286529271659882969285728391839562936286326532813292712130)) = box12112_6_gram110_run0 := by decide +kernel

private theorem box12112_6_gram110_run : box12112_6_gram106_right.bind (run row12112Orientation.signs 20 0x98656593958265829382956286529271659882969285728391839562936286326532813292712130) = box12112_6_gram110_run0 :=
  box12112_6_gram110_run0_eq

def box12112_6_gram110 : Tree 12 := .close 20 0x98656593958265829382956286529271659882969285728391839562936286326532813292712130
private theorem box12112_6_gram110_checked : box12112_6_gram110.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram106_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram110_run (by decide +kernel)

def box12112_6_gram106 : Tree 12 := .split 0 0x0 2 3 (62322884549082) box12112_6_gram107 box12112_6_gram110
private theorem box12112_6_gram106_checked : box12112_6_gram106.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram104_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram106_run box12112_6_gram106_left_eq box12112_6_gram106_right_eq box12112_6_gram107_checked box12112_6_gram110_checked

def box12112_6_gram104 : Tree 12 := .split 1 0x8673 2 8 (-134486167441727) box12112_6_gram105 box12112_6_gram106
private theorem box12112_6_gram104_checked : box12112_6_gram104.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram102_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram104_run box12112_6_gram104_left_eq box12112_6_gram104_right_eq box12112_6_gram105_checked box12112_6_gram106_checked

def box12112_6_gram102 : Tree 12 := .split 5 0x92719172728372632130 3 6 (-60601895148135) box12112_6_gram103 box12112_6_gram104
private theorem box12112_6_gram102_checked : box12112_6_gram102.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram78_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram102_run box12112_6_gram102_left_eq box12112_6_gram102_right_eq box12112_6_gram103_checked box12112_6_gram104_checked

def box12112_6_gram78 : Tree 12 := .split 0 0x0 2 3 (47158011418269) box12112_6_gram79 box12112_6_gram102
private theorem box12112_6_gram78_checked : box12112_6_gram78.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram58_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram78_run box12112_6_gram78_left_eq box12112_6_gram78_right_eq box12112_6_gram79_checked box12112_6_gram102_checked

def box12112_6_gram58 : Tree 12 := .split 0 0x0 2 8 (-158017747898744) box12112_6_gram59 box12112_6_gram78
theorem box12112_6_gram58_checked : box12112_6_gram58.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram57_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram58_run box12112_6_gram58_left_eq box12112_6_gram58_right_eq box12112_6_gram59_checked box12112_6_gram78_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
