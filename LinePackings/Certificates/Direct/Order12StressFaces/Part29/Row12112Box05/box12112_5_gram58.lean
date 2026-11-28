module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box05.Bounds

/-! # Gram checks for row 12112 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_5_gram58_run : box12112_5_gram57_left.bind (run row12112Orientation.signs 0 0x0) = box12112_5_gram57_left :=
  run_from_zero row12112Orientation.signs 0 box12112_5_gram57_left

private def box12112_5_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram57_left 0 0 2 8 (-157744806918971) false).map Grid.toRows)
private def box12112_5_gram58_left : Option (Grid 12) := box12112_5_gram58_leftRows.map Grid.ofRows
private theorem box12112_5_gram58_left_eq : splitChild? row12112Orientation.signs box12112_5_gram57_left 0 0 2 8 (-157744806918971) false = box12112_5_gram58_left := by decide +kernel

private def box12112_5_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram57_left 0 0 2 8 (-157744806918971) true).map Grid.toRows)
private def box12112_5_gram58_right : Option (Grid 12) := box12112_5_gram58_rightRows.map Grid.ofRows
private theorem box12112_5_gram58_right_eq : splitChild? row12112Orientation.signs box12112_5_gram57_left 0 0 2 8 (-157744806918971) true = box12112_5_gram58_right := by decide +kernel

private theorem box12112_5_gram59_run : box12112_5_gram58_left.bind (run row12112Orientation.signs 0 0x0) = box12112_5_gram58_left :=
  run_from_zero row12112Orientation.signs 0 box12112_5_gram58_left

private def box12112_5_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram58_left 0 0 2 3 (46871255693952) false).map Grid.toRows)
private def box12112_5_gram59_left : Option (Grid 12) := box12112_5_gram59_leftRows.map Grid.ofRows
private theorem box12112_5_gram59_left_eq : splitChild? row12112Orientation.signs box12112_5_gram58_left 0 0 2 3 (46871255693952) false = box12112_5_gram59_left := by decide +kernel

private def box12112_5_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram58_left 0 0 2 3 (46871255693952) true).map Grid.toRows)
private def box12112_5_gram59_right : Option (Grid 12) := box12112_5_gram59_rightRows.map Grid.ofRows
private theorem box12112_5_gram59_right_eq : splitChild? row12112Orientation.signs box12112_5_gram58_left 0 0 2 3 (46871255693952) true = box12112_5_gram59_right := by decide +kernel

private def box12112_5_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram59_left.bind (run row12112Orientation.signs 3 0x728386326032))).map Grid.toRows)
private def box12112_5_gram60_run0 : Option (Grid 12) := box12112_5_gram60_run0Rows.map Grid.ofRows
private theorem box12112_5_gram60_run0_eq : (box12112_5_gram59_left.bind (run row12112Orientation.signs 3 0x728386326032)) = box12112_5_gram60_run0 := by decide +kernel

private theorem box12112_5_gram60_run : box12112_5_gram59_left.bind (run row12112Orientation.signs 3 0x728386326032) = box12112_5_gram60_run0 :=
  box12112_5_gram60_run0_eq

private def box12112_5_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram60_run0 0 0 3 6 (-61084450010565) false).map Grid.toRows)
private def box12112_5_gram60_left : Option (Grid 12) := box12112_5_gram60_leftRows.map Grid.ofRows
private theorem box12112_5_gram60_left_eq : splitChild? row12112Orientation.signs box12112_5_gram60_run0 0 0 3 6 (-61084450010565) false = box12112_5_gram60_left := by decide +kernel

private def box12112_5_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram60_run0 0 0 3 6 (-61084450010565) true).map Grid.toRows)
private def box12112_5_gram60_right : Option (Grid 12) := box12112_5_gram60_rightRows.map Grid.ofRows
private theorem box12112_5_gram60_right_eq : splitChild? row12112Orientation.signs box12112_5_gram60_run0 0 0 3 6 (-61084450010565) true = box12112_5_gram60_right := by decide +kernel

private def box12112_5_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram60_left.bind (run row12112Orientation.signs 3 0x867372638632))).map Grid.toRows)
private def box12112_5_gram61_run0 : Option (Grid 12) := box12112_5_gram61_run0Rows.map Grid.ofRows
private theorem box12112_5_gram61_run0_eq : (box12112_5_gram60_left.bind (run row12112Orientation.signs 3 0x867372638632)) = box12112_5_gram61_run0 := by decide +kernel

private theorem box12112_5_gram61_run : box12112_5_gram60_left.bind (run row12112Orientation.signs 3 0x867372638632) = box12112_5_gram61_run0 :=
  box12112_5_gram61_run0_eq

private def box12112_5_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram61_run0 0 0 2 8 (-181320498889142) false).map Grid.toRows)
private def box12112_5_gram61_left : Option (Grid 12) := box12112_5_gram61_leftRows.map Grid.ofRows
private theorem box12112_5_gram61_left_eq : splitChild? row12112Orientation.signs box12112_5_gram61_run0 0 0 2 8 (-181320498889142) false = box12112_5_gram61_left := by decide +kernel

private def box12112_5_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram61_run0 0 0 2 8 (-181320498889142) true).map Grid.toRows)
private def box12112_5_gram61_right : Option (Grid 12) := box12112_5_gram61_rightRows.map Grid.ofRows
private theorem box12112_5_gram61_right_eq : splitChild? row12112Orientation.signs box12112_5_gram61_run0 0 0 2 8 (-181320498889142) true = box12112_5_gram61_right := by decide +kernel

private def box12112_5_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram61_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_5_gram62_run0 : Option (Grid 12) := box12112_5_gram62_run0Rows.map Grid.ofRows
private theorem box12112_5_gram62_run0_eq : (box12112_5_gram61_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_5_gram62_run0 := by decide +kernel

private theorem box12112_5_gram62_run : box12112_5_gram61_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_5_gram62_run0 :=
  box12112_5_gram62_run0_eq

def box12112_5_gram62 : Tree 12 := .close 1 0x8120
private theorem box12112_5_gram62_checked : box12112_5_gram62.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram61_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram62_run (by decide +kernel)

private def box12112_5_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram61_right.bind (run row12112Orientation.signs 1 0x9286))).map Grid.toRows)
private def box12112_5_gram63_run0 : Option (Grid 12) := box12112_5_gram63_run0Rows.map Grid.ofRows
private theorem box12112_5_gram63_run0_eq : (box12112_5_gram61_right.bind (run row12112Orientation.signs 1 0x9286)) = box12112_5_gram63_run0 := by decide +kernel

private theorem box12112_5_gram63_run : box12112_5_gram61_right.bind (run row12112Orientation.signs 1 0x9286) = box12112_5_gram63_run0 :=
  box12112_5_gram63_run0_eq

private def box12112_5_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram63_run0 0 0 2 3 (31580955395950) false).map Grid.toRows)
private def box12112_5_gram63_left : Option (Grid 12) := box12112_5_gram63_leftRows.map Grid.ofRows
private theorem box12112_5_gram63_left_eq : splitChild? row12112Orientation.signs box12112_5_gram63_run0 0 0 2 3 (31580955395950) false = box12112_5_gram63_left := by decide +kernel

private def box12112_5_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram63_run0 0 0 2 3 (31580955395950) true).map Grid.toRows)
private def box12112_5_gram63_right : Option (Grid 12) := box12112_5_gram63_rightRows.map Grid.ofRows
private theorem box12112_5_gram63_right_eq : splitChild? row12112Orientation.signs box12112_5_gram63_run0 0 0 2 3 (31580955395950) true = box12112_5_gram63_right := by decide +kernel

private def box12112_5_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram63_left.bind (run row12112Orientation.signs 9 0x928686959285956395829362653292712130))).map Grid.toRows)
private def box12112_5_gram64_run0 : Option (Grid 12) := box12112_5_gram64_run0Rows.map Grid.ofRows
private theorem box12112_5_gram64_run0_eq : (box12112_5_gram63_left.bind (run row12112Orientation.signs 9 0x928686959285956395829362653292712130)) = box12112_5_gram64_run0 := by decide +kernel

private theorem box12112_5_gram64_run : box12112_5_gram63_left.bind (run row12112Orientation.signs 9 0x928686959285956395829362653292712130) = box12112_5_gram64_run0 :=
  box12112_5_gram64_run0_eq

def box12112_5_gram64 : Tree 12 := .close 9 0x928686959285956395829362653292712130
private theorem box12112_5_gram64_checked : box12112_5_gram64.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram63_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram64_run (by decide +kernel)

private def box12112_5_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram63_right.bind (run row12112Orientation.signs 8 0x92859563958295629362653292712130))).map Grid.toRows)
private def box12112_5_gram65_run0 : Option (Grid 12) := box12112_5_gram65_run0Rows.map Grid.ofRows
private theorem box12112_5_gram65_run0_eq : (box12112_5_gram63_right.bind (run row12112Orientation.signs 8 0x92859563958295629362653292712130)) = box12112_5_gram65_run0 := by decide +kernel

private theorem box12112_5_gram65_run : box12112_5_gram63_right.bind (run row12112Orientation.signs 8 0x92859563958295629362653292712130) = box12112_5_gram65_run0 :=
  box12112_5_gram65_run0_eq

def box12112_5_gram65 : Tree 12 := .close 8 0x92859563958295629362653292712130
private theorem box12112_5_gram65_checked : box12112_5_gram65.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram63_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram65_run (by decide +kernel)

def box12112_5_gram63 : Tree 12 := .split 1 0x9286 2 3 (31580955395950) box12112_5_gram64 box12112_5_gram65
private theorem box12112_5_gram63_checked : box12112_5_gram63.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram61_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram63_run box12112_5_gram63_left_eq box12112_5_gram63_right_eq box12112_5_gram64_checked box12112_5_gram65_checked

def box12112_5_gram61 : Tree 12 := .split 3 0x867372638632 2 8 (-181320498889142) box12112_5_gram62 box12112_5_gram63
private theorem box12112_5_gram61_checked : box12112_5_gram61.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram60_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram61_run box12112_5_gram61_left_eq box12112_5_gram61_right_eq box12112_5_gram62_checked box12112_5_gram63_checked

private def box12112_5_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram60_right.bind (run row12112Orientation.signs 6 0x756376838673726365326130))).map Grid.toRows)
private def box12112_5_gram66_run0 : Option (Grid 12) := box12112_5_gram66_run0Rows.map Grid.ofRows
private theorem box12112_5_gram66_run0_eq : (box12112_5_gram60_right.bind (run row12112Orientation.signs 6 0x756376838673726365326130)) = box12112_5_gram66_run0 := by decide +kernel

private theorem box12112_5_gram66_run : box12112_5_gram60_right.bind (run row12112Orientation.signs 6 0x756376838673726365326130) = box12112_5_gram66_run0 :=
  box12112_5_gram66_run0_eq

private def box12112_5_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram66_run0 0 0 2 8 (-181320498889142) false).map Grid.toRows)
private def box12112_5_gram66_left : Option (Grid 12) := box12112_5_gram66_leftRows.map Grid.ofRows
private theorem box12112_5_gram66_left_eq : splitChild? row12112Orientation.signs box12112_5_gram66_run0 0 0 2 8 (-181320498889142) false = box12112_5_gram66_left := by decide +kernel

private def box12112_5_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram66_run0 0 0 2 8 (-181320498889142) true).map Grid.toRows)
private def box12112_5_gram66_right : Option (Grid 12) := box12112_5_gram66_rightRows.map Grid.ofRows
private theorem box12112_5_gram66_right_eq : splitChild? row12112Orientation.signs box12112_5_gram66_run0 0 0 2 8 (-181320498889142) true = box12112_5_gram66_right := by decide +kernel

private def box12112_5_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram66_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_5_gram67_run0 : Option (Grid 12) := box12112_5_gram67_run0Rows.map Grid.ofRows
private theorem box12112_5_gram67_run0_eq : (box12112_5_gram66_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_5_gram67_run0 := by decide +kernel

private theorem box12112_5_gram67_run : box12112_5_gram66_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_5_gram67_run0 :=
  box12112_5_gram67_run0_eq

def box12112_5_gram67 : Tree 12 := .close 1 0x8120
private theorem box12112_5_gram67_checked : box12112_5_gram67.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram66_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram67_run (by decide +kernel)

private theorem box12112_5_gram68_run : box12112_5_gram66_right.bind (run row12112Orientation.signs 0 0x0) = box12112_5_gram66_right :=
  run_from_zero row12112Orientation.signs 0 box12112_5_gram66_right

private def box12112_5_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram66_right 0 0 2 3 (31580955395950) false).map Grid.toRows)
private def box12112_5_gram68_left : Option (Grid 12) := box12112_5_gram68_leftRows.map Grid.ofRows
private theorem box12112_5_gram68_left_eq : splitChild? row12112Orientation.signs box12112_5_gram66_right 0 0 2 3 (31580955395950) false = box12112_5_gram68_left := by decide +kernel

private def box12112_5_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram66_right 0 0 2 3 (31580955395950) true).map Grid.toRows)
private def box12112_5_gram68_right : Option (Grid 12) := box12112_5_gram68_rightRows.map Grid.ofRows
private theorem box12112_5_gram68_right_eq : splitChild? row12112Orientation.signs box12112_5_gram66_right 0 0 2 3 (31580955395950) true = box12112_5_gram68_right := by decide +kernel

private def box12112_5_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram68_left.bind (run row12112Orientation.signs 6 0x958272858632753292712130))).map Grid.toRows)
private def box12112_5_gram69_run0 : Option (Grid 12) := box12112_5_gram69_run0Rows.map Grid.ofRows
private theorem box12112_5_gram69_run0_eq : (box12112_5_gram68_left.bind (run row12112Orientation.signs 6 0x958272858632753292712130)) = box12112_5_gram69_run0 := by decide +kernel

private theorem box12112_5_gram69_run : box12112_5_gram68_left.bind (run row12112Orientation.signs 6 0x958272858632753292712130) = box12112_5_gram69_run0 :=
  box12112_5_gram69_run0_eq

private def box12112_5_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram69_run0 0 0 3 6 (-48994420880116) false).map Grid.toRows)
private def box12112_5_gram69_left : Option (Grid 12) := box12112_5_gram69_leftRows.map Grid.ofRows
private theorem box12112_5_gram69_left_eq : splitChild? row12112Orientation.signs box12112_5_gram69_run0 0 0 3 6 (-48994420880116) false = box12112_5_gram69_left := by decide +kernel

private def box12112_5_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram69_run0 0 0 3 6 (-48994420880116) true).map Grid.toRows)
private def box12112_5_gram69_right : Option (Grid 12) := box12112_5_gram69_rightRows.map Grid.ofRows
private theorem box12112_5_gram69_right_eq : splitChild? row12112Orientation.signs box12112_5_gram69_run0 0 0 3 6 (-48994420880116) true = box12112_5_gram69_right := by decide +kernel

private def box12112_5_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram69_left.bind (run row12112Orientation.signs 5 0x92868695928595636532))).map Grid.toRows)
private def box12112_5_gram70_run0 : Option (Grid 12) := box12112_5_gram70_run0Rows.map Grid.ofRows
private theorem box12112_5_gram70_run0_eq : (box12112_5_gram69_left.bind (run row12112Orientation.signs 5 0x92868695928595636532)) = box12112_5_gram70_run0 := by decide +kernel

private theorem box12112_5_gram70_run : box12112_5_gram69_left.bind (run row12112Orientation.signs 5 0x92868695928595636532) = box12112_5_gram70_run0 :=
  box12112_5_gram70_run0_eq

def box12112_5_gram70 : Tree 12 := .close 5 0x92868695928595636532
private theorem box12112_5_gram70_checked : box12112_5_gram70.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram69_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram70_run (by decide +kernel)

private def box12112_5_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram69_right.bind (run row12112Orientation.signs 2 0x65326132))).map Grid.toRows)
private def box12112_5_gram71_run0 : Option (Grid 12) := box12112_5_gram71_run0Rows.map Grid.ofRows
private theorem box12112_5_gram71_run0_eq : (box12112_5_gram69_right.bind (run row12112Orientation.signs 2 0x65326132)) = box12112_5_gram71_run0 := by decide +kernel

private theorem box12112_5_gram71_run : box12112_5_gram69_right.bind (run row12112Orientation.signs 2 0x65326132) = box12112_5_gram71_run0 :=
  box12112_5_gram71_run0_eq

private def box12112_5_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram71_run0 0 0 2 8 (-169532652904057) false).map Grid.toRows)
private def box12112_5_gram71_left : Option (Grid 12) := box12112_5_gram71_leftRows.map Grid.ofRows
private theorem box12112_5_gram71_left_eq : splitChild? row12112Orientation.signs box12112_5_gram71_run0 0 0 2 8 (-169532652904057) false = box12112_5_gram71_left := by decide +kernel

private def box12112_5_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram71_run0 0 0 2 8 (-169532652904057) true).map Grid.toRows)
private def box12112_5_gram71_right : Option (Grid 12) := box12112_5_gram71_rightRows.map Grid.ofRows
private theorem box12112_5_gram71_right_eq : splitChild? row12112Orientation.signs box12112_5_gram71_run0 0 0 2 8 (-169532652904057) true = box12112_5_gram71_right := by decide +kernel

private def box12112_5_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram71_left.bind (run row12112Orientation.signs 22 0x6321213061973296928686939783713292719176728593659582917275327132927192867683728386528632))).map Grid.toRows)
private def box12112_5_gram72_run0 : Option (Grid 12) := box12112_5_gram72_run0Rows.map Grid.ofRows
private theorem box12112_5_gram72_run0_eq : (box12112_5_gram71_left.bind (run row12112Orientation.signs 22 0x6321213061973296928686939783713292719176728593659582917275327132927192867683728386528632)) = box12112_5_gram72_run0 := by decide +kernel

private theorem box12112_5_gram72_run : box12112_5_gram71_left.bind (run row12112Orientation.signs 22 0x6321213061973296928686939783713292719176728593659582917275327132927192867683728386528632) = box12112_5_gram72_run0 :=
  box12112_5_gram72_run0_eq

def box12112_5_gram72 : Tree 12 := .close 22 0x6321213061973296928686939783713292719176728593659582917275327132927192867683728386528632
private theorem box12112_5_gram72_checked : box12112_5_gram72.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram71_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram72_run (by decide +kernel)

private def box12112_5_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram71_right.bind (run row12112Orientation.signs 9 0x917271327285753272857532928672858652))).map Grid.toRows)
private def box12112_5_gram73_run0 : Option (Grid 12) := box12112_5_gram73_run0Rows.map Grid.ofRows
private theorem box12112_5_gram73_run0_eq : (box12112_5_gram71_right.bind (run row12112Orientation.signs 9 0x917271327285753272857532928672858652)) = box12112_5_gram73_run0 := by decide +kernel

private theorem box12112_5_gram73_run : box12112_5_gram71_right.bind (run row12112Orientation.signs 9 0x917271327285753272857532928672858652) = box12112_5_gram73_run0 :=
  box12112_5_gram73_run0_eq

private def box12112_5_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram73_run0 0 0 2 3 (23935805246949) false).map Grid.toRows)
private def box12112_5_gram73_left : Option (Grid 12) := box12112_5_gram73_leftRows.map Grid.ofRows
private theorem box12112_5_gram73_left_eq : splitChild? row12112Orientation.signs box12112_5_gram73_run0 0 0 2 3 (23935805246949) false = box12112_5_gram73_left := by decide +kernel

private def box12112_5_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram73_run0 0 0 2 3 (23935805246949) true).map Grid.toRows)
private def box12112_5_gram73_right : Option (Grid 12) := box12112_5_gram73_rightRows.map Grid.ofRows
private theorem box12112_5_gram73_right_eq : splitChild? row12112Orientation.signs box12112_5_gram73_run0 0 0 2 3 (23935805246949) true = box12112_5_gram73_right := by decide +kernel

private def box12112_5_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram73_left.bind (run row12112Orientation.signs 8 0x92769285768372839563936286326532))).map Grid.toRows)
private def box12112_5_gram74_run0 : Option (Grid 12) := box12112_5_gram74_run0Rows.map Grid.ofRows
private theorem box12112_5_gram74_run0_eq : (box12112_5_gram73_left.bind (run row12112Orientation.signs 8 0x92769285768372839563936286326532)) = box12112_5_gram74_run0 := by decide +kernel

private theorem box12112_5_gram74_run : box12112_5_gram73_left.bind (run row12112Orientation.signs 8 0x92769285768372839563936286326532) = box12112_5_gram74_run0 :=
  box12112_5_gram74_run0_eq

def box12112_5_gram74 : Tree 12 := .close 8 0x92769285768372839563936286326532
private theorem box12112_5_gram74_checked : box12112_5_gram74.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram73_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram74_run (by decide +kernel)

private def box12112_5_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram73_right.bind (run row12112Orientation.signs 8 0x92859283956395629362653292712130))).map Grid.toRows)
private def box12112_5_gram75_run0 : Option (Grid 12) := box12112_5_gram75_run0Rows.map Grid.ofRows
private theorem box12112_5_gram75_run0_eq : (box12112_5_gram73_right.bind (run row12112Orientation.signs 8 0x92859283956395629362653292712130)) = box12112_5_gram75_run0 := by decide +kernel

private theorem box12112_5_gram75_run : box12112_5_gram73_right.bind (run row12112Orientation.signs 8 0x92859283956395629362653292712130) = box12112_5_gram75_run0 :=
  box12112_5_gram75_run0_eq

def box12112_5_gram75 : Tree 12 := .close 8 0x92859283956395629362653292712130
private theorem box12112_5_gram75_checked : box12112_5_gram75.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram73_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram75_run (by decide +kernel)

def box12112_5_gram73 : Tree 12 := .split 9 0x917271327285753272857532928672858652 2 3 (23935805246949) box12112_5_gram74 box12112_5_gram75
private theorem box12112_5_gram73_checked : box12112_5_gram73.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram71_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram73_run box12112_5_gram73_left_eq box12112_5_gram73_right_eq box12112_5_gram74_checked box12112_5_gram75_checked

def box12112_5_gram71 : Tree 12 := .split 2 0x65326132 2 8 (-169532652904057) box12112_5_gram72 box12112_5_gram73
private theorem box12112_5_gram71_checked : box12112_5_gram71.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram69_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram71_run box12112_5_gram71_left_eq box12112_5_gram71_right_eq box12112_5_gram72_checked box12112_5_gram73_checked

def box12112_5_gram69 : Tree 12 := .split 6 0x958272858632753292712130 3 6 (-48994420880116) box12112_5_gram70 box12112_5_gram71
private theorem box12112_5_gram69_checked : box12112_5_gram69.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram68_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram69_run box12112_5_gram69_left_eq box12112_5_gram69_right_eq box12112_5_gram70_checked box12112_5_gram71_checked

private def box12112_5_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram68_right.bind (run row12112Orientation.signs 7 0x8296928692639362863292712130))).map Grid.toRows)
private def box12112_5_gram76_run0 : Option (Grid 12) := box12112_5_gram76_run0Rows.map Grid.ofRows
private theorem box12112_5_gram76_run0_eq : (box12112_5_gram68_right.bind (run row12112Orientation.signs 7 0x8296928692639362863292712130)) = box12112_5_gram76_run0 := by decide +kernel

private theorem box12112_5_gram76_run : box12112_5_gram68_right.bind (run row12112Orientation.signs 7 0x8296928692639362863292712130) = box12112_5_gram76_run0 :=
  box12112_5_gram76_run0_eq

def box12112_5_gram76 : Tree 12 := .close 7 0x8296928692639362863292712130
private theorem box12112_5_gram76_checked : box12112_5_gram76.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram68_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram76_run (by decide +kernel)

def box12112_5_gram68 : Tree 12 := .split 0 0x0 2 3 (31580955395950) box12112_5_gram69 box12112_5_gram76
private theorem box12112_5_gram68_checked : box12112_5_gram68.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram66_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram68_run box12112_5_gram68_left_eq box12112_5_gram68_right_eq box12112_5_gram69_checked box12112_5_gram76_checked

def box12112_5_gram66 : Tree 12 := .split 6 0x756376838673726365326130 2 8 (-181320498889142) box12112_5_gram67 box12112_5_gram68
private theorem box12112_5_gram66_checked : box12112_5_gram66.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram60_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram66_run box12112_5_gram66_left_eq box12112_5_gram66_right_eq box12112_5_gram67_checked box12112_5_gram68_checked

def box12112_5_gram60 : Tree 12 := .split 3 0x728386326032 3 6 (-61084450010565) box12112_5_gram61 box12112_5_gram66
private theorem box12112_5_gram60_checked : box12112_5_gram60.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram59_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram60_run box12112_5_gram60_left_eq box12112_5_gram60_right_eq box12112_5_gram61_checked box12112_5_gram66_checked

private def box12112_5_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram59_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_5_gram77_run0 : Option (Grid 12) := box12112_5_gram77_run0Rows.map Grid.ofRows
private theorem box12112_5_gram77_run0_eq : (box12112_5_gram59_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_5_gram77_run0 := by decide +kernel

private theorem box12112_5_gram77_run : box12112_5_gram59_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_5_gram77_run0 :=
  box12112_5_gram77_run0_eq

def box12112_5_gram77 : Tree 12 := .close 1 0x8032
private theorem box12112_5_gram77_checked : box12112_5_gram77.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram59_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram77_run (by decide +kernel)

def box12112_5_gram59 : Tree 12 := .split 0 0x0 2 3 (46871255693952) box12112_5_gram60 box12112_5_gram77
private theorem box12112_5_gram59_checked : box12112_5_gram59.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram58_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram59_run box12112_5_gram59_left_eq box12112_5_gram59_right_eq box12112_5_gram60_checked box12112_5_gram77_checked

private theorem box12112_5_gram78_run : box12112_5_gram58_right.bind (run row12112Orientation.signs 0 0x0) = box12112_5_gram58_right :=
  run_from_zero row12112Orientation.signs 0 box12112_5_gram58_right

private def box12112_5_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram58_right 0 0 2 3 (46871255693952) false).map Grid.toRows)
private def box12112_5_gram78_left : Option (Grid 12) := box12112_5_gram78_leftRows.map Grid.ofRows
private theorem box12112_5_gram78_left_eq : splitChild? row12112Orientation.signs box12112_5_gram58_right 0 0 2 3 (46871255693952) false = box12112_5_gram78_left := by decide +kernel

private def box12112_5_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram58_right 0 0 2 3 (46871255693952) true).map Grid.toRows)
private def box12112_5_gram78_right : Option (Grid 12) := box12112_5_gram78_rightRows.map Grid.ofRows
private theorem box12112_5_gram78_right_eq : splitChild? row12112Orientation.signs box12112_5_gram58_right 0 0 2 3 (46871255693952) true = box12112_5_gram78_right := by decide +kernel

private def box12112_5_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram78_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_5_gram79_run0 : Option (Grid 12) := box12112_5_gram79_run0Rows.map Grid.ofRows
private theorem box12112_5_gram79_run0_eq : (box12112_5_gram78_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_5_gram79_run0 := by decide +kernel

private theorem box12112_5_gram79_run : box12112_5_gram78_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_5_gram79_run0 :=
  box12112_5_gram79_run0_eq

private def box12112_5_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram79_run0 0 0 3 6 (-61084450010565) false).map Grid.toRows)
private def box12112_5_gram79_left : Option (Grid 12) := box12112_5_gram79_leftRows.map Grid.ofRows
private theorem box12112_5_gram79_left_eq : splitChild? row12112Orientation.signs box12112_5_gram79_run0 0 0 3 6 (-61084450010565) false = box12112_5_gram79_left := by decide +kernel

private def box12112_5_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram79_run0 0 0 3 6 (-61084450010565) true).map Grid.toRows)
private def box12112_5_gram79_right : Option (Grid 12) := box12112_5_gram79_rightRows.map Grid.ofRows
private theorem box12112_5_gram79_right_eq : splitChild? row12112Orientation.signs box12112_5_gram79_run0 0 0 3 6 (-61084450010565) true = box12112_5_gram79_right := by decide +kernel

private def box12112_5_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram79_left.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_5_gram80_run0 : Option (Grid 12) := box12112_5_gram80_run0Rows.map Grid.ofRows
private theorem box12112_5_gram80_run0_eq : (box12112_5_gram79_left.bind (run row12112Orientation.signs 1 0x7263)) = box12112_5_gram80_run0 := by decide +kernel

private theorem box12112_5_gram80_run : box12112_5_gram79_left.bind (run row12112Orientation.signs 1 0x7263) = box12112_5_gram80_run0 :=
  box12112_5_gram80_run0_eq

private def box12112_5_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram80_run0 0 0 2 8 (-134169114948801) false).map Grid.toRows)
private def box12112_5_gram80_left : Option (Grid 12) := box12112_5_gram80_leftRows.map Grid.ofRows
private theorem box12112_5_gram80_left_eq : splitChild? row12112Orientation.signs box12112_5_gram80_run0 0 0 2 8 (-134169114948801) false = box12112_5_gram80_left := by decide +kernel

private def box12112_5_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram80_run0 0 0 2 8 (-134169114948801) true).map Grid.toRows)
private def box12112_5_gram80_right : Option (Grid 12) := box12112_5_gram80_rightRows.map Grid.ofRows
private theorem box12112_5_gram80_right_eq : splitChild? row12112Orientation.signs box12112_5_gram80_run0 0 0 2 8 (-134169114948801) true = box12112_5_gram80_right := by decide +kernel

private def box12112_5_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram80_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_5_gram81_run0 : Option (Grid 12) := box12112_5_gram81_run0Rows.map Grid.ofRows
private theorem box12112_5_gram81_run0_eq : (box12112_5_gram80_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_5_gram81_run0 := by decide +kernel

private theorem box12112_5_gram81_run : box12112_5_gram80_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_5_gram81_run0 :=
  box12112_5_gram81_run0_eq

private def box12112_5_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram81_run0 0 0 2 3 (31580955395950) false).map Grid.toRows)
private def box12112_5_gram81_left : Option (Grid 12) := box12112_5_gram81_leftRows.map Grid.ofRows
private theorem box12112_5_gram81_left_eq : splitChild? row12112Orientation.signs box12112_5_gram81_run0 0 0 2 3 (31580955395950) false = box12112_5_gram81_left := by decide +kernel

private def box12112_5_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram81_run0 0 0 2 3 (31580955395950) true).map Grid.toRows)
private def box12112_5_gram81_right : Option (Grid 12) := box12112_5_gram81_rightRows.map Grid.ofRows
private theorem box12112_5_gram81_right_eq : splitChild? row12112Orientation.signs box12112_5_gram81_run0 0 0 2 3 (31580955395950) true = box12112_5_gram81_right := by decide +kernel

private def box12112_5_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram81_left.bind (run row12112Orientation.signs 9 0x829692859563958293628652653292712130))).map Grid.toRows)
private def box12112_5_gram82_run0 : Option (Grid 12) := box12112_5_gram82_run0Rows.map Grid.ofRows
private theorem box12112_5_gram82_run0_eq : (box12112_5_gram81_left.bind (run row12112Orientation.signs 9 0x829692859563958293628652653292712130)) = box12112_5_gram82_run0 := by decide +kernel

private theorem box12112_5_gram82_run : box12112_5_gram81_left.bind (run row12112Orientation.signs 9 0x829692859563958293628652653292712130) = box12112_5_gram82_run0 :=
  box12112_5_gram82_run0_eq

def box12112_5_gram82 : Tree 12 := .close 9 0x829692859563958293628652653292712130
private theorem box12112_5_gram82_checked : box12112_5_gram82.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram81_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram82_run (by decide +kernel)

private def box12112_5_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram81_right.bind (run row12112Orientation.signs 10 0x9286869592859563958295628632653292712130))).map Grid.toRows)
private def box12112_5_gram83_run0 : Option (Grid 12) := box12112_5_gram83_run0Rows.map Grid.ofRows
private theorem box12112_5_gram83_run0_eq : (box12112_5_gram81_right.bind (run row12112Orientation.signs 10 0x9286869592859563958295628632653292712130)) = box12112_5_gram83_run0 := by decide +kernel

private theorem box12112_5_gram83_run : box12112_5_gram81_right.bind (run row12112Orientation.signs 10 0x9286869592859563958295628632653292712130) = box12112_5_gram83_run0 :=
  box12112_5_gram83_run0_eq

def box12112_5_gram83 : Tree 12 := .close 10 0x9286869592859563958295628632653292712130
private theorem box12112_5_gram83_checked : box12112_5_gram83.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram81_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram83_run (by decide +kernel)

def box12112_5_gram81 : Tree 12 := .split 1 0x7283 2 3 (31580955395950) box12112_5_gram82 box12112_5_gram83
private theorem box12112_5_gram81_checked : box12112_5_gram81.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram80_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram81_run box12112_5_gram81_left_eq box12112_5_gram81_right_eq box12112_5_gram82_checked box12112_5_gram83_checked

private def box12112_5_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram80_right.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_5_gram84_run0 : Option (Grid 12) := box12112_5_gram84_run0Rows.map Grid.ofRows
private theorem box12112_5_gram84_run0_eq : (box12112_5_gram80_right.bind (run row12112Orientation.signs 1 0x7283)) = box12112_5_gram84_run0 := by decide +kernel

private theorem box12112_5_gram84_run : box12112_5_gram80_right.bind (run row12112Orientation.signs 1 0x7283) = box12112_5_gram84_run0 :=
  box12112_5_gram84_run0_eq

private def box12112_5_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram84_run0 0 0 2 3 (31580955395950) false).map Grid.toRows)
private def box12112_5_gram84_left : Option (Grid 12) := box12112_5_gram84_leftRows.map Grid.ofRows
private theorem box12112_5_gram84_left_eq : splitChild? row12112Orientation.signs box12112_5_gram84_run0 0 0 2 3 (31580955395950) false = box12112_5_gram84_left := by decide +kernel

private def box12112_5_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram84_run0 0 0 2 3 (31580955395950) true).map Grid.toRows)
private def box12112_5_gram84_right : Option (Grid 12) := box12112_5_gram84_rightRows.map Grid.ofRows
private theorem box12112_5_gram84_right_eq : splitChild? row12112Orientation.signs box12112_5_gram84_run0 0 0 2 3 (31580955395950) true = box12112_5_gram84_right := by decide +kernel

private def box12112_5_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram84_left.bind (run row12112Orientation.signs 28 0x9685869295829562865265326598639853988296928692859563869286526532659853989285956395829362653292859563538286326532))).map Grid.toRows)
private def box12112_5_gram85_run0 : Option (Grid 12) := box12112_5_gram85_run0Rows.map Grid.ofRows
private theorem box12112_5_gram85_run0_eq : (box12112_5_gram84_left.bind (run row12112Orientation.signs 28 0x9685869295829562865265326598639853988296928692859563869286526532659853989285956395829362653292859563538286326532)) = box12112_5_gram85_run0 := by decide +kernel

private theorem box12112_5_gram85_run : box12112_5_gram84_left.bind (run row12112Orientation.signs 28 0x9685869295829562865265326598639853988296928692859563869286526532659853989285956395829362653292859563538286326532) = box12112_5_gram85_run0 :=
  box12112_5_gram85_run0_eq

def box12112_5_gram85 : Tree 12 := .close 28 0x9685869295829562865265326598639853988296928692859563869286526532659853989285956395829362653292859563538286326532
private theorem box12112_5_gram85_checked : box12112_5_gram85.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram84_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram85_run (by decide +kernel)

private def box12112_5_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram84_right.bind (run row12112Orientation.signs 11 0x82969285956395829362653292639362863292712130))).map Grid.toRows)
private def box12112_5_gram86_run0 : Option (Grid 12) := box12112_5_gram86_run0Rows.map Grid.ofRows
private theorem box12112_5_gram86_run0_eq : (box12112_5_gram84_right.bind (run row12112Orientation.signs 11 0x82969285956395829362653292639362863292712130)) = box12112_5_gram86_run0 := by decide +kernel

private theorem box12112_5_gram86_run : box12112_5_gram84_right.bind (run row12112Orientation.signs 11 0x82969285956395829362653292639362863292712130) = box12112_5_gram86_run0 :=
  box12112_5_gram86_run0_eq

def box12112_5_gram86 : Tree 12 := .close 11 0x82969285956395829362653292639362863292712130
private theorem box12112_5_gram86_checked : box12112_5_gram86.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram84_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram86_run (by decide +kernel)

def box12112_5_gram84 : Tree 12 := .split 1 0x7283 2 3 (31580955395950) box12112_5_gram85 box12112_5_gram86
private theorem box12112_5_gram84_checked : box12112_5_gram84.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram80_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram84_run box12112_5_gram84_left_eq box12112_5_gram84_right_eq box12112_5_gram85_checked box12112_5_gram86_checked

def box12112_5_gram80 : Tree 12 := .split 1 0x7263 2 8 (-134169114948801) box12112_5_gram81 box12112_5_gram84
private theorem box12112_5_gram80_checked : box12112_5_gram80.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram79_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram80_run box12112_5_gram80_left_eq box12112_5_gram80_right_eq box12112_5_gram81_checked box12112_5_gram84_checked

private def box12112_5_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram79_right.bind (run row12112Orientation.signs 3 0x726365326130))).map Grid.toRows)
private def box12112_5_gram87_run0 : Option (Grid 12) := box12112_5_gram87_run0Rows.map Grid.ofRows
private theorem box12112_5_gram87_run0_eq : (box12112_5_gram79_right.bind (run row12112Orientation.signs 3 0x726365326130)) = box12112_5_gram87_run0 := by decide +kernel

private theorem box12112_5_gram87_run : box12112_5_gram79_right.bind (run row12112Orientation.signs 3 0x726365326130) = box12112_5_gram87_run0 :=
  box12112_5_gram87_run0_eq

private def box12112_5_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram87_run0 0 0 2 8 (-134169114948801) false).map Grid.toRows)
private def box12112_5_gram87_left : Option (Grid 12) := box12112_5_gram87_leftRows.map Grid.ofRows
private theorem box12112_5_gram87_left_eq : splitChild? row12112Orientation.signs box12112_5_gram87_run0 0 0 2 8 (-134169114948801) false = box12112_5_gram87_left := by decide +kernel

private def box12112_5_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram87_run0 0 0 2 8 (-134169114948801) true).map Grid.toRows)
private def box12112_5_gram87_right : Option (Grid 12) := box12112_5_gram87_rightRows.map Grid.ofRows
private theorem box12112_5_gram87_right_eq : splitChild? row12112Orientation.signs box12112_5_gram87_run0 0 0 2 8 (-134169114948801) true = box12112_5_gram87_right := by decide +kernel

private def box12112_5_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram87_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_5_gram88_run0 : Option (Grid 12) := box12112_5_gram88_run0Rows.map Grid.ofRows
private theorem box12112_5_gram88_run0_eq : (box12112_5_gram87_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_5_gram88_run0 := by decide +kernel

private theorem box12112_5_gram88_run : box12112_5_gram87_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_5_gram88_run0 :=
  box12112_5_gram88_run0_eq

private def box12112_5_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram88_run0 0 0 2 3 (31580955395950) false).map Grid.toRows)
private def box12112_5_gram88_left : Option (Grid 12) := box12112_5_gram88_leftRows.map Grid.ofRows
private theorem box12112_5_gram88_left_eq : splitChild? row12112Orientation.signs box12112_5_gram88_run0 0 0 2 3 (31580955395950) false = box12112_5_gram88_left := by decide +kernel

private def box12112_5_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram88_run0 0 0 2 3 (31580955395950) true).map Grid.toRows)
private def box12112_5_gram88_right : Option (Grid 12) := box12112_5_gram88_rightRows.map Grid.ofRows
private theorem box12112_5_gram88_right_eq : splitChild? row12112Orientation.signs box12112_5_gram88_run0 0 0 2 3 (31580955395950) true = box12112_5_gram88_right := by decide +kernel

private def box12112_5_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram88_left.bind (run row12112Orientation.signs 4 0x9271728395822130))).map Grid.toRows)
private def box12112_5_gram89_run0 : Option (Grid 12) := box12112_5_gram89_run0Rows.map Grid.ofRows
private theorem box12112_5_gram89_run0_eq : (box12112_5_gram88_left.bind (run row12112Orientation.signs 4 0x9271728395822130)) = box12112_5_gram89_run0 := by decide +kernel

private theorem box12112_5_gram89_run : box12112_5_gram88_left.bind (run row12112Orientation.signs 4 0x9271728395822130) = box12112_5_gram89_run0 :=
  box12112_5_gram89_run0_eq

private def box12112_5_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram89_run0 0 0 3 6 (-48994420880116) false).map Grid.toRows)
private def box12112_5_gram89_left : Option (Grid 12) := box12112_5_gram89_leftRows.map Grid.ofRows
private theorem box12112_5_gram89_left_eq : splitChild? row12112Orientation.signs box12112_5_gram89_run0 0 0 3 6 (-48994420880116) false = box12112_5_gram89_left := by decide +kernel

private def box12112_5_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram89_run0 0 0 3 6 (-48994420880116) true).map Grid.toRows)
private def box12112_5_gram89_right : Option (Grid 12) := box12112_5_gram89_rightRows.map Grid.ofRows
private theorem box12112_5_gram89_right_eq : splitChild? row12112Orientation.signs box12112_5_gram89_run0 0 0 3 6 (-48994420880116) true = box12112_5_gram89_right := by decide +kernel

private def box12112_5_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram89_left.bind (run row12112Orientation.signs 7 0x6532659853989563936286326532))).map Grid.toRows)
private def box12112_5_gram90_run0 : Option (Grid 12) := box12112_5_gram90_run0Rows.map Grid.ofRows
private theorem box12112_5_gram90_run0_eq : (box12112_5_gram89_left.bind (run row12112Orientation.signs 7 0x6532659853989563936286326532)) = box12112_5_gram90_run0 := by decide +kernel

private theorem box12112_5_gram90_run : box12112_5_gram89_left.bind (run row12112Orientation.signs 7 0x6532659853989563936286326532) = box12112_5_gram90_run0 :=
  box12112_5_gram90_run0_eq

def box12112_5_gram90 : Tree 12 := .close 7 0x6532659853989563936286326532
private theorem box12112_5_gram90_checked : box12112_5_gram90.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram89_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram90_run (by decide +kernel)

private def box12112_5_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram89_right.bind (run row12112Orientation.signs 11 0x8673b263b372b263b372b263b372b276768386327632))).map Grid.toRows)
private def box12112_5_gram91_run0 : Option (Grid 12) := box12112_5_gram91_run0Rows.map Grid.ofRows
private theorem box12112_5_gram91_run0_eq : (box12112_5_gram89_right.bind (run row12112Orientation.signs 11 0x8673b263b372b263b372b263b372b276768386327632)) = box12112_5_gram91_run0 := by decide +kernel

private theorem box12112_5_gram91_run : box12112_5_gram89_right.bind (run row12112Orientation.signs 11 0x8673b263b372b263b372b263b372b276768386327632) = box12112_5_gram91_run0 :=
  box12112_5_gram91_run0_eq

private def box12112_5_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram91_run0 0 0 2 8 (-145956960933886) false).map Grid.toRows)
private def box12112_5_gram91_left : Option (Grid 12) := box12112_5_gram91_leftRows.map Grid.ofRows
private theorem box12112_5_gram91_left_eq : splitChild? row12112Orientation.signs box12112_5_gram91_run0 0 0 2 8 (-145956960933886) false = box12112_5_gram91_left := by decide +kernel

private def box12112_5_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram91_run0 0 0 2 8 (-145956960933886) true).map Grid.toRows)
private def box12112_5_gram91_right : Option (Grid 12) := box12112_5_gram91_rightRows.map Grid.ofRows
private theorem box12112_5_gram91_right_eq : splitChild? row12112Orientation.signs box12112_5_gram91_run0 0 0 2 8 (-145956960933886) true = box12112_5_gram91_right := by decide +kernel

private def box12112_5_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram91_left.bind (run row12112Orientation.signs 11 0x9276928576b3956393626532928672835382b3728632))).map Grid.toRows)
private def box12112_5_gram92_run0 : Option (Grid 12) := box12112_5_gram92_run0Rows.map Grid.ofRows
private theorem box12112_5_gram92_run0_eq : (box12112_5_gram91_left.bind (run row12112Orientation.signs 11 0x9276928576b3956393626532928672835382b3728632)) = box12112_5_gram92_run0 := by decide +kernel

private theorem box12112_5_gram92_run : box12112_5_gram91_left.bind (run row12112Orientation.signs 11 0x9276928576b3956393626532928672835382b3728632) = box12112_5_gram92_run0 :=
  box12112_5_gram92_run0_eq

def box12112_5_gram92 : Tree 12 := .close 11 0x9276928576b3956393626532928672835382b3728632
private theorem box12112_5_gram92_checked : box12112_5_gram92.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram91_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram92_run (by decide +kernel)

private def box12112_5_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram91_right.bind (run row12112Orientation.signs 11 0x92869276928576b376837283956365825382b3728632))).map Grid.toRows)
private def box12112_5_gram93_run0 : Option (Grid 12) := box12112_5_gram93_run0Rows.map Grid.ofRows
private theorem box12112_5_gram93_run0_eq : (box12112_5_gram91_right.bind (run row12112Orientation.signs 11 0x92869276928576b376837283956365825382b3728632)) = box12112_5_gram93_run0 := by decide +kernel

private theorem box12112_5_gram93_run : box12112_5_gram91_right.bind (run row12112Orientation.signs 11 0x92869276928576b376837283956365825382b3728632) = box12112_5_gram93_run0 :=
  box12112_5_gram93_run0_eq

def box12112_5_gram93 : Tree 12 := .close 11 0x92869276928576b376837283956365825382b3728632
private theorem box12112_5_gram93_checked : box12112_5_gram93.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram91_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram93_run (by decide +kernel)

def box12112_5_gram91 : Tree 12 := .split 11 0x8673b263b372b263b372b263b372b276768386327632 2 8 (-145956960933886) box12112_5_gram92 box12112_5_gram93
private theorem box12112_5_gram91_checked : box12112_5_gram91.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram89_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram91_run box12112_5_gram91_left_eq box12112_5_gram91_right_eq box12112_5_gram92_checked box12112_5_gram93_checked

def box12112_5_gram89 : Tree 12 := .split 4 0x9271728395822130 3 6 (-48994420880116) box12112_5_gram90 box12112_5_gram91
private theorem box12112_5_gram89_checked : box12112_5_gram89.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram88_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram89_run box12112_5_gram89_left_eq box12112_5_gram89_right_eq box12112_5_gram90_checked box12112_5_gram91_checked

private def box12112_5_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram88_right.bind (run row12112Orientation.signs 8 0x95829562926393628632653292712130))).map Grid.toRows)
private def box12112_5_gram94_run0 : Option (Grid 12) := box12112_5_gram94_run0Rows.map Grid.ofRows
private theorem box12112_5_gram94_run0_eq : (box12112_5_gram88_right.bind (run row12112Orientation.signs 8 0x95829562926393628632653292712130)) = box12112_5_gram94_run0 := by decide +kernel

private theorem box12112_5_gram94_run : box12112_5_gram88_right.bind (run row12112Orientation.signs 8 0x95829562926393628632653292712130) = box12112_5_gram94_run0 :=
  box12112_5_gram94_run0_eq

private def box12112_5_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram94_run0 0 0 3 6 (-48994420880116) false).map Grid.toRows)
private def box12112_5_gram94_left : Option (Grid 12) := box12112_5_gram94_leftRows.map Grid.ofRows
private theorem box12112_5_gram94_left_eq : splitChild? row12112Orientation.signs box12112_5_gram94_run0 0 0 3 6 (-48994420880116) false = box12112_5_gram94_left := by decide +kernel

private def box12112_5_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram94_run0 0 0 3 6 (-48994420880116) true).map Grid.toRows)
private def box12112_5_gram94_right : Option (Grid 12) := box12112_5_gram94_rightRows.map Grid.ofRows
private theorem box12112_5_gram94_right_eq : splitChild? row12112Orientation.signs box12112_5_gram94_run0 0 0 3 6 (-48994420880116) true = box12112_5_gram94_right := by decide +kernel

private def box12112_5_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram94_left.bind (run row12112Orientation.signs 5 0x92868695928595638632))).map Grid.toRows)
private def box12112_5_gram95_run0 : Option (Grid 12) := box12112_5_gram95_run0Rows.map Grid.ofRows
private theorem box12112_5_gram95_run0_eq : (box12112_5_gram94_left.bind (run row12112Orientation.signs 5 0x92868695928595638632)) = box12112_5_gram95_run0 := by decide +kernel

private theorem box12112_5_gram95_run : box12112_5_gram94_left.bind (run row12112Orientation.signs 5 0x92868695928595638632) = box12112_5_gram95_run0 :=
  box12112_5_gram95_run0_eq

def box12112_5_gram95 : Tree 12 := .close 5 0x92868695928595638632
private theorem box12112_5_gram95_checked : box12112_5_gram95.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram94_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram95_run (by decide +kernel)

private def box12112_5_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram94_right.bind (run row12112Orientation.signs 6 0x829692868695928595636532))).map Grid.toRows)
private def box12112_5_gram96_run0 : Option (Grid 12) := box12112_5_gram96_run0Rows.map Grid.ofRows
private theorem box12112_5_gram96_run0_eq : (box12112_5_gram94_right.bind (run row12112Orientation.signs 6 0x829692868695928595636532)) = box12112_5_gram96_run0 := by decide +kernel

private theorem box12112_5_gram96_run : box12112_5_gram94_right.bind (run row12112Orientation.signs 6 0x829692868695928595636532) = box12112_5_gram96_run0 :=
  box12112_5_gram96_run0_eq

def box12112_5_gram96 : Tree 12 := .close 6 0x829692868695928595636532
private theorem box12112_5_gram96_checked : box12112_5_gram96.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram94_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram96_run (by decide +kernel)

def box12112_5_gram94 : Tree 12 := .split 8 0x95829562926393628632653292712130 3 6 (-48994420880116) box12112_5_gram95 box12112_5_gram96
private theorem box12112_5_gram94_checked : box12112_5_gram94.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram88_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram94_run box12112_5_gram94_left_eq box12112_5_gram94_right_eq box12112_5_gram95_checked box12112_5_gram96_checked

def box12112_5_gram88 : Tree 12 := .split 1 0x7283 2 3 (31580955395950) box12112_5_gram89 box12112_5_gram94
private theorem box12112_5_gram88_checked : box12112_5_gram88.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram87_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram88_run box12112_5_gram88_left_eq box12112_5_gram88_right_eq box12112_5_gram89_checked box12112_5_gram94_checked

private def box12112_5_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram87_right.bind (run row12112Orientation.signs 2 0x72838652))).map Grid.toRows)
private def box12112_5_gram97_run0 : Option (Grid 12) := box12112_5_gram97_run0Rows.map Grid.ofRows
private theorem box12112_5_gram97_run0_eq : (box12112_5_gram87_right.bind (run row12112Orientation.signs 2 0x72838652)) = box12112_5_gram97_run0 := by decide +kernel

private theorem box12112_5_gram97_run : box12112_5_gram87_right.bind (run row12112Orientation.signs 2 0x72838652) = box12112_5_gram97_run0 :=
  box12112_5_gram97_run0_eq

private def box12112_5_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram97_run0 0 0 2 3 (31580955395950) false).map Grid.toRows)
private def box12112_5_gram97_left : Option (Grid 12) := box12112_5_gram97_leftRows.map Grid.ofRows
private theorem box12112_5_gram97_left_eq : splitChild? row12112Orientation.signs box12112_5_gram97_run0 0 0 2 3 (31580955395950) false = box12112_5_gram97_left := by decide +kernel

private def box12112_5_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram97_run0 0 0 2 3 (31580955395950) true).map Grid.toRows)
private def box12112_5_gram97_right : Option (Grid 12) := box12112_5_gram97_rightRows.map Grid.ofRows
private theorem box12112_5_gram97_right_eq : splitChild? row12112Orientation.signs box12112_5_gram97_run0 0 0 2 3 (31580955395950) true = box12112_5_gram97_right := by decide +kernel

private def box12112_5_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram97_left.bind (run row12112Orientation.signs 31 0x9286927686b376b37683b8738692b3877296927676b3b873b832b387b873b2639263b372b832b3879283b873b863b263b37293629286b276768372838632))).map Grid.toRows)
private def box12112_5_gram98_run0 : Option (Grid 12) := box12112_5_gram98_run0Rows.map Grid.ofRows
private theorem box12112_5_gram98_run0_eq : (box12112_5_gram97_left.bind (run row12112Orientation.signs 31 0x9286927686b376b37683b8738692b3877296927676b3b873b832b387b873b2639263b372b832b3879283b873b863b263b37293629286b276768372838632)) = box12112_5_gram98_run0 := by decide +kernel

private theorem box12112_5_gram98_run : box12112_5_gram97_left.bind (run row12112Orientation.signs 31 0x9286927686b376b37683b8738692b3877296927676b3b873b832b387b873b2639263b372b832b3879283b873b863b263b37293629286b276768372838632) = box12112_5_gram98_run0 :=
  box12112_5_gram98_run0_eq

def box12112_5_gram98 : Tree 12 := .close 31 0x9286927686b376b37683b8738692b3877296927676b3b873b832b387b873b2639263b372b832b3879283b873b863b263b37293629286b276768372838632
private theorem box12112_5_gram98_checked : box12112_5_gram98.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram97_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram98_run (by decide +kernel)

private def box12112_5_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram97_right.bind (run row12112Orientation.signs 28 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b37281327132b276b1657683728381639582538251628632613292712130))).map Grid.toRows)
private def box12112_5_gram99_run0 : Option (Grid 12) := box12112_5_gram99_run0Rows.map Grid.ofRows
private theorem box12112_5_gram99_run0_eq : (box12112_5_gram97_right.bind (run row12112Orientation.signs 28 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b37281327132b276b1657683728381639582538251628632613292712130)) = box12112_5_gram99_run0 := by decide +kernel

private theorem box12112_5_gram99_run : box12112_5_gram97_right.bind (run row12112Orientation.signs 28 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b37281327132b276b1657683728381639582538251628632613292712130) = box12112_5_gram99_run0 :=
  box12112_5_gram99_run0_eq

private def box12112_5_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram99_run0 0 0 3 6 (-48994420880116) false).map Grid.toRows)
private def box12112_5_gram99_left : Option (Grid 12) := box12112_5_gram99_leftRows.map Grid.ofRows
private theorem box12112_5_gram99_left_eq : splitChild? row12112Orientation.signs box12112_5_gram99_run0 0 0 3 6 (-48994420880116) false = box12112_5_gram99_left := by decide +kernel

private def box12112_5_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram99_run0 0 0 3 6 (-48994420880116) true).map Grid.toRows)
private def box12112_5_gram99_right : Option (Grid 12) := box12112_5_gram99_rightRows.map Grid.ofRows
private theorem box12112_5_gram99_right_eq : splitChild? row12112Orientation.signs box12112_5_gram99_run0 0 0 3 6 (-48994420880116) true = box12112_5_gram99_right := by decide +kernel

private def box12112_5_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram99_left.bind (run row12112Orientation.signs 18 0x8762865276327281659832878296729692869276928576b376839563b372936286326532))).map Grid.toRows)
private def box12112_5_gram100_run0 : Option (Grid 12) := box12112_5_gram100_run0Rows.map Grid.ofRows
private theorem box12112_5_gram100_run0_eq : (box12112_5_gram99_left.bind (run row12112Orientation.signs 18 0x8762865276327281659832878296729692869276928576b376839563b372936286326532)) = box12112_5_gram100_run0 := by decide +kernel

private theorem box12112_5_gram100_run : box12112_5_gram99_left.bind (run row12112Orientation.signs 18 0x8762865276327281659832878296729692869276928576b376839563b372936286326532) = box12112_5_gram100_run0 :=
  box12112_5_gram100_run0_eq

def box12112_5_gram100 : Tree 12 := .close 18 0x8762865276327281659832878296729692869276928576b376839563b372936286326532
private theorem box12112_5_gram100_checked : box12112_5_gram100.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram99_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram100_run (by decide +kernel)

private def box12112_5_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram99_right.bind (run row12112Orientation.signs 23 0xb194b983b873b9639182b372b9629362b13292868673b2637263b37276b3b2637263b37276b3b263926393628632))).map Grid.toRows)
private def box12112_5_gram101_run0 : Option (Grid 12) := box12112_5_gram101_run0Rows.map Grid.ofRows
private theorem box12112_5_gram101_run0_eq : (box12112_5_gram99_right.bind (run row12112Orientation.signs 23 0xb194b983b873b9639182b372b9629362b13292868673b2637263b37276b3b2637263b37276b3b263926393628632)) = box12112_5_gram101_run0 := by decide +kernel

private theorem box12112_5_gram101_run : box12112_5_gram99_right.bind (run row12112Orientation.signs 23 0xb194b983b873b9639182b372b9629362b13292868673b2637263b37276b3b2637263b37276b3b263926393628632) = box12112_5_gram101_run0 :=
  box12112_5_gram101_run0_eq

def box12112_5_gram101 : Tree 12 := .close 23 0xb194b983b873b9639182b372b9629362b13292868673b2637263b37276b3b2637263b37276b3b263926393628632
private theorem box12112_5_gram101_checked : box12112_5_gram101.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram99_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram101_run (by decide +kernel)

def box12112_5_gram99 : Tree 12 := .split 28 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b37281327132b276b1657683728381639582538251628632613292712130 3 6 (-48994420880116) box12112_5_gram100 box12112_5_gram101
private theorem box12112_5_gram99_checked : box12112_5_gram99.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram97_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram99_run box12112_5_gram99_left_eq box12112_5_gram99_right_eq box12112_5_gram100_checked box12112_5_gram101_checked

def box12112_5_gram97 : Tree 12 := .split 2 0x72838652 2 3 (31580955395950) box12112_5_gram98 box12112_5_gram99
private theorem box12112_5_gram97_checked : box12112_5_gram97.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram87_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram97_run box12112_5_gram97_left_eq box12112_5_gram97_right_eq box12112_5_gram98_checked box12112_5_gram99_checked

def box12112_5_gram87 : Tree 12 := .split 3 0x726365326130 2 8 (-134169114948801) box12112_5_gram88 box12112_5_gram97
private theorem box12112_5_gram87_checked : box12112_5_gram87.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram79_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram87_run box12112_5_gram87_left_eq box12112_5_gram87_right_eq box12112_5_gram88_checked box12112_5_gram97_checked

def box12112_5_gram79 : Tree 12 := .split 1 0x6032 3 6 (-61084450010565) box12112_5_gram80 box12112_5_gram87
private theorem box12112_5_gram79_checked : box12112_5_gram79.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram78_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram79_run box12112_5_gram79_left_eq box12112_5_gram79_right_eq box12112_5_gram80_checked box12112_5_gram87_checked

private def box12112_5_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram78_right.bind (run row12112Orientation.signs 5 0x92719172728372632130))).map Grid.toRows)
private def box12112_5_gram102_run0 : Option (Grid 12) := box12112_5_gram102_run0Rows.map Grid.ofRows
private theorem box12112_5_gram102_run0_eq : (box12112_5_gram78_right.bind (run row12112Orientation.signs 5 0x92719172728372632130)) = box12112_5_gram102_run0 := by decide +kernel

private theorem box12112_5_gram102_run : box12112_5_gram78_right.bind (run row12112Orientation.signs 5 0x92719172728372632130) = box12112_5_gram102_run0 :=
  box12112_5_gram102_run0_eq

private def box12112_5_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram102_run0 0 0 3 6 (-61084450010565) false).map Grid.toRows)
private def box12112_5_gram102_left : Option (Grid 12) := box12112_5_gram102_leftRows.map Grid.ofRows
private theorem box12112_5_gram102_left_eq : splitChild? row12112Orientation.signs box12112_5_gram102_run0 0 0 3 6 (-61084450010565) false = box12112_5_gram102_left := by decide +kernel

private def box12112_5_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram102_run0 0 0 3 6 (-61084450010565) true).map Grid.toRows)
private def box12112_5_gram102_right : Option (Grid 12) := box12112_5_gram102_rightRows.map Grid.ofRows
private theorem box12112_5_gram102_right_eq : splitChild? row12112Orientation.signs box12112_5_gram102_run0 0 0 3 6 (-61084450010565) true = box12112_5_gram102_right := by decide +kernel

private def box12112_5_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram102_left.bind (run row12112Orientation.signs 16 0x8032829692869285956286329271659882967283863282968673956286326532))).map Grid.toRows)
private def box12112_5_gram103_run0 : Option (Grid 12) := box12112_5_gram103_run0Rows.map Grid.ofRows
private theorem box12112_5_gram103_run0_eq : (box12112_5_gram102_left.bind (run row12112Orientation.signs 16 0x8032829692869285956286329271659882967283863282968673956286326532)) = box12112_5_gram103_run0 := by decide +kernel

private theorem box12112_5_gram103_run : box12112_5_gram102_left.bind (run row12112Orientation.signs 16 0x8032829692869285956286329271659882967283863282968673956286326532) = box12112_5_gram103_run0 :=
  box12112_5_gram103_run0_eq

def box12112_5_gram103 : Tree 12 := .close 16 0x8032829692869285956286329271659882967283863282968673956286326532
private theorem box12112_5_gram103_checked : box12112_5_gram103.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram102_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram103_run (by decide +kernel)

private def box12112_5_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram102_right.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12112_5_gram104_run0 : Option (Grid 12) := box12112_5_gram104_run0Rows.map Grid.ofRows
private theorem box12112_5_gram104_run0_eq : (box12112_5_gram102_right.bind (run row12112Orientation.signs 1 0x8673)) = box12112_5_gram104_run0 := by decide +kernel

private theorem box12112_5_gram104_run : box12112_5_gram102_right.bind (run row12112Orientation.signs 1 0x8673) = box12112_5_gram104_run0 :=
  box12112_5_gram104_run0_eq

private def box12112_5_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram104_run0 0 0 2 8 (-134169114948801) false).map Grid.toRows)
private def box12112_5_gram104_left : Option (Grid 12) := box12112_5_gram104_leftRows.map Grid.ofRows
private theorem box12112_5_gram104_left_eq : splitChild? row12112Orientation.signs box12112_5_gram104_run0 0 0 2 8 (-134169114948801) false = box12112_5_gram104_left := by decide +kernel

private def box12112_5_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram104_run0 0 0 2 8 (-134169114948801) true).map Grid.toRows)
private def box12112_5_gram104_right : Option (Grid 12) := box12112_5_gram104_rightRows.map Grid.ofRows
private theorem box12112_5_gram104_right_eq : splitChild? row12112Orientation.signs box12112_5_gram104_run0 0 0 2 8 (-134169114948801) true = box12112_5_gram104_right := by decide +kernel

private def box12112_5_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram104_left.bind (run row12112Orientation.signs 6 0x829686329271829672838632))).map Grid.toRows)
private def box12112_5_gram105_run0 : Option (Grid 12) := box12112_5_gram105_run0Rows.map Grid.ofRows
private theorem box12112_5_gram105_run0_eq : (box12112_5_gram104_left.bind (run row12112Orientation.signs 6 0x829686329271829672838632)) = box12112_5_gram105_run0 := by decide +kernel

private theorem box12112_5_gram105_run : box12112_5_gram104_left.bind (run row12112Orientation.signs 6 0x829686329271829672838632) = box12112_5_gram105_run0 :=
  box12112_5_gram105_run0_eq

def box12112_5_gram105 : Tree 12 := .close 6 0x829686329271829672838632
private theorem box12112_5_gram105_checked : box12112_5_gram105.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram104_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram105_run (by decide +kernel)

private theorem box12112_5_gram106_run : box12112_5_gram104_right.bind (run row12112Orientation.signs 0 0x0) = box12112_5_gram104_right :=
  run_from_zero row12112Orientation.signs 0 box12112_5_gram104_right

private def box12112_5_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram104_right 0 0 2 3 (62161555991954) false).map Grid.toRows)
private def box12112_5_gram106_left : Option (Grid 12) := box12112_5_gram106_leftRows.map Grid.ofRows
private theorem box12112_5_gram106_left_eq : splitChild? row12112Orientation.signs box12112_5_gram104_right 0 0 2 3 (62161555991954) false = box12112_5_gram106_left := by decide +kernel

private def box12112_5_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram104_right 0 0 2 3 (62161555991954) true).map Grid.toRows)
private def box12112_5_gram106_right : Option (Grid 12) := box12112_5_gram106_rightRows.map Grid.ofRows
private theorem box12112_5_gram106_right_eq : splitChild? row12112Orientation.signs box12112_5_gram104_right 0 0 2 3 (62161555991954) true = box12112_5_gram106_right := by decide +kernel

private def box12112_5_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram106_left.bind (run row12112Orientation.signs 5 0x95629263936286326532))).map Grid.toRows)
private def box12112_5_gram107_run0 : Option (Grid 12) := box12112_5_gram107_run0Rows.map Grid.ofRows
private theorem box12112_5_gram107_run0_eq : (box12112_5_gram106_left.bind (run row12112Orientation.signs 5 0x95629263936286326532)) = box12112_5_gram107_run0 := by decide +kernel

private theorem box12112_5_gram107_run : box12112_5_gram106_left.bind (run row12112Orientation.signs 5 0x95629263936286326532) = box12112_5_gram107_run0 :=
  box12112_5_gram107_run0_eq

private def box12112_5_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram107_run0 0 0 3 6 (-48994420880116) false).map Grid.toRows)
private def box12112_5_gram107_left : Option (Grid 12) := box12112_5_gram107_leftRows.map Grid.ofRows
private theorem box12112_5_gram107_left_eq : splitChild? row12112Orientation.signs box12112_5_gram107_run0 0 0 3 6 (-48994420880116) false = box12112_5_gram107_left := by decide +kernel

private def box12112_5_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram107_run0 0 0 3 6 (-48994420880116) true).map Grid.toRows)
private def box12112_5_gram107_right : Option (Grid 12) := box12112_5_gram107_rightRows.map Grid.ofRows
private theorem box12112_5_gram107_right_eq : splitChild? row12112Orientation.signs box12112_5_gram107_run0 0 0 3 6 (-48994420880116) true = box12112_5_gram107_right := by decide +kernel

private def box12112_5_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram107_left.bind (run row12112Orientation.signs 4 0x8296928595638632))).map Grid.toRows)
private def box12112_5_gram108_run0 : Option (Grid 12) := box12112_5_gram108_run0Rows.map Grid.ofRows
private theorem box12112_5_gram108_run0_eq : (box12112_5_gram107_left.bind (run row12112Orientation.signs 4 0x8296928595638632)) = box12112_5_gram108_run0 := by decide +kernel

private theorem box12112_5_gram108_run : box12112_5_gram107_left.bind (run row12112Orientation.signs 4 0x8296928595638632) = box12112_5_gram108_run0 :=
  box12112_5_gram108_run0_eq

def box12112_5_gram108 : Tree 12 := .close 4 0x8296928595638632
private theorem box12112_5_gram108_checked : box12112_5_gram108.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram107_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram108_run (by decide +kernel)

private def box12112_5_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram107_right.bind (run row12112Orientation.signs 9 0x829692859562865265989285956393626532))).map Grid.toRows)
private def box12112_5_gram109_run0 : Option (Grid 12) := box12112_5_gram109_run0Rows.map Grid.ofRows
private theorem box12112_5_gram109_run0_eq : (box12112_5_gram107_right.bind (run row12112Orientation.signs 9 0x829692859562865265989285956393626532)) = box12112_5_gram109_run0 := by decide +kernel

private theorem box12112_5_gram109_run : box12112_5_gram107_right.bind (run row12112Orientation.signs 9 0x829692859562865265989285956393626532) = box12112_5_gram109_run0 :=
  box12112_5_gram109_run0_eq

def box12112_5_gram109 : Tree 12 := .close 9 0x829692859562865265989285956393626532
private theorem box12112_5_gram109_checked : box12112_5_gram109.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram107_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram109_run (by decide +kernel)

def box12112_5_gram107 : Tree 12 := .split 5 0x95629263936286326532 3 6 (-48994420880116) box12112_5_gram108 box12112_5_gram109
private theorem box12112_5_gram107_checked : box12112_5_gram107.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram106_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram107_run box12112_5_gram107_left_eq box12112_5_gram107_right_eq box12112_5_gram108_checked box12112_5_gram109_checked

private def box12112_5_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram106_right.bind (run row12112Orientation.signs 18 0x986565939582658293829562865292716598829692857283956293628632653292712130))).map Grid.toRows)
private def box12112_5_gram110_run0 : Option (Grid 12) := box12112_5_gram110_run0Rows.map Grid.ofRows
private theorem box12112_5_gram110_run0_eq : (box12112_5_gram106_right.bind (run row12112Orientation.signs 18 0x986565939582658293829562865292716598829692857283956293628632653292712130)) = box12112_5_gram110_run0 := by decide +kernel

private theorem box12112_5_gram110_run : box12112_5_gram106_right.bind (run row12112Orientation.signs 18 0x986565939582658293829562865292716598829692857283956293628632653292712130) = box12112_5_gram110_run0 :=
  box12112_5_gram110_run0_eq

def box12112_5_gram110 : Tree 12 := .close 18 0x986565939582658293829562865292716598829692857283956293628632653292712130
private theorem box12112_5_gram110_checked : box12112_5_gram110.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram106_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram110_run (by decide +kernel)

def box12112_5_gram106 : Tree 12 := .split 0 0x0 2 3 (62161555991954) box12112_5_gram107 box12112_5_gram110
private theorem box12112_5_gram106_checked : box12112_5_gram106.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram104_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram106_run box12112_5_gram106_left_eq box12112_5_gram106_right_eq box12112_5_gram107_checked box12112_5_gram110_checked

def box12112_5_gram104 : Tree 12 := .split 1 0x8673 2 8 (-134169114948801) box12112_5_gram105 box12112_5_gram106
private theorem box12112_5_gram104_checked : box12112_5_gram104.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram102_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram104_run box12112_5_gram104_left_eq box12112_5_gram104_right_eq box12112_5_gram105_checked box12112_5_gram106_checked

def box12112_5_gram102 : Tree 12 := .split 5 0x92719172728372632130 3 6 (-61084450010565) box12112_5_gram103 box12112_5_gram104
private theorem box12112_5_gram102_checked : box12112_5_gram102.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram78_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram102_run box12112_5_gram102_left_eq box12112_5_gram102_right_eq box12112_5_gram103_checked box12112_5_gram104_checked

def box12112_5_gram78 : Tree 12 := .split 0 0x0 2 3 (46871255693952) box12112_5_gram79 box12112_5_gram102
private theorem box12112_5_gram78_checked : box12112_5_gram78.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram58_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram78_run box12112_5_gram78_left_eq box12112_5_gram78_right_eq box12112_5_gram79_checked box12112_5_gram102_checked

def box12112_5_gram58 : Tree 12 := .split 0 0x0 2 8 (-157744806918971) box12112_5_gram59 box12112_5_gram78
theorem box12112_5_gram58_checked : box12112_5_gram58.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram57_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram58_run box12112_5_gram58_left_eq box12112_5_gram58_right_eq box12112_5_gram59_checked box12112_5_gram78_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
