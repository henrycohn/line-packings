module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box07.Bounds

/-! # Gram checks for row 12112 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_7_gram58_run : box12112_7_gram57_left.bind (run row12112Orientation.signs 0 0x0) = box12112_7_gram57_left :=
  run_from_zero row12112Orientation.signs 0 box12112_7_gram57_left

private def box12112_7_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram57_left 0 0 2 8 (-158290810099674) false).map Grid.toRows)
private def box12112_7_gram58_left : Option (Grid 12) := box12112_7_gram58_leftRows.map Grid.ofRows
private theorem box12112_7_gram58_left_eq : splitChild? row12112Orientation.signs box12112_7_gram57_left 0 0 2 8 (-158290810099674) false = box12112_7_gram58_left := by decide +kernel

private def box12112_7_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram57_left 0 0 2 8 (-158290810099674) true).map Grid.toRows)
private def box12112_7_gram58_right : Option (Grid 12) := box12112_7_gram58_rightRows.map Grid.ofRows
private theorem box12112_7_gram58_right_eq : splitChild? row12112Orientation.signs box12112_7_gram57_left 0 0 2 8 (-158290810099674) true = box12112_7_gram58_right := by decide +kernel

private theorem box12112_7_gram59_run : box12112_7_gram58_left.bind (run row12112Orientation.signs 0 0x0) = box12112_7_gram58_left :=
  run_from_zero row12112Orientation.signs 0 box12112_7_gram58_left

private def box12112_7_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram58_left 0 0 2 3 (47444141232409) false).map Grid.toRows)
private def box12112_7_gram59_left : Option (Grid 12) := box12112_7_gram59_leftRows.map Grid.ofRows
private theorem box12112_7_gram59_left_eq : splitChild? row12112Orientation.signs box12112_7_gram58_left 0 0 2 3 (47444141232409) false = box12112_7_gram59_left := by decide +kernel

private def box12112_7_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram58_left 0 0 2 3 (47444141232409) true).map Grid.toRows)
private def box12112_7_gram59_right : Option (Grid 12) := box12112_7_gram59_rightRows.map Grid.ofRows
private theorem box12112_7_gram59_right_eq : splitChild? row12112Orientation.signs box12112_7_gram58_left 0 0 2 3 (47444141232409) true = box12112_7_gram59_right := by decide +kernel

private def box12112_7_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram59_left.bind (run row12112Orientation.signs 4 0x7283863260322130))).map Grid.toRows)
private def box12112_7_gram60_run0 : Option (Grid 12) := box12112_7_gram60_run0Rows.map Grid.ofRows
private theorem box12112_7_gram60_run0_eq : (box12112_7_gram59_left.bind (run row12112Orientation.signs 4 0x7283863260322130)) = box12112_7_gram60_run0 := by decide +kernel

private theorem box12112_7_gram60_run : box12112_7_gram59_left.bind (run row12112Orientation.signs 4 0x7283863260322130) = box12112_7_gram60_run0 :=
  box12112_7_gram60_run0_eq

private def box12112_7_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram60_run0 0 0 3 6 (-60117885212983) false).map Grid.toRows)
private def box12112_7_gram60_left : Option (Grid 12) := box12112_7_gram60_leftRows.map Grid.ofRows
private theorem box12112_7_gram60_left_eq : splitChild? row12112Orientation.signs box12112_7_gram60_run0 0 0 3 6 (-60117885212983) false = box12112_7_gram60_left := by decide +kernel

private def box12112_7_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram60_run0 0 0 3 6 (-60117885212983) true).map Grid.toRows)
private def box12112_7_gram60_right : Option (Grid 12) := box12112_7_gram60_rightRows.map Grid.ofRows
private theorem box12112_7_gram60_right_eq : splitChild? row12112Orientation.signs box12112_7_gram60_run0 0 0 3 6 (-60117885212983) true = box12112_7_gram60_right := by decide +kernel

private def box12112_7_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram60_left.bind (run row12112Orientation.signs 5 0x76838673726386326532))).map Grid.toRows)
private def box12112_7_gram61_run0 : Option (Grid 12) := box12112_7_gram61_run0Rows.map Grid.ofRows
private theorem box12112_7_gram61_run0_eq : (box12112_7_gram60_left.bind (run row12112Orientation.signs 5 0x76838673726386326532)) = box12112_7_gram61_run0 := by decide +kernel

private theorem box12112_7_gram61_run : box12112_7_gram60_left.bind (run row12112Orientation.signs 5 0x76838673726386326532) = box12112_7_gram61_run0 :=
  box12112_7_gram61_run0_eq

private def box12112_7_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram61_run0 0 0 2 8 (-180665508529783) false).map Grid.toRows)
private def box12112_7_gram61_left : Option (Grid 12) := box12112_7_gram61_leftRows.map Grid.ofRows
private theorem box12112_7_gram61_left_eq : splitChild? row12112Orientation.signs box12112_7_gram61_run0 0 0 2 8 (-180665508529783) false = box12112_7_gram61_left := by decide +kernel

private def box12112_7_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram61_run0 0 0 2 8 (-180665508529783) true).map Grid.toRows)
private def box12112_7_gram61_right : Option (Grid 12) := box12112_7_gram61_rightRows.map Grid.ofRows
private theorem box12112_7_gram61_right_eq : splitChild? row12112Orientation.signs box12112_7_gram61_run0 0 0 2 8 (-180665508529783) true = box12112_7_gram61_right := by decide +kernel

private def box12112_7_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram61_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_7_gram62_run0 : Option (Grid 12) := box12112_7_gram62_run0Rows.map Grid.ofRows
private theorem box12112_7_gram62_run0_eq : (box12112_7_gram61_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_7_gram62_run0 := by decide +kernel

private theorem box12112_7_gram62_run : box12112_7_gram61_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_7_gram62_run0 :=
  box12112_7_gram62_run0_eq

def box12112_7_gram62 : Tree 12 := .close 1 0x8120
private theorem box12112_7_gram62_checked : box12112_7_gram62.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram61_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram62_run (by decide +kernel)

private def box12112_7_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram61_right.bind (run row12112Orientation.signs 10 0x5396659395829271936595829172927192769286))).map Grid.toRows)
private def box12112_7_gram63_run0 : Option (Grid 12) := box12112_7_gram63_run0Rows.map Grid.ofRows
private theorem box12112_7_gram63_run0_eq : (box12112_7_gram61_right.bind (run row12112Orientation.signs 10 0x5396659395829271936595829172927192769286)) = box12112_7_gram63_run0 := by decide +kernel

private theorem box12112_7_gram63_run : box12112_7_gram61_right.bind (run row12112Orientation.signs 10 0x5396659395829271936595829172927192769286) = box12112_7_gram63_run0 :=
  box12112_7_gram63_run0_eq

def box12112_7_gram63 : Tree 12 := .close 10 0x5396659395829271936595829172927192769286
private theorem box12112_7_gram63_checked : box12112_7_gram63.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram61_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram63_run (by decide +kernel)

def box12112_7_gram61 : Tree 12 := .split 5 0x76838673726386326532 2 8 (-180665508529783) box12112_7_gram62 box12112_7_gram63
private theorem box12112_7_gram61_checked : box12112_7_gram61.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram60_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram61_run box12112_7_gram61_left_eq box12112_7_gram61_right_eq box12112_7_gram62_checked box12112_7_gram63_checked

private def box12112_7_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram60_right.bind (run row12112Orientation.signs 6 0x756376838673726365326130))).map Grid.toRows)
private def box12112_7_gram64_run0 : Option (Grid 12) := box12112_7_gram64_run0Rows.map Grid.ofRows
private theorem box12112_7_gram64_run0_eq : (box12112_7_gram60_right.bind (run row12112Orientation.signs 6 0x756376838673726365326130)) = box12112_7_gram64_run0 := by decide +kernel

private theorem box12112_7_gram64_run : box12112_7_gram60_right.bind (run row12112Orientation.signs 6 0x756376838673726365326130) = box12112_7_gram64_run0 :=
  box12112_7_gram64_run0_eq

private def box12112_7_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram64_run0 0 0 2 8 (-181778218432960) false).map Grid.toRows)
private def box12112_7_gram64_left : Option (Grid 12) := box12112_7_gram64_leftRows.map Grid.ofRows
private theorem box12112_7_gram64_left_eq : splitChild? row12112Orientation.signs box12112_7_gram64_run0 0 0 2 8 (-181778218432960) false = box12112_7_gram64_left := by decide +kernel

private def box12112_7_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram64_run0 0 0 2 8 (-181778218432960) true).map Grid.toRows)
private def box12112_7_gram64_right : Option (Grid 12) := box12112_7_gram64_rightRows.map Grid.ofRows
private theorem box12112_7_gram64_right_eq : splitChild? row12112Orientation.signs box12112_7_gram64_run0 0 0 2 8 (-181778218432960) true = box12112_7_gram64_right := by decide +kernel

private def box12112_7_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram64_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_7_gram65_run0 : Option (Grid 12) := box12112_7_gram65_run0Rows.map Grid.ofRows
private theorem box12112_7_gram65_run0_eq : (box12112_7_gram64_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_7_gram65_run0 := by decide +kernel

private theorem box12112_7_gram65_run : box12112_7_gram64_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_7_gram65_run0 :=
  box12112_7_gram65_run0_eq

def box12112_7_gram65 : Tree 12 := .close 1 0x8120
private theorem box12112_7_gram65_checked : box12112_7_gram65.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram64_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram65_run (by decide +kernel)

private theorem box12112_7_gram66_run : box12112_7_gram64_right.bind (run row12112Orientation.signs 0 0x0) = box12112_7_gram64_right :=
  run_from_zero row12112Orientation.signs 0 box12112_7_gram64_right

private def box12112_7_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram64_right 0 0 2 3 (32405250666184) false).map Grid.toRows)
private def box12112_7_gram66_left : Option (Grid 12) := box12112_7_gram66_leftRows.map Grid.ofRows
private theorem box12112_7_gram66_left_eq : splitChild? row12112Orientation.signs box12112_7_gram64_right 0 0 2 3 (32405250666184) false = box12112_7_gram66_left := by decide +kernel

private def box12112_7_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram64_right 0 0 2 3 (32405250666184) true).map Grid.toRows)
private def box12112_7_gram66_right : Option (Grid 12) := box12112_7_gram66_rightRows.map Grid.ofRows
private theorem box12112_7_gram66_right_eq : splitChild? row12112Orientation.signs box12112_7_gram64_right 0 0 2 3 (32405250666184) true = box12112_7_gram66_right := by decide +kernel

private def box12112_7_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram66_left.bind (run row12112Orientation.signs 6 0x958272857532728392712130))).map Grid.toRows)
private def box12112_7_gram67_run0 : Option (Grid 12) := box12112_7_gram67_run0Rows.map Grid.ofRows
private theorem box12112_7_gram67_run0_eq : (box12112_7_gram66_left.bind (run row12112Orientation.signs 6 0x958272857532728392712130)) = box12112_7_gram67_run0 := by decide +kernel

private theorem box12112_7_gram67_run : box12112_7_gram66_left.bind (run row12112Orientation.signs 6 0x958272857532728392712130) = box12112_7_gram67_run0 :=
  box12112_7_gram67_run0_eq

private def box12112_7_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram67_run0 0 0 3 6 (-48054998304836) false).map Grid.toRows)
private def box12112_7_gram67_left : Option (Grid 12) := box12112_7_gram67_leftRows.map Grid.ofRows
private theorem box12112_7_gram67_left_eq : splitChild? row12112Orientation.signs box12112_7_gram67_run0 0 0 3 6 (-48054998304836) false = box12112_7_gram67_left := by decide +kernel

private def box12112_7_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram67_run0 0 0 3 6 (-48054998304836) true).map Grid.toRows)
private def box12112_7_gram67_right : Option (Grid 12) := box12112_7_gram67_rightRows.map Grid.ofRows
private theorem box12112_7_gram67_right_eq : splitChild? row12112Orientation.signs box12112_7_gram67_run0 0 0 3 6 (-48054998304836) true = box12112_7_gram67_right := by decide +kernel

private def box12112_7_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram67_left.bind (run row12112Orientation.signs 6 0x928686959285956393626532))).map Grid.toRows)
private def box12112_7_gram68_run0 : Option (Grid 12) := box12112_7_gram68_run0Rows.map Grid.ofRows
private theorem box12112_7_gram68_run0_eq : (box12112_7_gram67_left.bind (run row12112Orientation.signs 6 0x928686959285956393626532)) = box12112_7_gram68_run0 := by decide +kernel

private theorem box12112_7_gram68_run : box12112_7_gram67_left.bind (run row12112Orientation.signs 6 0x928686959285956393626532) = box12112_7_gram68_run0 :=
  box12112_7_gram68_run0_eq

def box12112_7_gram68 : Tree 12 := .close 6 0x928686959285956393626532
private theorem box12112_7_gram68_checked : box12112_7_gram68.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram67_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram68_run (by decide +kernel)

private def box12112_7_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram67_right.bind (run row12112Orientation.signs 3 0x936265326132))).map Grid.toRows)
private def box12112_7_gram69_run0 : Option (Grid 12) := box12112_7_gram69_run0Rows.map Grid.ofRows
private theorem box12112_7_gram69_run0_eq : (box12112_7_gram67_right.bind (run row12112Orientation.signs 3 0x936265326132)) = box12112_7_gram69_run0 := by decide +kernel

private theorem box12112_7_gram69_run : box12112_7_gram67_right.bind (run row12112Orientation.signs 3 0x936265326132) = box12112_7_gram69_run0 :=
  box12112_7_gram69_run0_eq

private def box12112_7_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram69_run0 0 0 2 8 (-170034514266317) false).map Grid.toRows)
private def box12112_7_gram69_left : Option (Grid 12) := box12112_7_gram69_leftRows.map Grid.ofRows
private theorem box12112_7_gram69_left_eq : splitChild? row12112Orientation.signs box12112_7_gram69_run0 0 0 2 8 (-170034514266317) false = box12112_7_gram69_left := by decide +kernel

private def box12112_7_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram69_run0 0 0 2 8 (-170034514266317) true).map Grid.toRows)
private def box12112_7_gram69_right : Option (Grid 12) := box12112_7_gram69_rightRows.map Grid.ofRows
private theorem box12112_7_gram69_right_eq : splitChild? row12112Orientation.signs box12112_7_gram69_run0 0 0 2 8 (-170034514266317) true = box12112_7_gram69_right := by decide +kernel

private def box12112_7_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram69_left.bind (run row12112Orientation.signs 21 0x312032969286869386732163769192719761619791769365958271329271927676837283918386328132))).map Grid.toRows)
private def box12112_7_gram70_run0 : Option (Grid 12) := box12112_7_gram70_run0Rows.map Grid.ofRows
private theorem box12112_7_gram70_run0_eq : (box12112_7_gram69_left.bind (run row12112Orientation.signs 21 0x312032969286869386732163769192719761619791769365958271329271927676837283918386328132)) = box12112_7_gram70_run0 := by decide +kernel

private theorem box12112_7_gram70_run : box12112_7_gram69_left.bind (run row12112Orientation.signs 21 0x312032969286869386732163769192719761619791769365958271329271927676837283918386328132) = box12112_7_gram70_run0 :=
  box12112_7_gram70_run0_eq

def box12112_7_gram70 : Tree 12 := .close 21 0x312032969286869386732163769192719761619791769365958271329271927676837283918386328132
private theorem box12112_7_gram70_checked : box12112_7_gram70.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram69_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram70_run (by decide +kernel)

private def box12112_7_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram69_right.bind (run row12112Orientation.signs 7 0x9172713272857532928672858652))).map Grid.toRows)
private def box12112_7_gram71_run0 : Option (Grid 12) := box12112_7_gram71_run0Rows.map Grid.ofRows
private theorem box12112_7_gram71_run0_eq : (box12112_7_gram69_right.bind (run row12112Orientation.signs 7 0x9172713272857532928672858652)) = box12112_7_gram71_run0 := by decide +kernel

private theorem box12112_7_gram71_run : box12112_7_gram69_right.bind (run row12112Orientation.signs 7 0x9172713272857532928672858652) = box12112_7_gram71_run0 :=
  box12112_7_gram71_run0_eq

private def box12112_7_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram71_run0 0 0 2 3 (24885805383072) false).map Grid.toRows)
private def box12112_7_gram71_left : Option (Grid 12) := box12112_7_gram71_leftRows.map Grid.ofRows
private theorem box12112_7_gram71_left_eq : splitChild? row12112Orientation.signs box12112_7_gram71_run0 0 0 2 3 (24885805383072) false = box12112_7_gram71_left := by decide +kernel

private def box12112_7_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram71_run0 0 0 2 3 (24885805383072) true).map Grid.toRows)
private def box12112_7_gram71_right : Option (Grid 12) := box12112_7_gram71_rightRows.map Grid.ofRows
private theorem box12112_7_gram71_right_eq : splitChild? row12112Orientation.signs box12112_7_gram71_run0 0 0 2 3 (24885805383072) true = box12112_7_gram71_right := by decide +kernel

private def box12112_7_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram71_left.bind (run row12112Orientation.signs 9 0x329692868693936292719286728386327132))).map Grid.toRows)
private def box12112_7_gram72_run0 : Option (Grid 12) := box12112_7_gram72_run0Rows.map Grid.ofRows
private theorem box12112_7_gram72_run0_eq : (box12112_7_gram71_left.bind (run row12112Orientation.signs 9 0x329692868693936292719286728386327132)) = box12112_7_gram72_run0 := by decide +kernel

private theorem box12112_7_gram72_run : box12112_7_gram71_left.bind (run row12112Orientation.signs 9 0x329692868693936292719286728386327132) = box12112_7_gram72_run0 :=
  box12112_7_gram72_run0_eq

def box12112_7_gram72 : Tree 12 := .close 9 0x329692868693936292719286728386327132
private theorem box12112_7_gram72_checked : box12112_7_gram72.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram71_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram72_run (by decide +kernel)

private def box12112_7_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram71_right.bind (run row12112Orientation.signs 8 0x92859283956395629362653292712130))).map Grid.toRows)
private def box12112_7_gram73_run0 : Option (Grid 12) := box12112_7_gram73_run0Rows.map Grid.ofRows
private theorem box12112_7_gram73_run0_eq : (box12112_7_gram71_right.bind (run row12112Orientation.signs 8 0x92859283956395629362653292712130)) = box12112_7_gram73_run0 := by decide +kernel

private theorem box12112_7_gram73_run : box12112_7_gram71_right.bind (run row12112Orientation.signs 8 0x92859283956395629362653292712130) = box12112_7_gram73_run0 :=
  box12112_7_gram73_run0_eq

def box12112_7_gram73 : Tree 12 := .close 8 0x92859283956395629362653292712130
private theorem box12112_7_gram73_checked : box12112_7_gram73.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram71_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram73_run (by decide +kernel)

def box12112_7_gram71 : Tree 12 := .split 7 0x9172713272857532928672858652 2 3 (24885805383072) box12112_7_gram72 box12112_7_gram73
private theorem box12112_7_gram71_checked : box12112_7_gram71.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram69_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram71_run box12112_7_gram71_left_eq box12112_7_gram71_right_eq box12112_7_gram72_checked box12112_7_gram73_checked

def box12112_7_gram69 : Tree 12 := .split 3 0x936265326132 2 8 (-170034514266317) box12112_7_gram70 box12112_7_gram71
private theorem box12112_7_gram69_checked : box12112_7_gram69.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram67_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram69_run box12112_7_gram69_left_eq box12112_7_gram69_right_eq box12112_7_gram70_checked box12112_7_gram71_checked

def box12112_7_gram67 : Tree 12 := .split 6 0x958272857532728392712130 3 6 (-48054998304836) box12112_7_gram68 box12112_7_gram69
private theorem box12112_7_gram67_checked : box12112_7_gram67.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram66_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram67_run box12112_7_gram67_left_eq box12112_7_gram67_right_eq box12112_7_gram68_checked box12112_7_gram69_checked

private def box12112_7_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram66_right.bind (run row12112Orientation.signs 7 0x8296928692639362863292712130))).map Grid.toRows)
private def box12112_7_gram74_run0 : Option (Grid 12) := box12112_7_gram74_run0Rows.map Grid.ofRows
private theorem box12112_7_gram74_run0_eq : (box12112_7_gram66_right.bind (run row12112Orientation.signs 7 0x8296928692639362863292712130)) = box12112_7_gram74_run0 := by decide +kernel

private theorem box12112_7_gram74_run : box12112_7_gram66_right.bind (run row12112Orientation.signs 7 0x8296928692639362863292712130) = box12112_7_gram74_run0 :=
  box12112_7_gram74_run0_eq

def box12112_7_gram74 : Tree 12 := .close 7 0x8296928692639362863292712130
private theorem box12112_7_gram74_checked : box12112_7_gram74.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram66_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram74_run (by decide +kernel)

def box12112_7_gram66 : Tree 12 := .split 0 0x0 2 3 (32405250666184) box12112_7_gram67 box12112_7_gram74
private theorem box12112_7_gram66_checked : box12112_7_gram66.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram64_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram66_run box12112_7_gram66_left_eq box12112_7_gram66_right_eq box12112_7_gram67_checked box12112_7_gram74_checked

def box12112_7_gram64 : Tree 12 := .split 6 0x756376838673726365326130 2 8 (-181778218432960) box12112_7_gram65 box12112_7_gram66
private theorem box12112_7_gram64_checked : box12112_7_gram64.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram60_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram64_run box12112_7_gram64_left_eq box12112_7_gram64_right_eq box12112_7_gram65_checked box12112_7_gram66_checked

def box12112_7_gram60 : Tree 12 := .split 4 0x7283863260322130 3 6 (-60117885212983) box12112_7_gram61 box12112_7_gram64
private theorem box12112_7_gram60_checked : box12112_7_gram60.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram59_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram60_run box12112_7_gram60_left_eq box12112_7_gram60_right_eq box12112_7_gram61_checked box12112_7_gram64_checked

private def box12112_7_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram59_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_7_gram75_run0 : Option (Grid 12) := box12112_7_gram75_run0Rows.map Grid.ofRows
private theorem box12112_7_gram75_run0_eq : (box12112_7_gram59_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_7_gram75_run0 := by decide +kernel

private theorem box12112_7_gram75_run : box12112_7_gram59_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_7_gram75_run0 :=
  box12112_7_gram75_run0_eq

def box12112_7_gram75 : Tree 12 := .close 1 0x8032
private theorem box12112_7_gram75_checked : box12112_7_gram75.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram59_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram75_run (by decide +kernel)

def box12112_7_gram59 : Tree 12 := .split 0 0x0 2 3 (47444141232409) box12112_7_gram60 box12112_7_gram75
private theorem box12112_7_gram59_checked : box12112_7_gram59.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram58_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram59_run box12112_7_gram59_left_eq box12112_7_gram59_right_eq box12112_7_gram60_checked box12112_7_gram75_checked

private theorem box12112_7_gram76_run : box12112_7_gram58_right.bind (run row12112Orientation.signs 0 0x0) = box12112_7_gram58_right :=
  run_from_zero row12112Orientation.signs 0 box12112_7_gram58_right

private def box12112_7_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram58_right 0 0 2 3 (47444141232409) false).map Grid.toRows)
private def box12112_7_gram76_left : Option (Grid 12) := box12112_7_gram76_leftRows.map Grid.ofRows
private theorem box12112_7_gram76_left_eq : splitChild? row12112Orientation.signs box12112_7_gram58_right 0 0 2 3 (47444141232409) false = box12112_7_gram76_left := by decide +kernel

private def box12112_7_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram58_right 0 0 2 3 (47444141232409) true).map Grid.toRows)
private def box12112_7_gram76_right : Option (Grid 12) := box12112_7_gram76_rightRows.map Grid.ofRows
private theorem box12112_7_gram76_right_eq : splitChild? row12112Orientation.signs box12112_7_gram58_right 0 0 2 3 (47444141232409) true = box12112_7_gram76_right := by decide +kernel

private def box12112_7_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram76_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_7_gram77_run0 : Option (Grid 12) := box12112_7_gram77_run0Rows.map Grid.ofRows
private theorem box12112_7_gram77_run0_eq : (box12112_7_gram76_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_7_gram77_run0 := by decide +kernel

private theorem box12112_7_gram77_run : box12112_7_gram76_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_7_gram77_run0 :=
  box12112_7_gram77_run0_eq

private def box12112_7_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram77_run0 0 0 3 6 (-60117885212983) false).map Grid.toRows)
private def box12112_7_gram77_left : Option (Grid 12) := box12112_7_gram77_leftRows.map Grid.ofRows
private theorem box12112_7_gram77_left_eq : splitChild? row12112Orientation.signs box12112_7_gram77_run0 0 0 3 6 (-60117885212983) false = box12112_7_gram77_left := by decide +kernel

private def box12112_7_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram77_run0 0 0 3 6 (-60117885212983) true).map Grid.toRows)
private def box12112_7_gram77_right : Option (Grid 12) := box12112_7_gram77_rightRows.map Grid.ofRows
private theorem box12112_7_gram77_right_eq : splitChild? row12112Orientation.signs box12112_7_gram77_run0 0 0 3 6 (-60117885212983) true = box12112_7_gram77_right := by decide +kernel

private def box12112_7_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram77_left.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_7_gram78_run0 : Option (Grid 12) := box12112_7_gram78_run0Rows.map Grid.ofRows
private theorem box12112_7_gram78_run0_eq : (box12112_7_gram77_left.bind (run row12112Orientation.signs 1 0x7263)) = box12112_7_gram78_run0 := by decide +kernel

private theorem box12112_7_gram78_run : box12112_7_gram77_left.bind (run row12112Orientation.signs 1 0x7263) = box12112_7_gram78_run0 :=
  box12112_7_gram78_run0_eq

private def box12112_7_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram78_run0 0 0 2 8 (-134803401766389) false).map Grid.toRows)
private def box12112_7_gram78_left : Option (Grid 12) := box12112_7_gram78_leftRows.map Grid.ofRows
private theorem box12112_7_gram78_left_eq : splitChild? row12112Orientation.signs box12112_7_gram78_run0 0 0 2 8 (-134803401766389) false = box12112_7_gram78_left := by decide +kernel

private def box12112_7_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram78_run0 0 0 2 8 (-134803401766389) true).map Grid.toRows)
private def box12112_7_gram78_right : Option (Grid 12) := box12112_7_gram78_rightRows.map Grid.ofRows
private theorem box12112_7_gram78_right_eq : splitChild? row12112Orientation.signs box12112_7_gram78_run0 0 0 2 8 (-134803401766389) true = box12112_7_gram78_right := by decide +kernel

private def box12112_7_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram78_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_7_gram79_run0 : Option (Grid 12) := box12112_7_gram79_run0Rows.map Grid.ofRows
private theorem box12112_7_gram79_run0_eq : (box12112_7_gram78_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_7_gram79_run0 := by decide +kernel

private theorem box12112_7_gram79_run : box12112_7_gram78_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_7_gram79_run0 :=
  box12112_7_gram79_run0_eq

private def box12112_7_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram79_run0 0 0 2 3 (32405250666184) false).map Grid.toRows)
private def box12112_7_gram79_left : Option (Grid 12) := box12112_7_gram79_leftRows.map Grid.ofRows
private theorem box12112_7_gram79_left_eq : splitChild? row12112Orientation.signs box12112_7_gram79_run0 0 0 2 3 (32405250666184) false = box12112_7_gram79_left := by decide +kernel

private def box12112_7_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram79_run0 0 0 2 3 (32405250666184) true).map Grid.toRows)
private def box12112_7_gram79_right : Option (Grid 12) := box12112_7_gram79_rightRows.map Grid.ofRows
private theorem box12112_7_gram79_right_eq : splitChild? row12112Orientation.signs box12112_7_gram79_run0 0 0 2 3 (32405250666184) true = box12112_7_gram79_right := by decide +kernel

private def box12112_7_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram79_left.bind (run row12112Orientation.signs 9 0x829692859563936292717283863265322130))).map Grid.toRows)
private def box12112_7_gram80_run0 : Option (Grid 12) := box12112_7_gram80_run0Rows.map Grid.ofRows
private theorem box12112_7_gram80_run0_eq : (box12112_7_gram79_left.bind (run row12112Orientation.signs 9 0x829692859563936292717283863265322130)) = box12112_7_gram80_run0 := by decide +kernel

private theorem box12112_7_gram80_run : box12112_7_gram79_left.bind (run row12112Orientation.signs 9 0x829692859563936292717283863265322130) = box12112_7_gram80_run0 :=
  box12112_7_gram80_run0_eq

def box12112_7_gram80 : Tree 12 := .close 9 0x829692859563936292717283863265322130
private theorem box12112_7_gram80_checked : box12112_7_gram80.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram79_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram80_run (by decide +kernel)

private def box12112_7_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram79_right.bind (run row12112Orientation.signs 11 0x92868695928595639582956293628632653292712130))).map Grid.toRows)
private def box12112_7_gram81_run0 : Option (Grid 12) := box12112_7_gram81_run0Rows.map Grid.ofRows
private theorem box12112_7_gram81_run0_eq : (box12112_7_gram79_right.bind (run row12112Orientation.signs 11 0x92868695928595639582956293628632653292712130)) = box12112_7_gram81_run0 := by decide +kernel

private theorem box12112_7_gram81_run : box12112_7_gram79_right.bind (run row12112Orientation.signs 11 0x92868695928595639582956293628632653292712130) = box12112_7_gram81_run0 :=
  box12112_7_gram81_run0_eq

def box12112_7_gram81 : Tree 12 := .close 11 0x92868695928595639582956293628632653292712130
private theorem box12112_7_gram81_checked : box12112_7_gram81.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram79_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram81_run (by decide +kernel)

def box12112_7_gram79 : Tree 12 := .split 1 0x7283 2 3 (32405250666184) box12112_7_gram80 box12112_7_gram81
private theorem box12112_7_gram79_checked : box12112_7_gram79.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram78_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram79_run box12112_7_gram79_left_eq box12112_7_gram79_right_eq box12112_7_gram80_checked box12112_7_gram81_checked

private def box12112_7_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram78_right.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_7_gram82_run0 : Option (Grid 12) := box12112_7_gram82_run0Rows.map Grid.ofRows
private theorem box12112_7_gram82_run0_eq : (box12112_7_gram78_right.bind (run row12112Orientation.signs 1 0x7283)) = box12112_7_gram82_run0 := by decide +kernel

private theorem box12112_7_gram82_run : box12112_7_gram78_right.bind (run row12112Orientation.signs 1 0x7283) = box12112_7_gram82_run0 :=
  box12112_7_gram82_run0_eq

private def box12112_7_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram82_run0 0 0 2 3 (32405250666184) false).map Grid.toRows)
private def box12112_7_gram82_left : Option (Grid 12) := box12112_7_gram82_leftRows.map Grid.ofRows
private theorem box12112_7_gram82_left_eq : splitChild? row12112Orientation.signs box12112_7_gram82_run0 0 0 2 3 (32405250666184) false = box12112_7_gram82_left := by decide +kernel

private def box12112_7_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram82_run0 0 0 2 3 (32405250666184) true).map Grid.toRows)
private def box12112_7_gram82_right : Option (Grid 12) := box12112_7_gram82_rightRows.map Grid.ofRows
private theorem box12112_7_gram82_right_eq : splitChild? row12112Orientation.signs box12112_7_gram82_run0 0 0 2 3 (32405250666184) true = box12112_7_gram82_right := by decide +kernel

private def box12112_7_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram82_left.bind (run row12112Orientation.signs 23 0x82969286865265989285956386926532659853989285956395829362653292859563538293628632653292712130))).map Grid.toRows)
private def box12112_7_gram83_run0 : Option (Grid 12) := box12112_7_gram83_run0Rows.map Grid.ofRows
private theorem box12112_7_gram83_run0_eq : (box12112_7_gram82_left.bind (run row12112Orientation.signs 23 0x82969286865265989285956386926532659853989285956395829362653292859563538293628632653292712130)) = box12112_7_gram83_run0 := by decide +kernel

private theorem box12112_7_gram83_run : box12112_7_gram82_left.bind (run row12112Orientation.signs 23 0x82969286865265989285956386926532659853989285956395829362653292859563538293628632653292712130) = box12112_7_gram83_run0 :=
  box12112_7_gram83_run0_eq

def box12112_7_gram83 : Tree 12 := .close 23 0x82969286865265989285956386926532659853989285956395829362653292859563538293628632653292712130
private theorem box12112_7_gram83_checked : box12112_7_gram83.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram82_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram83_run (by decide +kernel)

private def box12112_7_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram82_right.bind (run row12112Orientation.signs 11 0x82969285956395829562926393628632653292712130))).map Grid.toRows)
private def box12112_7_gram84_run0 : Option (Grid 12) := box12112_7_gram84_run0Rows.map Grid.ofRows
private theorem box12112_7_gram84_run0_eq : (box12112_7_gram82_right.bind (run row12112Orientation.signs 11 0x82969285956395829562926393628632653292712130)) = box12112_7_gram84_run0 := by decide +kernel

private theorem box12112_7_gram84_run : box12112_7_gram82_right.bind (run row12112Orientation.signs 11 0x82969285956395829562926393628632653292712130) = box12112_7_gram84_run0 :=
  box12112_7_gram84_run0_eq

def box12112_7_gram84 : Tree 12 := .close 11 0x82969285956395829562926393628632653292712130
private theorem box12112_7_gram84_checked : box12112_7_gram84.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram82_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram84_run (by decide +kernel)

def box12112_7_gram82 : Tree 12 := .split 1 0x7283 2 3 (32405250666184) box12112_7_gram83 box12112_7_gram84
private theorem box12112_7_gram82_checked : box12112_7_gram82.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram78_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram82_run box12112_7_gram82_left_eq box12112_7_gram82_right_eq box12112_7_gram83_checked box12112_7_gram84_checked

def box12112_7_gram78 : Tree 12 := .split 1 0x7263 2 8 (-134803401766389) box12112_7_gram79 box12112_7_gram82
private theorem box12112_7_gram78_checked : box12112_7_gram78.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram77_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram78_run box12112_7_gram78_left_eq box12112_7_gram78_right_eq box12112_7_gram79_checked box12112_7_gram82_checked

private def box12112_7_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram77_right.bind (run row12112Orientation.signs 3 0x726365326130))).map Grid.toRows)
private def box12112_7_gram85_run0 : Option (Grid 12) := box12112_7_gram85_run0Rows.map Grid.ofRows
private theorem box12112_7_gram85_run0_eq : (box12112_7_gram77_right.bind (run row12112Orientation.signs 3 0x726365326130)) = box12112_7_gram85_run0 := by decide +kernel

private theorem box12112_7_gram85_run : box12112_7_gram77_right.bind (run row12112Orientation.signs 3 0x726365326130) = box12112_7_gram85_run0 :=
  box12112_7_gram85_run0_eq

private def box12112_7_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram85_run0 0 0 2 8 (-134803401766389) false).map Grid.toRows)
private def box12112_7_gram85_left : Option (Grid 12) := box12112_7_gram85_leftRows.map Grid.ofRows
private theorem box12112_7_gram85_left_eq : splitChild? row12112Orientation.signs box12112_7_gram85_run0 0 0 2 8 (-134803401766389) false = box12112_7_gram85_left := by decide +kernel

private def box12112_7_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram85_run0 0 0 2 8 (-134803401766389) true).map Grid.toRows)
private def box12112_7_gram85_right : Option (Grid 12) := box12112_7_gram85_rightRows.map Grid.ofRows
private theorem box12112_7_gram85_right_eq : splitChild? row12112Orientation.signs box12112_7_gram85_run0 0 0 2 8 (-134803401766389) true = box12112_7_gram85_right := by decide +kernel

private def box12112_7_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram85_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_7_gram86_run0 : Option (Grid 12) := box12112_7_gram86_run0Rows.map Grid.ofRows
private theorem box12112_7_gram86_run0_eq : (box12112_7_gram85_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_7_gram86_run0 := by decide +kernel

private theorem box12112_7_gram86_run : box12112_7_gram85_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_7_gram86_run0 :=
  box12112_7_gram86_run0_eq

private def box12112_7_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram86_run0 0 0 2 3 (32405250666184) false).map Grid.toRows)
private def box12112_7_gram86_left : Option (Grid 12) := box12112_7_gram86_leftRows.map Grid.ofRows
private theorem box12112_7_gram86_left_eq : splitChild? row12112Orientation.signs box12112_7_gram86_run0 0 0 2 3 (32405250666184) false = box12112_7_gram86_left := by decide +kernel

private def box12112_7_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram86_run0 0 0 2 3 (32405250666184) true).map Grid.toRows)
private def box12112_7_gram86_right : Option (Grid 12) := box12112_7_gram86_rightRows.map Grid.ofRows
private theorem box12112_7_gram86_right_eq : splitChild? row12112Orientation.signs box12112_7_gram86_run0 0 0 2 3 (32405250666184) true = box12112_7_gram86_right := by decide +kernel

private def box12112_7_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram86_left.bind (run row12112Orientation.signs 6 0x958272838652653292712130))).map Grid.toRows)
private def box12112_7_gram87_run0 : Option (Grid 12) := box12112_7_gram87_run0Rows.map Grid.ofRows
private theorem box12112_7_gram87_run0_eq : (box12112_7_gram86_left.bind (run row12112Orientation.signs 6 0x958272838652653292712130)) = box12112_7_gram87_run0 := by decide +kernel

private theorem box12112_7_gram87_run : box12112_7_gram86_left.bind (run row12112Orientation.signs 6 0x958272838652653292712130) = box12112_7_gram87_run0 :=
  box12112_7_gram87_run0_eq

private def box12112_7_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram87_run0 0 0 3 6 (-48054998304836) false).map Grid.toRows)
private def box12112_7_gram87_left : Option (Grid 12) := box12112_7_gram87_leftRows.map Grid.ofRows
private theorem box12112_7_gram87_left_eq : splitChild? row12112Orientation.signs box12112_7_gram87_run0 0 0 3 6 (-48054998304836) false = box12112_7_gram87_left := by decide +kernel

private def box12112_7_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram87_run0 0 0 3 6 (-48054998304836) true).map Grid.toRows)
private def box12112_7_gram87_right : Option (Grid 12) := box12112_7_gram87_rightRows.map Grid.ofRows
private theorem box12112_7_gram87_right_eq : splitChild? row12112Orientation.signs box12112_7_gram87_run0 0 0 3 6 (-48054998304836) true = box12112_7_gram87_right := by decide +kernel

private def box12112_7_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram87_left.bind (run row12112Orientation.signs 7 0x6532659853989563936286326532))).map Grid.toRows)
private def box12112_7_gram88_run0 : Option (Grid 12) := box12112_7_gram88_run0Rows.map Grid.ofRows
private theorem box12112_7_gram88_run0_eq : (box12112_7_gram87_left.bind (run row12112Orientation.signs 7 0x6532659853989563936286326532)) = box12112_7_gram88_run0 := by decide +kernel

private theorem box12112_7_gram88_run : box12112_7_gram87_left.bind (run row12112Orientation.signs 7 0x6532659853989563936286326532) = box12112_7_gram88_run0 :=
  box12112_7_gram88_run0_eq

def box12112_7_gram88 : Tree 12 := .close 7 0x6532659853989563936286326532
private theorem box12112_7_gram88_checked : box12112_7_gram88.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram87_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram88_run (by decide +kernel)

private def box12112_7_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram87_right.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b372b2767683936286326532))).map Grid.toRows)
private def box12112_7_gram89_run0 : Option (Grid 12) := box12112_7_gram89_run0Rows.map Grid.ofRows
private theorem box12112_7_gram89_run0_eq : (box12112_7_gram87_right.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b372b2767683936286326532)) = box12112_7_gram89_run0 := by decide +kernel

private theorem box12112_7_gram89_run : box12112_7_gram87_right.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b372b2767683936286326532) = box12112_7_gram89_run0 :=
  box12112_7_gram89_run0_eq

private def box12112_7_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram89_run0 0 0 2 8 (-146547105933032) false).map Grid.toRows)
private def box12112_7_gram89_left : Option (Grid 12) := box12112_7_gram89_leftRows.map Grid.ofRows
private theorem box12112_7_gram89_left_eq : splitChild? row12112Orientation.signs box12112_7_gram89_run0 0 0 2 8 (-146547105933032) false = box12112_7_gram89_left := by decide +kernel

private def box12112_7_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram89_run0 0 0 2 8 (-146547105933032) true).map Grid.toRows)
private def box12112_7_gram89_right : Option (Grid 12) := box12112_7_gram89_rightRows.map Grid.ofRows
private theorem box12112_7_gram89_right_eq : splitChild? row12112Orientation.signs box12112_7_gram89_run0 0 0 2 8 (-146547105933032) true = box12112_7_gram89_right := by decide +kernel

private def box12112_7_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram89_left.bind (run row12112Orientation.signs 17 0xb963b972b372b96293627296927676b3b2639263b372928393629271928672838632))).map Grid.toRows)
private def box12112_7_gram90_run0 : Option (Grid 12) := box12112_7_gram90_run0Rows.map Grid.ofRows
private theorem box12112_7_gram90_run0_eq : (box12112_7_gram89_left.bind (run row12112Orientation.signs 17 0xb963b972b372b96293627296927676b3b2639263b372928393629271928672838632)) = box12112_7_gram90_run0 := by decide +kernel

private theorem box12112_7_gram90_run : box12112_7_gram89_left.bind (run row12112Orientation.signs 17 0xb963b972b372b96293627296927676b3b2639263b372928393629271928672838632) = box12112_7_gram90_run0 :=
  box12112_7_gram90_run0_eq

def box12112_7_gram90 : Tree 12 := .close 17 0xb963b972b372b96293627296927676b3b2639263b372928393629271928672838632
private theorem box12112_7_gram90_checked : box12112_7_gram90.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram89_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram90_run (by decide +kernel)

private def box12112_7_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram89_right.bind (run row12112Orientation.signs 11 0x729692869276928576b37683728395635382b3728632))).map Grid.toRows)
private def box12112_7_gram91_run0 : Option (Grid 12) := box12112_7_gram91_run0Rows.map Grid.ofRows
private theorem box12112_7_gram91_run0_eq : (box12112_7_gram89_right.bind (run row12112Orientation.signs 11 0x729692869276928576b37683728395635382b3728632)) = box12112_7_gram91_run0 := by decide +kernel

private theorem box12112_7_gram91_run : box12112_7_gram89_right.bind (run row12112Orientation.signs 11 0x729692869276928576b37683728395635382b3728632) = box12112_7_gram91_run0 :=
  box12112_7_gram91_run0_eq

def box12112_7_gram91 : Tree 12 := .close 11 0x729692869276928576b37683728395635382b3728632
private theorem box12112_7_gram91_checked : box12112_7_gram91.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram89_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram91_run (by decide +kernel)

def box12112_7_gram89 : Tree 12 := .split 11 0xb263b372b263b372b263b372b2767683936286326532 2 8 (-146547105933032) box12112_7_gram90 box12112_7_gram91
private theorem box12112_7_gram89_checked : box12112_7_gram89.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram87_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram89_run box12112_7_gram89_left_eq box12112_7_gram89_right_eq box12112_7_gram90_checked box12112_7_gram91_checked

def box12112_7_gram87 : Tree 12 := .split 6 0x958272838652653292712130 3 6 (-48054998304836) box12112_7_gram88 box12112_7_gram89
private theorem box12112_7_gram87_checked : box12112_7_gram87.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram86_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram87_run box12112_7_gram87_left_eq box12112_7_gram87_right_eq box12112_7_gram88_checked box12112_7_gram89_checked

private def box12112_7_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram86_right.bind (run row12112Orientation.signs 8 0x95829562926393628632653292712130))).map Grid.toRows)
private def box12112_7_gram92_run0 : Option (Grid 12) := box12112_7_gram92_run0Rows.map Grid.ofRows
private theorem box12112_7_gram92_run0_eq : (box12112_7_gram86_right.bind (run row12112Orientation.signs 8 0x95829562926393628632653292712130)) = box12112_7_gram92_run0 := by decide +kernel

private theorem box12112_7_gram92_run : box12112_7_gram86_right.bind (run row12112Orientation.signs 8 0x95829562926393628632653292712130) = box12112_7_gram92_run0 :=
  box12112_7_gram92_run0_eq

private def box12112_7_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram92_run0 0 0 3 6 (-48054998304836) false).map Grid.toRows)
private def box12112_7_gram92_left : Option (Grid 12) := box12112_7_gram92_leftRows.map Grid.ofRows
private theorem box12112_7_gram92_left_eq : splitChild? row12112Orientation.signs box12112_7_gram92_run0 0 0 3 6 (-48054998304836) false = box12112_7_gram92_left := by decide +kernel

private def box12112_7_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram92_run0 0 0 3 6 (-48054998304836) true).map Grid.toRows)
private def box12112_7_gram92_right : Option (Grid 12) := box12112_7_gram92_rightRows.map Grid.ofRows
private theorem box12112_7_gram92_right_eq : splitChild? row12112Orientation.signs box12112_7_gram92_run0 0 0 3 6 (-48054998304836) true = box12112_7_gram92_right := by decide +kernel

private def box12112_7_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram92_left.bind (run row12112Orientation.signs 5 0x92868695928595638632))).map Grid.toRows)
private def box12112_7_gram93_run0 : Option (Grid 12) := box12112_7_gram93_run0Rows.map Grid.ofRows
private theorem box12112_7_gram93_run0_eq : (box12112_7_gram92_left.bind (run row12112Orientation.signs 5 0x92868695928595638632)) = box12112_7_gram93_run0 := by decide +kernel

private theorem box12112_7_gram93_run : box12112_7_gram92_left.bind (run row12112Orientation.signs 5 0x92868695928595638632) = box12112_7_gram93_run0 :=
  box12112_7_gram93_run0_eq

def box12112_7_gram93 : Tree 12 := .close 5 0x92868695928595638632
private theorem box12112_7_gram93_checked : box12112_7_gram93.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram92_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram93_run (by decide +kernel)

private def box12112_7_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram92_right.bind (run row12112Orientation.signs 10 0x6532659853983298829686959285956393626532))).map Grid.toRows)
private def box12112_7_gram94_run0 : Option (Grid 12) := box12112_7_gram94_run0Rows.map Grid.ofRows
private theorem box12112_7_gram94_run0_eq : (box12112_7_gram92_right.bind (run row12112Orientation.signs 10 0x6532659853983298829686959285956393626532)) = box12112_7_gram94_run0 := by decide +kernel

private theorem box12112_7_gram94_run : box12112_7_gram92_right.bind (run row12112Orientation.signs 10 0x6532659853983298829686959285956393626532) = box12112_7_gram94_run0 :=
  box12112_7_gram94_run0_eq

def box12112_7_gram94 : Tree 12 := .close 10 0x6532659853983298829686959285956393626532
private theorem box12112_7_gram94_checked : box12112_7_gram94.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram92_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram94_run (by decide +kernel)

def box12112_7_gram92 : Tree 12 := .split 8 0x95829562926393628632653292712130 3 6 (-48054998304836) box12112_7_gram93 box12112_7_gram94
private theorem box12112_7_gram92_checked : box12112_7_gram92.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram86_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram92_run box12112_7_gram92_left_eq box12112_7_gram92_right_eq box12112_7_gram93_checked box12112_7_gram94_checked

def box12112_7_gram86 : Tree 12 := .split 1 0x7283 2 3 (32405250666184) box12112_7_gram87 box12112_7_gram92
private theorem box12112_7_gram86_checked : box12112_7_gram86.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram85_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram86_run box12112_7_gram86_left_eq box12112_7_gram86_right_eq box12112_7_gram87_checked box12112_7_gram92_checked

private def box12112_7_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram85_right.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_7_gram95_run0 : Option (Grid 12) := box12112_7_gram95_run0Rows.map Grid.ofRows
private theorem box12112_7_gram95_run0_eq : (box12112_7_gram85_right.bind (run row12112Orientation.signs 1 0x8652)) = box12112_7_gram95_run0 := by decide +kernel

private theorem box12112_7_gram95_run : box12112_7_gram85_right.bind (run row12112Orientation.signs 1 0x8652) = box12112_7_gram95_run0 :=
  box12112_7_gram95_run0_eq

private def box12112_7_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram95_run0 0 0 2 3 (32405250666184) false).map Grid.toRows)
private def box12112_7_gram95_left : Option (Grid 12) := box12112_7_gram95_leftRows.map Grid.ofRows
private theorem box12112_7_gram95_left_eq : splitChild? row12112Orientation.signs box12112_7_gram95_run0 0 0 2 3 (32405250666184) false = box12112_7_gram95_left := by decide +kernel

private def box12112_7_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram95_run0 0 0 2 3 (32405250666184) true).map Grid.toRows)
private def box12112_7_gram95_right : Option (Grid 12) := box12112_7_gram95_rightRows.map Grid.ofRows
private theorem box12112_7_gram95_right_eq : splitChild? row12112Orientation.signs box12112_7_gram95_run0 0 0 2 3 (32405250666184) true = box12112_7_gram95_right := by decide +kernel

private def box12112_7_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram95_left.bind (run row12112Orientation.signs 29 0x32b772969286927686b376b37683b873b263b38786b3b873b372b832b387b873b2639263b372b8329283b263b37293629286b276768372838632))).map Grid.toRows)
private def box12112_7_gram96_run0 : Option (Grid 12) := box12112_7_gram96_run0Rows.map Grid.ofRows
private theorem box12112_7_gram96_run0_eq : (box12112_7_gram95_left.bind (run row12112Orientation.signs 29 0x32b772969286927686b376b37683b873b263b38786b3b873b372b832b387b873b2639263b372b8329283b263b37293629286b276768372838632)) = box12112_7_gram96_run0 := by decide +kernel

private theorem box12112_7_gram96_run : box12112_7_gram95_left.bind (run row12112Orientation.signs 29 0x32b772969286927686b376b37683b873b263b38786b3b873b372b832b387b873b2639263b372b8329283b263b37293629286b276768372838632) = box12112_7_gram96_run0 :=
  box12112_7_gram96_run0_eq

def box12112_7_gram96 : Tree 12 := .close 29 0x32b772969286927686b376b37683b873b263b38786b3b873b372b832b387b873b2639263b372b8329283b263b37293629286b276768372838632
private theorem box12112_7_gram96_checked : box12112_7_gram96.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram95_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram96_run (by decide +kernel)

private def box12112_7_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram95_right.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b263b37281329271b276b16576837283816353825162863261322130))).map Grid.toRows)
private def box12112_7_gram97_run0 : Option (Grid 12) := box12112_7_gram97_run0Rows.map Grid.ofRows
private theorem box12112_7_gram97_run0_eq : (box12112_7_gram95_right.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b263b37281329271b276b16576837283816353825162863261322130)) = box12112_7_gram97_run0 := by decide +kernel

private theorem box12112_7_gram97_run : box12112_7_gram95_right.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b263b37281329271b276b16576837283816353825162863261322130) = box12112_7_gram97_run0 :=
  box12112_7_gram97_run0_eq

private def box12112_7_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram97_run0 0 0 3 6 (-48054998304836) false).map Grid.toRows)
private def box12112_7_gram97_left : Option (Grid 12) := box12112_7_gram97_leftRows.map Grid.ofRows
private theorem box12112_7_gram97_left_eq : splitChild? row12112Orientation.signs box12112_7_gram97_run0 0 0 3 6 (-48054998304836) false = box12112_7_gram97_left := by decide +kernel

private def box12112_7_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram97_run0 0 0 3 6 (-48054998304836) true).map Grid.toRows)
private def box12112_7_gram97_right : Option (Grid 12) := box12112_7_gram97_rightRows.map Grid.ofRows
private theorem box12112_7_gram97_right_eq : splitChild? row12112Orientation.signs box12112_7_gram97_run0 0 0 3 6 (-48054998304836) true = box12112_7_gram97_right := by decide +kernel

private def box12112_7_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram97_left.bind (run row12112Orientation.signs 9 0x986286328296927676b39263b37293628632))).map Grid.toRows)
private def box12112_7_gram98_run0 : Option (Grid 12) := box12112_7_gram98_run0Rows.map Grid.ofRows
private theorem box12112_7_gram98_run0_eq : (box12112_7_gram97_left.bind (run row12112Orientation.signs 9 0x986286328296927676b39263b37293628632)) = box12112_7_gram98_run0 := by decide +kernel

private theorem box12112_7_gram98_run : box12112_7_gram97_left.bind (run row12112Orientation.signs 9 0x986286328296927676b39263b37293628632) = box12112_7_gram98_run0 :=
  box12112_7_gram98_run0_eq

def box12112_7_gram98 : Tree 12 := .close 9 0x986286328296927676b39263b37293628632
private theorem box12112_7_gram98_checked : box12112_7_gram98.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram97_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram98_run (by decide +kernel)

private def box12112_7_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram97_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b194b983b873b962a152b5325132a2b1b32153989286b194b983b87386739563b2639582a1829182b372b96293626532b1329286a8b5a28576b3b8738673b2637263b372b832b53276b3b2637263b37276b3b263b372b2639263b37293628632))).map Grid.toRows)
private def box12112_7_gram99_run0 : Option (Grid 12) := box12112_7_gram99_run0Rows.map Grid.ofRows
private theorem box12112_7_gram99_run0_eq : (box12112_7_gram97_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b194b983b873b962a152b5325132a2b1b32153989286b194b983b87386739563b2639582a1829182b372b96293626532b1329286a8b5a28576b3b8738673b2637263b372b832b53276b3b2637263b37276b3b263b372b2639263b37293628632)) = box12112_7_gram99_run0 := by decide +kernel

private def box12112_7_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram99_run0.bind (run row12112Orientation.signs 19 0x51baa1b8a8b5b194b983b873b962a152b5325132a2b1b32153989286b194b983b87386739563))).map Grid.toRows)
private def box12112_7_gram99_run32 : Option (Grid 12) := box12112_7_gram99_run32Rows.map Grid.ofRows
private theorem box12112_7_gram99_run32_eq : (box12112_7_gram99_run0.bind (run row12112Orientation.signs 19 0x51baa1b8a8b5b194b983b873b962a152b5325132a2b1b32153989286b194b983b87386739563)) = box12112_7_gram99_run32 := by decide +kernel

private theorem box12112_7_gram99_run : box12112_7_gram97_right.bind (run row12112Orientation.signs 51 0x51baa1b8a8b5b194b983b873b962a152b5325132a2b1b32153989286b194b983b87386739563b2639582a1829182b372b96293626532b1329286a8b5a28576b3b8738673b2637263b372b832b53276b3b2637263b37276b3b263b372b2639263b37293628632) = box12112_7_gram99_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0x51baa1b8a8b5b194b983b873b962a152b5325132a2b1b32153989286b194b983b87386739563b2639582a1829182b372b96293626532b1329286a8b5a28576b3b8738673b2637263b372b832b53276b3b2637263b37276b3b263b372b2639263b37293628632 box12112_7_gram99_run0_eq (box12112_7_gram99_run32_eq)

def box12112_7_gram99 : Tree 12 := .close 51 0x51baa1b8a8b5b194b983b873b962a152b5325132a2b1b32153989286b194b983b87386739563b2639582a1829182b372b96293626532b1329286a8b5a28576b3b8738673b2637263b372b832b53276b3b2637263b37276b3b263b372b2639263b37293628632
private theorem box12112_7_gram99_checked : box12112_7_gram99.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram97_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram99_run (by decide +kernel)

def box12112_7_gram97 : Tree 12 := .split 24 0xb263b372b263b372b263b372b263b372b263b372b263b37281329271b276b16576837283816353825162863261322130 3 6 (-48054998304836) box12112_7_gram98 box12112_7_gram99
private theorem box12112_7_gram97_checked : box12112_7_gram97.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram95_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram97_run box12112_7_gram97_left_eq box12112_7_gram97_right_eq box12112_7_gram98_checked box12112_7_gram99_checked

def box12112_7_gram95 : Tree 12 := .split 1 0x8652 2 3 (32405250666184) box12112_7_gram96 box12112_7_gram97
private theorem box12112_7_gram95_checked : box12112_7_gram95.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram85_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram95_run box12112_7_gram95_left_eq box12112_7_gram95_right_eq box12112_7_gram96_checked box12112_7_gram97_checked

def box12112_7_gram85 : Tree 12 := .split 3 0x726365326130 2 8 (-134803401766389) box12112_7_gram86 box12112_7_gram95
private theorem box12112_7_gram85_checked : box12112_7_gram85.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram77_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram85_run box12112_7_gram85_left_eq box12112_7_gram85_right_eq box12112_7_gram86_checked box12112_7_gram95_checked

def box12112_7_gram77 : Tree 12 := .split 1 0x6032 3 6 (-60117885212983) box12112_7_gram78 box12112_7_gram85
private theorem box12112_7_gram77_checked : box12112_7_gram77.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram76_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram77_run box12112_7_gram77_left_eq box12112_7_gram77_right_eq box12112_7_gram78_checked box12112_7_gram85_checked

private def box12112_7_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram76_right.bind (run row12112Orientation.signs 5 0x92719172728372632130))).map Grid.toRows)
private def box12112_7_gram100_run0 : Option (Grid 12) := box12112_7_gram100_run0Rows.map Grid.ofRows
private theorem box12112_7_gram100_run0_eq : (box12112_7_gram76_right.bind (run row12112Orientation.signs 5 0x92719172728372632130)) = box12112_7_gram100_run0 := by decide +kernel

private theorem box12112_7_gram100_run : box12112_7_gram76_right.bind (run row12112Orientation.signs 5 0x92719172728372632130) = box12112_7_gram100_run0 :=
  box12112_7_gram100_run0_eq

private def box12112_7_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram100_run0 0 0 3 6 (-60117885212983) false).map Grid.toRows)
private def box12112_7_gram100_left : Option (Grid 12) := box12112_7_gram100_leftRows.map Grid.ofRows
private theorem box12112_7_gram100_left_eq : splitChild? row12112Orientation.signs box12112_7_gram100_run0 0 0 3 6 (-60117885212983) false = box12112_7_gram100_left := by decide +kernel

private def box12112_7_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram100_run0 0 0 3 6 (-60117885212983) true).map Grid.toRows)
private def box12112_7_gram100_right : Option (Grid 12) := box12112_7_gram100_rightRows.map Grid.ofRows
private theorem box12112_7_gram100_right_eq : splitChild? row12112Orientation.signs box12112_7_gram100_run0 0 0 3 6 (-60117885212983) true = box12112_7_gram100_right := by decide +kernel

private def box12112_7_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram100_left.bind (run row12112Orientation.signs 18 0x986286526598829692869285956286329271659882967283863282968673956286326532))).map Grid.toRows)
private def box12112_7_gram101_run0 : Option (Grid 12) := box12112_7_gram101_run0Rows.map Grid.ofRows
private theorem box12112_7_gram101_run0_eq : (box12112_7_gram100_left.bind (run row12112Orientation.signs 18 0x986286526598829692869285956286329271659882967283863282968673956286326532)) = box12112_7_gram101_run0 := by decide +kernel

private theorem box12112_7_gram101_run : box12112_7_gram100_left.bind (run row12112Orientation.signs 18 0x986286526598829692869285956286329271659882967283863282968673956286326532) = box12112_7_gram101_run0 :=
  box12112_7_gram101_run0_eq

def box12112_7_gram101 : Tree 12 := .close 18 0x986286526598829692869285956286329271659882967283863282968673956286326532
private theorem box12112_7_gram101_checked : box12112_7_gram101.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram100_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram101_run (by decide +kernel)

private def box12112_7_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram100_right.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12112_7_gram102_run0 : Option (Grid 12) := box12112_7_gram102_run0Rows.map Grid.ofRows
private theorem box12112_7_gram102_run0_eq : (box12112_7_gram100_right.bind (run row12112Orientation.signs 1 0x8673)) = box12112_7_gram102_run0 := by decide +kernel

private theorem box12112_7_gram102_run : box12112_7_gram100_right.bind (run row12112Orientation.signs 1 0x8673) = box12112_7_gram102_run0 :=
  box12112_7_gram102_run0_eq

private def box12112_7_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram102_run0 0 0 2 8 (-134803401766389) false).map Grid.toRows)
private def box12112_7_gram102_left : Option (Grid 12) := box12112_7_gram102_leftRows.map Grid.ofRows
private theorem box12112_7_gram102_left_eq : splitChild? row12112Orientation.signs box12112_7_gram102_run0 0 0 2 8 (-134803401766389) false = box12112_7_gram102_left := by decide +kernel

private def box12112_7_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram102_run0 0 0 2 8 (-134803401766389) true).map Grid.toRows)
private def box12112_7_gram102_right : Option (Grid 12) := box12112_7_gram102_rightRows.map Grid.ofRows
private theorem box12112_7_gram102_right_eq : splitChild? row12112Orientation.signs box12112_7_gram102_run0 0 0 2 8 (-134803401766389) true = box12112_7_gram102_right := by decide +kernel

private def box12112_7_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram102_left.bind (run row12112Orientation.signs 5 0x82969286863292717283))).map Grid.toRows)
private def box12112_7_gram103_run0 : Option (Grid 12) := box12112_7_gram103_run0Rows.map Grid.ofRows
private theorem box12112_7_gram103_run0_eq : (box12112_7_gram102_left.bind (run row12112Orientation.signs 5 0x82969286863292717283)) = box12112_7_gram103_run0 := by decide +kernel

private theorem box12112_7_gram103_run : box12112_7_gram102_left.bind (run row12112Orientation.signs 5 0x82969286863292717283) = box12112_7_gram103_run0 :=
  box12112_7_gram103_run0_eq

def box12112_7_gram103 : Tree 12 := .close 5 0x82969286863292717283
private theorem box12112_7_gram103_checked : box12112_7_gram103.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram102_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram103_run (by decide +kernel)

private theorem box12112_7_gram104_run : box12112_7_gram102_right.bind (run row12112Orientation.signs 0 0x0) = box12112_7_gram102_right :=
  run_from_zero row12112Orientation.signs 0 box12112_7_gram102_right

private def box12112_7_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram102_right 0 0 2 3 (62483031798634) false).map Grid.toRows)
private def box12112_7_gram104_left : Option (Grid 12) := box12112_7_gram104_leftRows.map Grid.ofRows
private theorem box12112_7_gram104_left_eq : splitChild? row12112Orientation.signs box12112_7_gram102_right 0 0 2 3 (62483031798634) false = box12112_7_gram104_left := by decide +kernel

private def box12112_7_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram102_right 0 0 2 3 (62483031798634) true).map Grid.toRows)
private def box12112_7_gram104_right : Option (Grid 12) := box12112_7_gram104_rightRows.map Grid.ofRows
private theorem box12112_7_gram104_right_eq : splitChild? row12112Orientation.signs box12112_7_gram102_right 0 0 2 3 (62483031798634) true = box12112_7_gram104_right := by decide +kernel

private def box12112_7_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram104_left.bind (run row12112Orientation.signs 14 0x95829562927190717132703290317283918393628632653281322130))).map Grid.toRows)
private def box12112_7_gram105_run0 : Option (Grid 12) := box12112_7_gram105_run0Rows.map Grid.ofRows
private theorem box12112_7_gram105_run0_eq : (box12112_7_gram104_left.bind (run row12112Orientation.signs 14 0x95829562927190717132703290317283918393628632653281322130)) = box12112_7_gram105_run0 := by decide +kernel

private theorem box12112_7_gram105_run : box12112_7_gram104_left.bind (run row12112Orientation.signs 14 0x95829562927190717132703290317283918393628632653281322130) = box12112_7_gram105_run0 :=
  box12112_7_gram105_run0_eq

private def box12112_7_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram105_run0 0 0 3 6 (-48054998304836) false).map Grid.toRows)
private def box12112_7_gram105_left : Option (Grid 12) := box12112_7_gram105_leftRows.map Grid.ofRows
private theorem box12112_7_gram105_left_eq : splitChild? row12112Orientation.signs box12112_7_gram105_run0 0 0 3 6 (-48054998304836) false = box12112_7_gram105_left := by decide +kernel

private def box12112_7_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram105_run0 0 0 3 6 (-48054998304836) true).map Grid.toRows)
private def box12112_7_gram105_right : Option (Grid 12) := box12112_7_gram105_rightRows.map Grid.ofRows
private theorem box12112_7_gram105_right_eq : splitChild? row12112Orientation.signs box12112_7_gram105_run0 0 0 3 6 (-48054998304836) true = box12112_7_gram105_right := by decide +kernel

private def box12112_7_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram105_left.bind (run row12112Orientation.signs 4 0x8296928595638632))).map Grid.toRows)
private def box12112_7_gram106_run0 : Option (Grid 12) := box12112_7_gram106_run0Rows.map Grid.ofRows
private theorem box12112_7_gram106_run0_eq : (box12112_7_gram105_left.bind (run row12112Orientation.signs 4 0x8296928595638632)) = box12112_7_gram106_run0 := by decide +kernel

private theorem box12112_7_gram106_run : box12112_7_gram105_left.bind (run row12112Orientation.signs 4 0x8296928595638632) = box12112_7_gram106_run0 :=
  box12112_7_gram106_run0_eq

def box12112_7_gram106 : Tree 12 := .close 4 0x8296928595638632
private theorem box12112_7_gram106_checked : box12112_7_gram106.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram105_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram106_run (by decide +kernel)

private def box12112_7_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram105_right.bind (run row12112Orientation.signs 17 0x52988296928692859563865265328690659853988673907395639362763265326032))).map Grid.toRows)
private def box12112_7_gram107_run0 : Option (Grid 12) := box12112_7_gram107_run0Rows.map Grid.ofRows
private theorem box12112_7_gram107_run0_eq : (box12112_7_gram105_right.bind (run row12112Orientation.signs 17 0x52988296928692859563865265328690659853988673907395639362763265326032)) = box12112_7_gram107_run0 := by decide +kernel

private theorem box12112_7_gram107_run : box12112_7_gram105_right.bind (run row12112Orientation.signs 17 0x52988296928692859563865265328690659853988673907395639362763265326032) = box12112_7_gram107_run0 :=
  box12112_7_gram107_run0_eq

def box12112_7_gram107 : Tree 12 := .close 17 0x52988296928692859563865265328690659853988673907395639362763265326032
private theorem box12112_7_gram107_checked : box12112_7_gram107.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram105_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram107_run (by decide +kernel)

def box12112_7_gram105 : Tree 12 := .split 14 0x95829562927190717132703290317283918393628632653281322130 3 6 (-48054998304836) box12112_7_gram106 box12112_7_gram107
private theorem box12112_7_gram105_checked : box12112_7_gram105.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram104_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram105_run box12112_7_gram105_left_eq box12112_7_gram105_right_eq box12112_7_gram106_checked box12112_7_gram107_checked

private def box12112_7_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram104_right.bind (run row12112Orientation.signs 21 0x986565938692958265829382956286529271659882969285728391839562936286326532813292712130))).map Grid.toRows)
private def box12112_7_gram108_run0 : Option (Grid 12) := box12112_7_gram108_run0Rows.map Grid.ofRows
private theorem box12112_7_gram108_run0_eq : (box12112_7_gram104_right.bind (run row12112Orientation.signs 21 0x986565938692958265829382956286529271659882969285728391839562936286326532813292712130)) = box12112_7_gram108_run0 := by decide +kernel

private theorem box12112_7_gram108_run : box12112_7_gram104_right.bind (run row12112Orientation.signs 21 0x986565938692958265829382956286529271659882969285728391839562936286326532813292712130) = box12112_7_gram108_run0 :=
  box12112_7_gram108_run0_eq

def box12112_7_gram108 : Tree 12 := .close 21 0x986565938692958265829382956286529271659882969285728391839562936286326532813292712130
private theorem box12112_7_gram108_checked : box12112_7_gram108.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram104_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram108_run (by decide +kernel)

def box12112_7_gram104 : Tree 12 := .split 0 0x0 2 3 (62483031798634) box12112_7_gram105 box12112_7_gram108
private theorem box12112_7_gram104_checked : box12112_7_gram104.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram102_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram104_run box12112_7_gram104_left_eq box12112_7_gram104_right_eq box12112_7_gram105_checked box12112_7_gram108_checked

def box12112_7_gram102 : Tree 12 := .split 1 0x8673 2 8 (-134803401766389) box12112_7_gram103 box12112_7_gram104
private theorem box12112_7_gram102_checked : box12112_7_gram102.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram100_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram102_run box12112_7_gram102_left_eq box12112_7_gram102_right_eq box12112_7_gram103_checked box12112_7_gram104_checked

def box12112_7_gram100 : Tree 12 := .split 5 0x92719172728372632130 3 6 (-60117885212983) box12112_7_gram101 box12112_7_gram102
private theorem box12112_7_gram100_checked : box12112_7_gram100.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram76_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram100_run box12112_7_gram100_left_eq box12112_7_gram100_right_eq box12112_7_gram101_checked box12112_7_gram102_checked

def box12112_7_gram76 : Tree 12 := .split 0 0x0 2 3 (47444141232409) box12112_7_gram77 box12112_7_gram100
private theorem box12112_7_gram76_checked : box12112_7_gram76.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram58_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram76_run box12112_7_gram76_left_eq box12112_7_gram76_right_eq box12112_7_gram77_checked box12112_7_gram100_checked

def box12112_7_gram58 : Tree 12 := .split 0 0x0 2 8 (-158290810099674) box12112_7_gram59 box12112_7_gram76
theorem box12112_7_gram58_checked : box12112_7_gram58.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram57_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram58_run box12112_7_gram58_left_eq box12112_7_gram58_right_eq box12112_7_gram59_checked box12112_7_gram76_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
