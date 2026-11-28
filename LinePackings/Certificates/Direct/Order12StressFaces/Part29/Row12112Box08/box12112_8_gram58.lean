module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box08.Bounds

/-! # Gram checks for row 12112 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_8_gram58_run : box12112_8_gram57_left.bind (run row12112Orientation.signs 0 0x0) = box12112_8_gram57_left :=
  run_from_zero row12112Orientation.signs 0 box12112_8_gram57_left

private def box12112_8_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram57_left 0 0 2 8 (-158563993521761) false).map Grid.toRows)
private def box12112_8_gram58_left : Option (Grid 12) := box12112_8_gram58_leftRows.map Grid.ofRows
private theorem box12112_8_gram58_left_eq : splitChild? row12112Orientation.signs box12112_8_gram57_left 0 0 2 8 (-158563993521761) false = box12112_8_gram58_left := by decide +kernel

private def box12112_8_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram57_left 0 0 2 8 (-158563993521761) true).map Grid.toRows)
private def box12112_8_gram58_right : Option (Grid 12) := box12112_8_gram58_rightRows.map Grid.ofRows
private theorem box12112_8_gram58_right_eq : splitChild? row12112Orientation.signs box12112_8_gram57_left 0 0 2 8 (-158563993521761) true = box12112_8_gram58_right := by decide +kernel

private theorem box12112_8_gram59_run : box12112_8_gram58_left.bind (run row12112Orientation.signs 0 0x0) = box12112_8_gram58_left :=
  run_from_zero row12112Orientation.signs 0 box12112_8_gram58_left

private def box12112_8_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram58_left 0 0 2 3 (47729622753570) false).map Grid.toRows)
private def box12112_8_gram59_left : Option (Grid 12) := box12112_8_gram59_leftRows.map Grid.ofRows
private theorem box12112_8_gram59_left_eq : splitChild? row12112Orientation.signs box12112_8_gram58_left 0 0 2 3 (47729622753570) false = box12112_8_gram59_left := by decide +kernel

private def box12112_8_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram58_left 0 0 2 3 (47729622753570) true).map Grid.toRows)
private def box12112_8_gram59_right : Option (Grid 12) := box12112_8_gram59_rightRows.map Grid.ofRows
private theorem box12112_8_gram59_right_eq : splitChild? row12112Orientation.signs box12112_8_gram58_left 0 0 2 3 (47729622753570) true = box12112_8_gram59_right := by decide +kernel

private def box12112_8_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram59_left.bind (run row12112Orientation.signs 4 0x7283863260322130))).map Grid.toRows)
private def box12112_8_gram60_run0 : Option (Grid 12) := box12112_8_gram60_run0Rows.map Grid.ofRows
private theorem box12112_8_gram60_run0_eq : (box12112_8_gram59_left.bind (run row12112Orientation.signs 4 0x7283863260322130)) = box12112_8_gram60_run0 := by decide +kernel

private theorem box12112_8_gram60_run : box12112_8_gram59_left.bind (run row12112Orientation.signs 4 0x7283863260322130) = box12112_8_gram60_run0 :=
  box12112_8_gram60_run0_eq

private def box12112_8_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram60_run0 0 0 3 6 (-59632418892745) false).map Grid.toRows)
private def box12112_8_gram60_left : Option (Grid 12) := box12112_8_gram60_leftRows.map Grid.ofRows
private theorem box12112_8_gram60_left_eq : splitChild? row12112Orientation.signs box12112_8_gram60_run0 0 0 3 6 (-59632418892745) false = box12112_8_gram60_left := by decide +kernel

private def box12112_8_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram60_run0 0 0 3 6 (-59632418892745) true).map Grid.toRows)
private def box12112_8_gram60_right : Option (Grid 12) := box12112_8_gram60_rightRows.map Grid.ofRows
private theorem box12112_8_gram60_right_eq : splitChild? row12112Orientation.signs box12112_8_gram60_run0 0 0 3 6 (-59632418892745) true = box12112_8_gram60_right := by decide +kernel

private def box12112_8_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram60_left.bind (run row12112Orientation.signs 5 0x76838673726386326532))).map Grid.toRows)
private def box12112_8_gram61_run0 : Option (Grid 12) := box12112_8_gram61_run0Rows.map Grid.ofRows
private theorem box12112_8_gram61_run0_eq : (box12112_8_gram60_left.bind (run row12112Orientation.signs 5 0x76838673726386326532)) = box12112_8_gram61_run0 := by decide +kernel

private theorem box12112_8_gram61_run : box12112_8_gram60_left.bind (run row12112Orientation.signs 5 0x76838673726386326532) = box12112_8_gram61_run0 :=
  box12112_8_gram61_run0_eq

private def box12112_8_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram61_run0 0 0 2 8 (-180336189125382) false).map Grid.toRows)
private def box12112_8_gram61_left : Option (Grid 12) := box12112_8_gram61_leftRows.map Grid.ofRows
private theorem box12112_8_gram61_left_eq : splitChild? row12112Orientation.signs box12112_8_gram61_run0 0 0 2 8 (-180336189125382) false = box12112_8_gram61_left := by decide +kernel

private def box12112_8_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram61_run0 0 0 2 8 (-180336189125382) true).map Grid.toRows)
private def box12112_8_gram61_right : Option (Grid 12) := box12112_8_gram61_rightRows.map Grid.ofRows
private theorem box12112_8_gram61_right_eq : splitChild? row12112Orientation.signs box12112_8_gram61_run0 0 0 2 8 (-180336189125382) true = box12112_8_gram61_right := by decide +kernel

private def box12112_8_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram61_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_8_gram62_run0 : Option (Grid 12) := box12112_8_gram62_run0Rows.map Grid.ofRows
private theorem box12112_8_gram62_run0_eq : (box12112_8_gram61_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_8_gram62_run0 := by decide +kernel

private theorem box12112_8_gram62_run : box12112_8_gram61_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_8_gram62_run0 :=
  box12112_8_gram62_run0_eq

def box12112_8_gram62 : Tree 12 := .close 1 0x8120
private theorem box12112_8_gram62_checked : box12112_8_gram62.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram61_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram62_run (by decide +kernel)

private def box12112_8_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram61_right.bind (run row12112Orientation.signs 11 0x92656593956353969365659393659582927192769286))).map Grid.toRows)
private def box12112_8_gram63_run0 : Option (Grid 12) := box12112_8_gram63_run0Rows.map Grid.ofRows
private theorem box12112_8_gram63_run0_eq : (box12112_8_gram61_right.bind (run row12112Orientation.signs 11 0x92656593956353969365659393659582927192769286)) = box12112_8_gram63_run0 := by decide +kernel

private theorem box12112_8_gram63_run : box12112_8_gram61_right.bind (run row12112Orientation.signs 11 0x92656593956353969365659393659582927192769286) = box12112_8_gram63_run0 :=
  box12112_8_gram63_run0_eq

def box12112_8_gram63 : Tree 12 := .close 11 0x92656593956353969365659393659582927192769286
private theorem box12112_8_gram63_checked : box12112_8_gram63.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram61_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram63_run (by decide +kernel)

def box12112_8_gram61 : Tree 12 := .split 5 0x76838673726386326532 2 8 (-180336189125382) box12112_8_gram62 box12112_8_gram63
private theorem box12112_8_gram61_checked : box12112_8_gram61.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram60_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram61_run box12112_8_gram61_left_eq box12112_8_gram61_right_eq box12112_8_gram62_checked box12112_8_gram63_checked

private def box12112_8_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram60_right.bind (run row12112Orientation.signs 5 0x75637683726365326130))).map Grid.toRows)
private def box12112_8_gram64_run0 : Option (Grid 12) := box12112_8_gram64_run0Rows.map Grid.ofRows
private theorem box12112_8_gram64_run0_eq : (box12112_8_gram60_right.bind (run row12112Orientation.signs 5 0x75637683726365326130)) = box12112_8_gram64_run0 := by decide +kernel

private theorem box12112_8_gram64_run : box12112_8_gram60_right.bind (run row12112Orientation.signs 5 0x75637683726365326130) = box12112_8_gram64_run0 :=
  box12112_8_gram64_run0_eq

private def box12112_8_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram64_run0 0 0 2 8 (-182007169120736) false).map Grid.toRows)
private def box12112_8_gram64_left : Option (Grid 12) := box12112_8_gram64_leftRows.map Grid.ofRows
private theorem box12112_8_gram64_left_eq : splitChild? row12112Orientation.signs box12112_8_gram64_run0 0 0 2 8 (-182007169120736) false = box12112_8_gram64_left := by decide +kernel

private def box12112_8_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram64_run0 0 0 2 8 (-182007169120736) true).map Grid.toRows)
private def box12112_8_gram64_right : Option (Grid 12) := box12112_8_gram64_rightRows.map Grid.ofRows
private theorem box12112_8_gram64_right_eq : splitChild? row12112Orientation.signs box12112_8_gram64_run0 0 0 2 8 (-182007169120736) true = box12112_8_gram64_right := by decide +kernel

private def box12112_8_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram64_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_8_gram65_run0 : Option (Grid 12) := box12112_8_gram65_run0Rows.map Grid.ofRows
private theorem box12112_8_gram65_run0_eq : (box12112_8_gram64_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_8_gram65_run0 := by decide +kernel

private theorem box12112_8_gram65_run : box12112_8_gram64_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_8_gram65_run0 :=
  box12112_8_gram65_run0_eq

def box12112_8_gram65 : Tree 12 := .close 1 0x8120
private theorem box12112_8_gram65_checked : box12112_8_gram65.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram64_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram65_run (by decide +kernel)

private theorem box12112_8_gram66_run : box12112_8_gram64_right.bind (run row12112Orientation.signs 0 0x0) = box12112_8_gram64_right :=
  run_from_zero row12112Orientation.signs 0 box12112_8_gram64_right

private def box12112_8_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram64_right 0 0 2 3 (32817281340740) false).map Grid.toRows)
private def box12112_8_gram66_left : Option (Grid 12) := box12112_8_gram66_leftRows.map Grid.ofRows
private theorem box12112_8_gram66_left_eq : splitChild? row12112Orientation.signs box12112_8_gram64_right 0 0 2 3 (32817281340740) false = box12112_8_gram66_left := by decide +kernel

private def box12112_8_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram64_right 0 0 2 3 (32817281340740) true).map Grid.toRows)
private def box12112_8_gram66_right : Option (Grid 12) := box12112_8_gram66_rightRows.map Grid.ofRows
private theorem box12112_8_gram66_right_eq : splitChild? row12112Orientation.signs box12112_8_gram64_right 0 0 2 3 (32817281340740) true = box12112_8_gram66_right := by decide +kernel

private def box12112_8_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram66_left.bind (run row12112Orientation.signs 6 0x958272857283753292712130))).map Grid.toRows)
private def box12112_8_gram67_run0 : Option (Grid 12) := box12112_8_gram67_run0Rows.map Grid.ofRows
private theorem box12112_8_gram67_run0_eq : (box12112_8_gram66_left.bind (run row12112Orientation.signs 6 0x958272857283753292712130)) = box12112_8_gram67_run0 := by decide +kernel

private theorem box12112_8_gram67_run : box12112_8_gram66_left.bind (run row12112Orientation.signs 6 0x958272857283753292712130) = box12112_8_gram67_run0 :=
  box12112_8_gram67_run0_eq

private def box12112_8_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram67_run0 0 0 3 6 (-47583202364906) false).map Grid.toRows)
private def box12112_8_gram67_left : Option (Grid 12) := box12112_8_gram67_leftRows.map Grid.ofRows
private theorem box12112_8_gram67_left_eq : splitChild? row12112Orientation.signs box12112_8_gram67_run0 0 0 3 6 (-47583202364906) false = box12112_8_gram67_left := by decide +kernel

private def box12112_8_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram67_run0 0 0 3 6 (-47583202364906) true).map Grid.toRows)
private def box12112_8_gram67_right : Option (Grid 12) := box12112_8_gram67_rightRows.map Grid.ofRows
private theorem box12112_8_gram67_right_eq : splitChild? row12112Orientation.signs box12112_8_gram67_run0 0 0 3 6 (-47583202364906) true = box12112_8_gram67_right := by decide +kernel

private def box12112_8_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram67_left.bind (run row12112Orientation.signs 6 0x928686959285956393626532))).map Grid.toRows)
private def box12112_8_gram68_run0 : Option (Grid 12) := box12112_8_gram68_run0Rows.map Grid.ofRows
private theorem box12112_8_gram68_run0_eq : (box12112_8_gram67_left.bind (run row12112Orientation.signs 6 0x928686959285956393626532)) = box12112_8_gram68_run0 := by decide +kernel

private theorem box12112_8_gram68_run : box12112_8_gram67_left.bind (run row12112Orientation.signs 6 0x928686959285956393626532) = box12112_8_gram68_run0 :=
  box12112_8_gram68_run0_eq

def box12112_8_gram68 : Tree 12 := .close 6 0x928686959285956393626532
private theorem box12112_8_gram68_checked : box12112_8_gram68.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram67_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram68_run (by decide +kernel)

private def box12112_8_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram67_right.bind (run row12112Orientation.signs 3 0x936265326132))).map Grid.toRows)
private def box12112_8_gram69_run0 : Option (Grid 12) := box12112_8_gram69_run0Rows.map Grid.ofRows
private theorem box12112_8_gram69_run0_eq : (box12112_8_gram67_right.bind (run row12112Orientation.signs 3 0x936265326132)) = box12112_8_gram69_run0 := by decide +kernel

private theorem box12112_8_gram69_run : box12112_8_gram67_right.bind (run row12112Orientation.signs 3 0x936265326132) = box12112_8_gram69_run0 :=
  box12112_8_gram69_run0_eq

private def box12112_8_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram69_run0 0 0 2 8 (-170285581321249) false).map Grid.toRows)
private def box12112_8_gram69_left : Option (Grid 12) := box12112_8_gram69_leftRows.map Grid.ofRows
private theorem box12112_8_gram69_left_eq : splitChild? row12112Orientation.signs box12112_8_gram69_run0 0 0 2 8 (-170285581321249) false = box12112_8_gram69_left := by decide +kernel

private def box12112_8_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram69_run0 0 0 2 8 (-170285581321249) true).map Grid.toRows)
private def box12112_8_gram69_right : Option (Grid 12) := box12112_8_gram69_rightRows.map Grid.ofRows
private theorem box12112_8_gram69_right_eq : splitChild? row12112Orientation.signs box12112_8_gram69_run0 0 0 2 8 (-170285581321249) true = box12112_8_gram69_right := by decide +kernel

private def box12112_8_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram69_left.bind (run row12112Orientation.signs 17 0x31203296928686732163769192719761619771969176713276837283918386328132))).map Grid.toRows)
private def box12112_8_gram70_run0 : Option (Grid 12) := box12112_8_gram70_run0Rows.map Grid.ofRows
private theorem box12112_8_gram70_run0_eq : (box12112_8_gram69_left.bind (run row12112Orientation.signs 17 0x31203296928686732163769192719761619771969176713276837283918386328132)) = box12112_8_gram70_run0 := by decide +kernel

private theorem box12112_8_gram70_run : box12112_8_gram69_left.bind (run row12112Orientation.signs 17 0x31203296928686732163769192719761619771969176713276837283918386328132) = box12112_8_gram70_run0 :=
  box12112_8_gram70_run0_eq

def box12112_8_gram70 : Tree 12 := .close 17 0x31203296928686732163769192719761619771969176713276837283918386328132
private theorem box12112_8_gram70_checked : box12112_8_gram70.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram69_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram70_run (by decide +kernel)

private def box12112_8_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram69_right.bind (run row12112Orientation.signs 4 0x7285753292868652))).map Grid.toRows)
private def box12112_8_gram71_run0 : Option (Grid 12) := box12112_8_gram71_run0Rows.map Grid.ofRows
private theorem box12112_8_gram71_run0_eq : (box12112_8_gram69_right.bind (run row12112Orientation.signs 4 0x7285753292868652)) = box12112_8_gram71_run0 := by decide +kernel

private theorem box12112_8_gram71_run : box12112_8_gram69_right.bind (run row12112Orientation.signs 4 0x7285753292868652) = box12112_8_gram71_run0 :=
  box12112_8_gram71_run0_eq

private def box12112_8_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram71_run0 0 0 2 3 (25361110634325) false).map Grid.toRows)
private def box12112_8_gram71_left : Option (Grid 12) := box12112_8_gram71_leftRows.map Grid.ofRows
private theorem box12112_8_gram71_left_eq : splitChild? row12112Orientation.signs box12112_8_gram71_run0 0 0 2 3 (25361110634325) false = box12112_8_gram71_left := by decide +kernel

private def box12112_8_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram71_run0 0 0 2 3 (25361110634325) true).map Grid.toRows)
private def box12112_8_gram71_right : Option (Grid 12) := box12112_8_gram71_rightRows.map Grid.ofRows
private theorem box12112_8_gram71_right_eq : splitChild? row12112Orientation.signs box12112_8_gram71_run0 0 0 2 3 (25361110634325) true = box12112_8_gram71_right := by decide +kernel

private def box12112_8_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram71_left.bind (run row12112Orientation.signs 14 0x32969286869393629271927691767683728391728632713261322130))).map Grid.toRows)
private def box12112_8_gram72_run0 : Option (Grid 12) := box12112_8_gram72_run0Rows.map Grid.ofRows
private theorem box12112_8_gram72_run0_eq : (box12112_8_gram71_left.bind (run row12112Orientation.signs 14 0x32969286869393629271927691767683728391728632713261322130)) = box12112_8_gram72_run0 := by decide +kernel

private theorem box12112_8_gram72_run : box12112_8_gram71_left.bind (run row12112Orientation.signs 14 0x32969286869393629271927691767683728391728632713261322130) = box12112_8_gram72_run0 :=
  box12112_8_gram72_run0_eq

def box12112_8_gram72 : Tree 12 := .close 14 0x32969286869393629271927691767683728391728632713261322130
private theorem box12112_8_gram72_checked : box12112_8_gram72.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram71_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram72_run (by decide +kernel)

private def box12112_8_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram71_right.bind (run row12112Orientation.signs 6 0x928686939263936292712130))).map Grid.toRows)
private def box12112_8_gram73_run0 : Option (Grid 12) := box12112_8_gram73_run0Rows.map Grid.ofRows
private theorem box12112_8_gram73_run0_eq : (box12112_8_gram71_right.bind (run row12112Orientation.signs 6 0x928686939263936292712130)) = box12112_8_gram73_run0 := by decide +kernel

private theorem box12112_8_gram73_run : box12112_8_gram71_right.bind (run row12112Orientation.signs 6 0x928686939263936292712130) = box12112_8_gram73_run0 :=
  box12112_8_gram73_run0_eq

def box12112_8_gram73 : Tree 12 := .close 6 0x928686939263936292712130
private theorem box12112_8_gram73_checked : box12112_8_gram73.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram71_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram73_run (by decide +kernel)

def box12112_8_gram71 : Tree 12 := .split 4 0x7285753292868652 2 3 (25361110634325) box12112_8_gram72 box12112_8_gram73
private theorem box12112_8_gram71_checked : box12112_8_gram71.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram69_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram71_run box12112_8_gram71_left_eq box12112_8_gram71_right_eq box12112_8_gram72_checked box12112_8_gram73_checked

def box12112_8_gram69 : Tree 12 := .split 3 0x936265326132 2 8 (-170285581321249) box12112_8_gram70 box12112_8_gram71
private theorem box12112_8_gram69_checked : box12112_8_gram69.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram67_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram69_run box12112_8_gram69_left_eq box12112_8_gram69_right_eq box12112_8_gram70_checked box12112_8_gram71_checked

def box12112_8_gram67 : Tree 12 := .split 6 0x958272857283753292712130 3 6 (-47583202364906) box12112_8_gram68 box12112_8_gram69
private theorem box12112_8_gram67_checked : box12112_8_gram67.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram66_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram67_run box12112_8_gram67_left_eq box12112_8_gram67_right_eq box12112_8_gram68_checked box12112_8_gram69_checked

private def box12112_8_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram66_right.bind (run row12112Orientation.signs 7 0x8296928692639362863292712130))).map Grid.toRows)
private def box12112_8_gram74_run0 : Option (Grid 12) := box12112_8_gram74_run0Rows.map Grid.ofRows
private theorem box12112_8_gram74_run0_eq : (box12112_8_gram66_right.bind (run row12112Orientation.signs 7 0x8296928692639362863292712130)) = box12112_8_gram74_run0 := by decide +kernel

private theorem box12112_8_gram74_run : box12112_8_gram66_right.bind (run row12112Orientation.signs 7 0x8296928692639362863292712130) = box12112_8_gram74_run0 :=
  box12112_8_gram74_run0_eq

def box12112_8_gram74 : Tree 12 := .close 7 0x8296928692639362863292712130
private theorem box12112_8_gram74_checked : box12112_8_gram74.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram66_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram74_run (by decide +kernel)

def box12112_8_gram66 : Tree 12 := .split 0 0x0 2 3 (32817281340740) box12112_8_gram67 box12112_8_gram74
private theorem box12112_8_gram66_checked : box12112_8_gram66.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram64_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram66_run box12112_8_gram66_left_eq box12112_8_gram66_right_eq box12112_8_gram67_checked box12112_8_gram74_checked

def box12112_8_gram64 : Tree 12 := .split 5 0x75637683726365326130 2 8 (-182007169120736) box12112_8_gram65 box12112_8_gram66
private theorem box12112_8_gram64_checked : box12112_8_gram64.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram60_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram64_run box12112_8_gram64_left_eq box12112_8_gram64_right_eq box12112_8_gram65_checked box12112_8_gram66_checked

def box12112_8_gram60 : Tree 12 := .split 4 0x7283863260322130 3 6 (-59632418892745) box12112_8_gram61 box12112_8_gram64
private theorem box12112_8_gram60_checked : box12112_8_gram60.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram59_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram60_run box12112_8_gram60_left_eq box12112_8_gram60_right_eq box12112_8_gram61_checked box12112_8_gram64_checked

private def box12112_8_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram59_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_8_gram75_run0 : Option (Grid 12) := box12112_8_gram75_run0Rows.map Grid.ofRows
private theorem box12112_8_gram75_run0_eq : (box12112_8_gram59_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_8_gram75_run0 := by decide +kernel

private theorem box12112_8_gram75_run : box12112_8_gram59_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_8_gram75_run0 :=
  box12112_8_gram75_run0_eq

def box12112_8_gram75 : Tree 12 := .close 1 0x8032
private theorem box12112_8_gram75_checked : box12112_8_gram75.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram59_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram75_run (by decide +kernel)

def box12112_8_gram59 : Tree 12 := .split 0 0x0 2 3 (47729622753570) box12112_8_gram60 box12112_8_gram75
private theorem box12112_8_gram59_checked : box12112_8_gram59.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram58_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram59_run box12112_8_gram59_left_eq box12112_8_gram59_right_eq box12112_8_gram60_checked box12112_8_gram75_checked

private theorem box12112_8_gram76_run : box12112_8_gram58_right.bind (run row12112Orientation.signs 0 0x0) = box12112_8_gram58_right :=
  run_from_zero row12112Orientation.signs 0 box12112_8_gram58_right

private def box12112_8_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram58_right 0 0 2 3 (47729622753570) false).map Grid.toRows)
private def box12112_8_gram76_left : Option (Grid 12) := box12112_8_gram76_leftRows.map Grid.ofRows
private theorem box12112_8_gram76_left_eq : splitChild? row12112Orientation.signs box12112_8_gram58_right 0 0 2 3 (47729622753570) false = box12112_8_gram76_left := by decide +kernel

private def box12112_8_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram58_right 0 0 2 3 (47729622753570) true).map Grid.toRows)
private def box12112_8_gram76_right : Option (Grid 12) := box12112_8_gram76_rightRows.map Grid.ofRows
private theorem box12112_8_gram76_right_eq : splitChild? row12112Orientation.signs box12112_8_gram58_right 0 0 2 3 (47729622753570) true = box12112_8_gram76_right := by decide +kernel

private def box12112_8_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram76_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_8_gram77_run0 : Option (Grid 12) := box12112_8_gram77_run0Rows.map Grid.ofRows
private theorem box12112_8_gram77_run0_eq : (box12112_8_gram76_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_8_gram77_run0 := by decide +kernel

private theorem box12112_8_gram77_run : box12112_8_gram76_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_8_gram77_run0 :=
  box12112_8_gram77_run0_eq

private def box12112_8_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram77_run0 0 0 3 6 (-59632418892745) false).map Grid.toRows)
private def box12112_8_gram77_left : Option (Grid 12) := box12112_8_gram77_leftRows.map Grid.ofRows
private theorem box12112_8_gram77_left_eq : splitChild? row12112Orientation.signs box12112_8_gram77_run0 0 0 3 6 (-59632418892745) false = box12112_8_gram77_left := by decide +kernel

private def box12112_8_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram77_run0 0 0 3 6 (-59632418892745) true).map Grid.toRows)
private def box12112_8_gram77_right : Option (Grid 12) := box12112_8_gram77_rightRows.map Grid.ofRows
private theorem box12112_8_gram77_right_eq : splitChild? row12112Orientation.signs box12112_8_gram77_run0 0 0 3 6 (-59632418892745) true = box12112_8_gram77_right := by decide +kernel

private def box12112_8_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram77_left.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_8_gram78_run0 : Option (Grid 12) := box12112_8_gram78_run0Rows.map Grid.ofRows
private theorem box12112_8_gram78_run0_eq : (box12112_8_gram77_left.bind (run row12112Orientation.signs 1 0x7263)) = box12112_8_gram78_run0 := by decide +kernel

private theorem box12112_8_gram78_run : box12112_8_gram77_left.bind (run row12112Orientation.signs 1 0x7263) = box12112_8_gram78_run0 :=
  box12112_8_gram78_run0_eq

private def box12112_8_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram78_run0 0 0 2 8 (-135120817922786) false).map Grid.toRows)
private def box12112_8_gram78_left : Option (Grid 12) := box12112_8_gram78_leftRows.map Grid.ofRows
private theorem box12112_8_gram78_left_eq : splitChild? row12112Orientation.signs box12112_8_gram78_run0 0 0 2 8 (-135120817922786) false = box12112_8_gram78_left := by decide +kernel

private def box12112_8_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram78_run0 0 0 2 8 (-135120817922786) true).map Grid.toRows)
private def box12112_8_gram78_right : Option (Grid 12) := box12112_8_gram78_rightRows.map Grid.ofRows
private theorem box12112_8_gram78_right_eq : splitChild? row12112Orientation.signs box12112_8_gram78_run0 0 0 2 8 (-135120817922786) true = box12112_8_gram78_right := by decide +kernel

private def box12112_8_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram78_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_8_gram79_run0 : Option (Grid 12) := box12112_8_gram79_run0Rows.map Grid.ofRows
private theorem box12112_8_gram79_run0_eq : (box12112_8_gram78_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_8_gram79_run0 := by decide +kernel

private theorem box12112_8_gram79_run : box12112_8_gram78_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_8_gram79_run0 :=
  box12112_8_gram79_run0_eq

private def box12112_8_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram79_run0 0 0 2 3 (32817281340740) false).map Grid.toRows)
private def box12112_8_gram79_left : Option (Grid 12) := box12112_8_gram79_leftRows.map Grid.ofRows
private theorem box12112_8_gram79_left_eq : splitChild? row12112Orientation.signs box12112_8_gram79_run0 0 0 2 3 (32817281340740) false = box12112_8_gram79_left := by decide +kernel

private def box12112_8_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram79_run0 0 0 2 3 (32817281340740) true).map Grid.toRows)
private def box12112_8_gram79_right : Option (Grid 12) := box12112_8_gram79_rightRows.map Grid.ofRows
private theorem box12112_8_gram79_right_eq : splitChild? row12112Orientation.signs box12112_8_gram79_run0 0 0 2 3 (32817281340740) true = box12112_8_gram79_right := by decide +kernel

private def box12112_8_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram79_left.bind (run row12112Orientation.signs 5 0x95829271728386322130))).map Grid.toRows)
private def box12112_8_gram80_run0 : Option (Grid 12) := box12112_8_gram80_run0Rows.map Grid.ofRows
private theorem box12112_8_gram80_run0_eq : (box12112_8_gram79_left.bind (run row12112Orientation.signs 5 0x95829271728386322130)) = box12112_8_gram80_run0 := by decide +kernel

private theorem box12112_8_gram80_run : box12112_8_gram79_left.bind (run row12112Orientation.signs 5 0x95829271728386322130) = box12112_8_gram80_run0 :=
  box12112_8_gram80_run0_eq

private def box12112_8_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram80_run0 0 0 3 6 (-71681635420584) false).map Grid.toRows)
private def box12112_8_gram80_left : Option (Grid 12) := box12112_8_gram80_leftRows.map Grid.ofRows
private theorem box12112_8_gram80_left_eq : splitChild? row12112Orientation.signs box12112_8_gram80_run0 0 0 3 6 (-71681635420584) false = box12112_8_gram80_left := by decide +kernel

private def box12112_8_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram80_run0 0 0 3 6 (-71681635420584) true).map Grid.toRows)
private def box12112_8_gram80_right : Option (Grid 12) := box12112_8_gram80_rightRows.map Grid.ofRows
private theorem box12112_8_gram80_right_eq : splitChild? row12112Orientation.signs box12112_8_gram80_run0 0 0 3 6 (-71681635420584) true = box12112_8_gram80_right := by decide +kernel

private def box12112_8_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram80_left.bind (run row12112Orientation.signs 5 0x92868695928595636532))).map Grid.toRows)
private def box12112_8_gram81_run0 : Option (Grid 12) := box12112_8_gram81_run0Rows.map Grid.ofRows
private theorem box12112_8_gram81_run0_eq : (box12112_8_gram80_left.bind (run row12112Orientation.signs 5 0x92868695928595636532)) = box12112_8_gram81_run0 := by decide +kernel

private theorem box12112_8_gram81_run : box12112_8_gram80_left.bind (run row12112Orientation.signs 5 0x92868695928595636532) = box12112_8_gram81_run0 :=
  box12112_8_gram81_run0_eq

def box12112_8_gram81 : Tree 12 := .close 5 0x92868695928595636532
private theorem box12112_8_gram81_checked : box12112_8_gram81.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram80_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram81_run (by decide +kernel)

private def box12112_8_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram80_right.bind (run row12112Orientation.signs 6 0x928686959285956393626532))).map Grid.toRows)
private def box12112_8_gram82_run0 : Option (Grid 12) := box12112_8_gram82_run0Rows.map Grid.ofRows
private theorem box12112_8_gram82_run0_eq : (box12112_8_gram80_right.bind (run row12112Orientation.signs 6 0x928686959285956393626532)) = box12112_8_gram82_run0 := by decide +kernel

private theorem box12112_8_gram82_run : box12112_8_gram80_right.bind (run row12112Orientation.signs 6 0x928686959285956393626532) = box12112_8_gram82_run0 :=
  box12112_8_gram82_run0_eq

def box12112_8_gram82 : Tree 12 := .close 6 0x928686959285956393626532
private theorem box12112_8_gram82_checked : box12112_8_gram82.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram80_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram82_run (by decide +kernel)

def box12112_8_gram80 : Tree 12 := .split 5 0x95829271728386322130 3 6 (-71681635420584) box12112_8_gram81 box12112_8_gram82
private theorem box12112_8_gram80_checked : box12112_8_gram80.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram79_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram80_run box12112_8_gram80_left_eq box12112_8_gram80_right_eq box12112_8_gram81_checked box12112_8_gram82_checked

private def box12112_8_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram79_right.bind (run row12112Orientation.signs 11 0x92868695928595639582956293628632653292712130))).map Grid.toRows)
private def box12112_8_gram83_run0 : Option (Grid 12) := box12112_8_gram83_run0Rows.map Grid.ofRows
private theorem box12112_8_gram83_run0_eq : (box12112_8_gram79_right.bind (run row12112Orientation.signs 11 0x92868695928595639582956293628632653292712130)) = box12112_8_gram83_run0 := by decide +kernel

private theorem box12112_8_gram83_run : box12112_8_gram79_right.bind (run row12112Orientation.signs 11 0x92868695928595639582956293628632653292712130) = box12112_8_gram83_run0 :=
  box12112_8_gram83_run0_eq

def box12112_8_gram83 : Tree 12 := .close 11 0x92868695928595639582956293628632653292712130
private theorem box12112_8_gram83_checked : box12112_8_gram83.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram79_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram83_run (by decide +kernel)

def box12112_8_gram79 : Tree 12 := .split 1 0x7283 2 3 (32817281340740) box12112_8_gram80 box12112_8_gram83
private theorem box12112_8_gram79_checked : box12112_8_gram79.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram78_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram79_run box12112_8_gram79_left_eq box12112_8_gram79_right_eq box12112_8_gram80_checked box12112_8_gram83_checked

private def box12112_8_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram78_right.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_8_gram84_run0 : Option (Grid 12) := box12112_8_gram84_run0Rows.map Grid.ofRows
private theorem box12112_8_gram84_run0_eq : (box12112_8_gram78_right.bind (run row12112Orientation.signs 1 0x7283)) = box12112_8_gram84_run0 := by decide +kernel

private theorem box12112_8_gram84_run : box12112_8_gram78_right.bind (run row12112Orientation.signs 1 0x7283) = box12112_8_gram84_run0 :=
  box12112_8_gram84_run0_eq

private def box12112_8_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram84_run0 0 0 2 3 (32817281340740) false).map Grid.toRows)
private def box12112_8_gram84_left : Option (Grid 12) := box12112_8_gram84_leftRows.map Grid.ofRows
private theorem box12112_8_gram84_left_eq : splitChild? row12112Orientation.signs box12112_8_gram84_run0 0 0 2 3 (32817281340740) false = box12112_8_gram84_left := by decide +kernel

private def box12112_8_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram84_run0 0 0 2 3 (32817281340740) true).map Grid.toRows)
private def box12112_8_gram84_right : Option (Grid 12) := box12112_8_gram84_rightRows.map Grid.ofRows
private theorem box12112_8_gram84_right_eq : splitChild? row12112Orientation.signs box12112_8_gram84_run0 0 0 2 3 (32817281340740) true = box12112_8_gram84_right := by decide +kernel

private def box12112_8_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram84_left.bind (run row12112Orientation.signs 24 0x829692869285869295628652659892859563653265985398956395829362653292859563538293628632653292712130))).map Grid.toRows)
private def box12112_8_gram85_run0 : Option (Grid 12) := box12112_8_gram85_run0Rows.map Grid.ofRows
private theorem box12112_8_gram85_run0_eq : (box12112_8_gram84_left.bind (run row12112Orientation.signs 24 0x829692869285869295628652659892859563653265985398956395829362653292859563538293628632653292712130)) = box12112_8_gram85_run0 := by decide +kernel

private theorem box12112_8_gram85_run : box12112_8_gram84_left.bind (run row12112Orientation.signs 24 0x829692869285869295628652659892859563653265985398956395829362653292859563538293628632653292712130) = box12112_8_gram85_run0 :=
  box12112_8_gram85_run0_eq

def box12112_8_gram85 : Tree 12 := .close 24 0x829692869285869295628652659892859563653265985398956395829362653292859563538293628632653292712130
private theorem box12112_8_gram85_checked : box12112_8_gram85.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram84_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram85_run (by decide +kernel)

private def box12112_8_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram84_right.bind (run row12112Orientation.signs 11 0x82969285956395829562926393628632653292712130))).map Grid.toRows)
private def box12112_8_gram86_run0 : Option (Grid 12) := box12112_8_gram86_run0Rows.map Grid.ofRows
private theorem box12112_8_gram86_run0_eq : (box12112_8_gram84_right.bind (run row12112Orientation.signs 11 0x82969285956395829562926393628632653292712130)) = box12112_8_gram86_run0 := by decide +kernel

private theorem box12112_8_gram86_run : box12112_8_gram84_right.bind (run row12112Orientation.signs 11 0x82969285956395829562926393628632653292712130) = box12112_8_gram86_run0 :=
  box12112_8_gram86_run0_eq

def box12112_8_gram86 : Tree 12 := .close 11 0x82969285956395829562926393628632653292712130
private theorem box12112_8_gram86_checked : box12112_8_gram86.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram84_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram86_run (by decide +kernel)

def box12112_8_gram84 : Tree 12 := .split 1 0x7283 2 3 (32817281340740) box12112_8_gram85 box12112_8_gram86
private theorem box12112_8_gram84_checked : box12112_8_gram84.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram78_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram84_run box12112_8_gram84_left_eq box12112_8_gram84_right_eq box12112_8_gram85_checked box12112_8_gram86_checked

def box12112_8_gram78 : Tree 12 := .split 1 0x7263 2 8 (-135120817922786) box12112_8_gram79 box12112_8_gram84
private theorem box12112_8_gram78_checked : box12112_8_gram78.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram77_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram78_run box12112_8_gram78_left_eq box12112_8_gram78_right_eq box12112_8_gram79_checked box12112_8_gram84_checked

private def box12112_8_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram77_right.bind (run row12112Orientation.signs 3 0x726365326130))).map Grid.toRows)
private def box12112_8_gram87_run0 : Option (Grid 12) := box12112_8_gram87_run0Rows.map Grid.ofRows
private theorem box12112_8_gram87_run0_eq : (box12112_8_gram77_right.bind (run row12112Orientation.signs 3 0x726365326130)) = box12112_8_gram87_run0 := by decide +kernel

private theorem box12112_8_gram87_run : box12112_8_gram77_right.bind (run row12112Orientation.signs 3 0x726365326130) = box12112_8_gram87_run0 :=
  box12112_8_gram87_run0_eq

private def box12112_8_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram87_run0 0 0 2 8 (-135120817922786) false).map Grid.toRows)
private def box12112_8_gram87_left : Option (Grid 12) := box12112_8_gram87_leftRows.map Grid.ofRows
private theorem box12112_8_gram87_left_eq : splitChild? row12112Orientation.signs box12112_8_gram87_run0 0 0 2 8 (-135120817922786) false = box12112_8_gram87_left := by decide +kernel

private def box12112_8_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram87_run0 0 0 2 8 (-135120817922786) true).map Grid.toRows)
private def box12112_8_gram87_right : Option (Grid 12) := box12112_8_gram87_rightRows.map Grid.ofRows
private theorem box12112_8_gram87_right_eq : splitChild? row12112Orientation.signs box12112_8_gram87_run0 0 0 2 8 (-135120817922786) true = box12112_8_gram87_right := by decide +kernel

private def box12112_8_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram87_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_8_gram88_run0 : Option (Grid 12) := box12112_8_gram88_run0Rows.map Grid.ofRows
private theorem box12112_8_gram88_run0_eq : (box12112_8_gram87_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_8_gram88_run0 := by decide +kernel

private theorem box12112_8_gram88_run : box12112_8_gram87_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_8_gram88_run0 :=
  box12112_8_gram88_run0_eq

private def box12112_8_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram88_run0 0 0 2 3 (32817281340740) false).map Grid.toRows)
private def box12112_8_gram88_left : Option (Grid 12) := box12112_8_gram88_leftRows.map Grid.ofRows
private theorem box12112_8_gram88_left_eq : splitChild? row12112Orientation.signs box12112_8_gram88_run0 0 0 2 3 (32817281340740) false = box12112_8_gram88_left := by decide +kernel

private def box12112_8_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram88_run0 0 0 2 3 (32817281340740) true).map Grid.toRows)
private def box12112_8_gram88_right : Option (Grid 12) := box12112_8_gram88_rightRows.map Grid.ofRows
private theorem box12112_8_gram88_right_eq : splitChild? row12112Orientation.signs box12112_8_gram88_run0 0 0 2 3 (32817281340740) true = box12112_8_gram88_right := by decide +kernel

private def box12112_8_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram88_left.bind (run row12112Orientation.signs 6 0x958292717283865265322130))).map Grid.toRows)
private def box12112_8_gram89_run0 : Option (Grid 12) := box12112_8_gram89_run0Rows.map Grid.ofRows
private theorem box12112_8_gram89_run0_eq : (box12112_8_gram88_left.bind (run row12112Orientation.signs 6 0x958292717283865265322130)) = box12112_8_gram89_run0 := by decide +kernel

private theorem box12112_8_gram89_run : box12112_8_gram88_left.bind (run row12112Orientation.signs 6 0x958292717283865265322130) = box12112_8_gram89_run0 :=
  box12112_8_gram89_run0_eq

private def box12112_8_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram89_run0 0 0 3 6 (-47583202364906) false).map Grid.toRows)
private def box12112_8_gram89_left : Option (Grid 12) := box12112_8_gram89_leftRows.map Grid.ofRows
private theorem box12112_8_gram89_left_eq : splitChild? row12112Orientation.signs box12112_8_gram89_run0 0 0 3 6 (-47583202364906) false = box12112_8_gram89_left := by decide +kernel

private def box12112_8_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram89_run0 0 0 3 6 (-47583202364906) true).map Grid.toRows)
private def box12112_8_gram89_right : Option (Grid 12) := box12112_8_gram89_rightRows.map Grid.ofRows
private theorem box12112_8_gram89_right_eq : splitChild? row12112Orientation.signs box12112_8_gram89_run0 0 0 3 6 (-47583202364906) true = box12112_8_gram89_right := by decide +kernel

private def box12112_8_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram89_left.bind (run row12112Orientation.signs 7 0x6532659853989563936286326532))).map Grid.toRows)
private def box12112_8_gram90_run0 : Option (Grid 12) := box12112_8_gram90_run0Rows.map Grid.ofRows
private theorem box12112_8_gram90_run0_eq : (box12112_8_gram89_left.bind (run row12112Orientation.signs 7 0x6532659853989563936286326532)) = box12112_8_gram90_run0 := by decide +kernel

private theorem box12112_8_gram90_run : box12112_8_gram89_left.bind (run row12112Orientation.signs 7 0x6532659853989563936286326532) = box12112_8_gram90_run0 :=
  box12112_8_gram90_run0_eq

def box12112_8_gram90 : Tree 12 := .close 7 0x6532659853989563936286326532
private theorem box12112_8_gram90_checked : box12112_8_gram90.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram89_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram90_run (by decide +kernel)

private def box12112_8_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram89_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b173b263b372b2767683936286326532))).map Grid.toRows)
private def box12112_8_gram91_run0 : Option (Grid 12) := box12112_8_gram91_run0Rows.map Grid.ofRows
private theorem box12112_8_gram91_run0_eq : (box12112_8_gram89_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b173b263b372b2767683936286326532)) = box12112_8_gram91_run0 := by decide +kernel

private theorem box12112_8_gram91_run : box12112_8_gram89_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b173b263b372b2767683936286326532) = box12112_8_gram91_run0 :=
  box12112_8_gram91_run0_eq

private def box12112_8_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram91_run0 0 0 2 8 (-146842405722274) false).map Grid.toRows)
private def box12112_8_gram91_left : Option (Grid 12) := box12112_8_gram91_leftRows.map Grid.ofRows
private theorem box12112_8_gram91_left_eq : splitChild? row12112Orientation.signs box12112_8_gram91_run0 0 0 2 8 (-146842405722274) false = box12112_8_gram91_left := by decide +kernel

private def box12112_8_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram91_run0 0 0 2 8 (-146842405722274) true).map Grid.toRows)
private def box12112_8_gram91_right : Option (Grid 12) := box12112_8_gram91_rightRows.map Grid.ofRows
private theorem box12112_8_gram91_right_eq : splitChild? row12112Orientation.signs box12112_8_gram91_run0 0 0 2 8 (-146842405722274) true = box12112_8_gram91_right := by decide +kernel

private def box12112_8_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram91_left.bind (run row12112Orientation.signs 15 0xb194b963b9729172b962b132b2639263b372928393659582928672838632))).map Grid.toRows)
private def box12112_8_gram92_run0 : Option (Grid 12) := box12112_8_gram92_run0Rows.map Grid.ofRows
private theorem box12112_8_gram92_run0_eq : (box12112_8_gram91_left.bind (run row12112Orientation.signs 15 0xb194b963b9729172b962b132b2639263b372928393659582928672838632)) = box12112_8_gram92_run0 := by decide +kernel

private theorem box12112_8_gram92_run : box12112_8_gram91_left.bind (run row12112Orientation.signs 15 0xb194b963b9729172b962b132b2639263b372928393659582928672838632) = box12112_8_gram92_run0 :=
  box12112_8_gram92_run0_eq

def box12112_8_gram92 : Tree 12 := .close 15 0xb194b963b9729172b962b132b2639263b372928393659582928672838632
private theorem box12112_8_gram92_checked : box12112_8_gram92.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram91_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram92_run (by decide +kernel)

private def box12112_8_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram91_right.bind (run row12112Orientation.signs 13 0x97627632328772969286928576b37683728395635382b3728632))).map Grid.toRows)
private def box12112_8_gram93_run0 : Option (Grid 12) := box12112_8_gram93_run0Rows.map Grid.ofRows
private theorem box12112_8_gram93_run0_eq : (box12112_8_gram91_right.bind (run row12112Orientation.signs 13 0x97627632328772969286928576b37683728395635382b3728632)) = box12112_8_gram93_run0 := by decide +kernel

private theorem box12112_8_gram93_run : box12112_8_gram91_right.bind (run row12112Orientation.signs 13 0x97627632328772969286928576b37683728395635382b3728632) = box12112_8_gram93_run0 :=
  box12112_8_gram93_run0_eq

def box12112_8_gram93 : Tree 12 := .close 13 0x97627632328772969286928576b37683728395635382b3728632
private theorem box12112_8_gram93_checked : box12112_8_gram93.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram91_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram93_run (by decide +kernel)

def box12112_8_gram91 : Tree 12 := .split 12 0xb263b372b263b372b173b263b372b2767683936286326532 2 8 (-146842405722274) box12112_8_gram92 box12112_8_gram93
private theorem box12112_8_gram91_checked : box12112_8_gram91.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram89_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram91_run box12112_8_gram91_left_eq box12112_8_gram91_right_eq box12112_8_gram92_checked box12112_8_gram93_checked

def box12112_8_gram89 : Tree 12 := .split 6 0x958292717283865265322130 3 6 (-47583202364906) box12112_8_gram90 box12112_8_gram91
private theorem box12112_8_gram89_checked : box12112_8_gram89.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram88_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram89_run box12112_8_gram89_left_eq box12112_8_gram89_right_eq box12112_8_gram90_checked box12112_8_gram91_checked

private def box12112_8_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram88_right.bind (run row12112Orientation.signs 6 0x926395829362863292712130))).map Grid.toRows)
private def box12112_8_gram94_run0 : Option (Grid 12) := box12112_8_gram94_run0Rows.map Grid.ofRows
private theorem box12112_8_gram94_run0_eq : (box12112_8_gram88_right.bind (run row12112Orientation.signs 6 0x926395829362863292712130)) = box12112_8_gram94_run0 := by decide +kernel

private theorem box12112_8_gram94_run : box12112_8_gram88_right.bind (run row12112Orientation.signs 6 0x926395829362863292712130) = box12112_8_gram94_run0 :=
  box12112_8_gram94_run0_eq

private def box12112_8_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram94_run0 0 0 3 6 (-47583202364906) false).map Grid.toRows)
private def box12112_8_gram94_left : Option (Grid 12) := box12112_8_gram94_leftRows.map Grid.ofRows
private theorem box12112_8_gram94_left_eq : splitChild? row12112Orientation.signs box12112_8_gram94_run0 0 0 3 6 (-47583202364906) false = box12112_8_gram94_left := by decide +kernel

private def box12112_8_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram94_run0 0 0 3 6 (-47583202364906) true).map Grid.toRows)
private def box12112_8_gram94_right : Option (Grid 12) := box12112_8_gram94_rightRows.map Grid.ofRows
private theorem box12112_8_gram94_right_eq : splitChild? row12112Orientation.signs box12112_8_gram94_run0 0 0 3 6 (-47583202364906) true = box12112_8_gram94_right := by decide +kernel

private def box12112_8_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram94_left.bind (run row12112Orientation.signs 7 0x9286869592859563956286326532))).map Grid.toRows)
private def box12112_8_gram95_run0 : Option (Grid 12) := box12112_8_gram95_run0Rows.map Grid.ofRows
private theorem box12112_8_gram95_run0_eq : (box12112_8_gram94_left.bind (run row12112Orientation.signs 7 0x9286869592859563956286326532)) = box12112_8_gram95_run0 := by decide +kernel

private theorem box12112_8_gram95_run : box12112_8_gram94_left.bind (run row12112Orientation.signs 7 0x9286869592859563956286326532) = box12112_8_gram95_run0 :=
  box12112_8_gram95_run0_eq

def box12112_8_gram95 : Tree 12 := .close 7 0x9286869592859563956286326532
private theorem box12112_8_gram95_checked : box12112_8_gram95.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram94_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram95_run (by decide +kernel)

private def box12112_8_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram94_right.bind (run row12112Orientation.signs 14 0x65326598539832988296928686959285956395829562926393626532))).map Grid.toRows)
private def box12112_8_gram96_run0 : Option (Grid 12) := box12112_8_gram96_run0Rows.map Grid.ofRows
private theorem box12112_8_gram96_run0_eq : (box12112_8_gram94_right.bind (run row12112Orientation.signs 14 0x65326598539832988296928686959285956395829562926393626532)) = box12112_8_gram96_run0 := by decide +kernel

private theorem box12112_8_gram96_run : box12112_8_gram94_right.bind (run row12112Orientation.signs 14 0x65326598539832988296928686959285956395829562926393626532) = box12112_8_gram96_run0 :=
  box12112_8_gram96_run0_eq

def box12112_8_gram96 : Tree 12 := .close 14 0x65326598539832988296928686959285956395829562926393626532
private theorem box12112_8_gram96_checked : box12112_8_gram96.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram94_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram96_run (by decide +kernel)

def box12112_8_gram94 : Tree 12 := .split 6 0x926395829362863292712130 3 6 (-47583202364906) box12112_8_gram95 box12112_8_gram96
private theorem box12112_8_gram94_checked : box12112_8_gram94.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram88_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram94_run box12112_8_gram94_left_eq box12112_8_gram94_right_eq box12112_8_gram95_checked box12112_8_gram96_checked

def box12112_8_gram88 : Tree 12 := .split 1 0x7283 2 3 (32817281340740) box12112_8_gram89 box12112_8_gram94
private theorem box12112_8_gram88_checked : box12112_8_gram88.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram87_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram88_run box12112_8_gram88_left_eq box12112_8_gram88_right_eq box12112_8_gram89_checked box12112_8_gram94_checked

private def box12112_8_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram87_right.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_8_gram97_run0 : Option (Grid 12) := box12112_8_gram97_run0Rows.map Grid.ofRows
private theorem box12112_8_gram97_run0_eq : (box12112_8_gram87_right.bind (run row12112Orientation.signs 1 0x8652)) = box12112_8_gram97_run0 := by decide +kernel

private theorem box12112_8_gram97_run : box12112_8_gram87_right.bind (run row12112Orientation.signs 1 0x8652) = box12112_8_gram97_run0 :=
  box12112_8_gram97_run0_eq

private def box12112_8_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram97_run0 0 0 2 3 (32817281340740) false).map Grid.toRows)
private def box12112_8_gram97_left : Option (Grid 12) := box12112_8_gram97_leftRows.map Grid.ofRows
private theorem box12112_8_gram97_left_eq : splitChild? row12112Orientation.signs box12112_8_gram97_run0 0 0 2 3 (32817281340740) false = box12112_8_gram97_left := by decide +kernel

private def box12112_8_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram97_run0 0 0 2 3 (32817281340740) true).map Grid.toRows)
private def box12112_8_gram97_right : Option (Grid 12) := box12112_8_gram97_rightRows.map Grid.ofRows
private theorem box12112_8_gram97_right_eq : splitChild? row12112Orientation.signs box12112_8_gram97_run0 0 0 2 3 (32817281340740) true = box12112_8_gram97_right := by decide +kernel

private def box12112_8_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram97_left.bind (run row12112Orientation.signs 30 0x2087829672969286927686b376b37683b873b38786b3b873b832b387b873b263b372b832b2639263b3729283b263b37293629286b276768372838632))).map Grid.toRows)
private def box12112_8_gram98_run0 : Option (Grid 12) := box12112_8_gram98_run0Rows.map Grid.ofRows
private theorem box12112_8_gram98_run0_eq : (box12112_8_gram97_left.bind (run row12112Orientation.signs 30 0x2087829672969286927686b376b37683b873b38786b3b873b832b387b873b263b372b832b2639263b3729283b263b37293629286b276768372838632)) = box12112_8_gram98_run0 := by decide +kernel

private theorem box12112_8_gram98_run : box12112_8_gram97_left.bind (run row12112Orientation.signs 30 0x2087829672969286927686b376b37683b873b38786b3b873b832b387b873b263b372b832b2639263b3729283b263b37293629286b276768372838632) = box12112_8_gram98_run0 :=
  box12112_8_gram98_run0_eq

def box12112_8_gram98 : Tree 12 := .close 30 0x2087829672969286927686b376b37683b873b38786b3b873b832b387b873b263b372b832b2639263b3729283b263b37293629286b276768372838632
private theorem box12112_8_gram98_checked : box12112_8_gram98.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram97_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram98_run (by decide +kernel)

private def box12112_8_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram97_right.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3729562b296926392719182936265328132713292717283b26381635382b1625162863261322130))).map Grid.toRows)
private def box12112_8_gram99_run0 : Option (Grid 12) := box12112_8_gram99_run0Rows.map Grid.ofRows
private theorem box12112_8_gram99_run0_eq : (box12112_8_gram97_right.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3729562b296926392719182936265328132713292717283b26381635382b1625162863261322130)) = box12112_8_gram99_run0 := by decide +kernel

private def box12112_8_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram99_run0.bind (run row12112Orientation.signs 1 0xb263))).map Grid.toRows)
private def box12112_8_gram99_run32 : Option (Grid 12) := box12112_8_gram99_run32Rows.map Grid.ofRows
private theorem box12112_8_gram99_run32_eq : (box12112_8_gram99_run0.bind (run row12112Orientation.signs 1 0xb263)) = box12112_8_gram99_run32 := by decide +kernel

private theorem box12112_8_gram99_run : box12112_8_gram97_right.bind (run row12112Orientation.signs 33 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3729562b296926392719182936265328132713292717283b26381635382b1625162863261322130) = box12112_8_gram99_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3729562b296926392719182936265328132713292717283b26381635382b1625162863261322130 box12112_8_gram99_run0_eq (box12112_8_gram99_run32_eq)

private def box12112_8_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram99_run32 0 0 3 6 (-47583202364906) false).map Grid.toRows)
private def box12112_8_gram99_left : Option (Grid 12) := box12112_8_gram99_leftRows.map Grid.ofRows
private theorem box12112_8_gram99_left_eq : splitChild? row12112Orientation.signs box12112_8_gram99_run32 0 0 3 6 (-47583202364906) false = box12112_8_gram99_left := by decide +kernel

private def box12112_8_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram99_run32 0 0 3 6 (-47583202364906) true).map Grid.toRows)
private def box12112_8_gram99_right : Option (Grid 12) := box12112_8_gram99_rightRows.map Grid.ofRows
private theorem box12112_8_gram99_right_eq : splitChild? row12112Orientation.signs box12112_8_gram99_run32 0 0 3 6 (-47583202364906) true = box12112_8_gram99_right := by decide +kernel

private def box12112_8_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram99_left.bind (run row12112Orientation.signs 10 0x9862863282969276928576b376839563b3728632))).map Grid.toRows)
private def box12112_8_gram100_run0 : Option (Grid 12) := box12112_8_gram100_run0Rows.map Grid.ofRows
private theorem box12112_8_gram100_run0_eq : (box12112_8_gram99_left.bind (run row12112Orientation.signs 10 0x9862863282969276928576b376839563b3728632)) = box12112_8_gram100_run0 := by decide +kernel

private theorem box12112_8_gram100_run : box12112_8_gram99_left.bind (run row12112Orientation.signs 10 0x9862863282969276928576b376839563b3728632) = box12112_8_gram100_run0 :=
  box12112_8_gram100_run0_eq

def box12112_8_gram100 : Tree 12 := .close 10 0x9862863282969276928576b376839563b3728632
private theorem box12112_8_gram100_checked : box12112_8_gram100.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram99_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram100_run (by decide +kernel)

private def box12112_8_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram99_right.bind (run row12112Orientation.signs 32 0x53989286a8b586739563b26372639582b372b532653253989286a28576b3b87386739563b26372639582b37293625398928676b386739563b26372639582b37276b3b263b372b2637263b37276b3b263b372726376b3b263b372b263b372b2639263b372863276326532))).map Grid.toRows)
private def box12112_8_gram101_run0 : Option (Grid 12) := box12112_8_gram101_run0Rows.map Grid.ofRows
private theorem box12112_8_gram101_run0_eq : (box12112_8_gram99_right.bind (run row12112Orientation.signs 32 0x53989286a8b586739563b26372639582b372b532653253989286a28576b3b87386739563b26372639582b37293625398928676b386739563b26372639582b37276b3b263b372b2637263b37276b3b263b372726376b3b263b372b263b372b2639263b372863276326532)) = box12112_8_gram101_run0 := by decide +kernel

private def box12112_8_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram101_run0.bind (run row12112Orientation.signs 21 0x53989286a8b586739563b26372639582b372b532653253989286a28576b3b87386739563b26372639582))).map Grid.toRows)
private def box12112_8_gram101_run32 : Option (Grid 12) := box12112_8_gram101_run32Rows.map Grid.ofRows
private theorem box12112_8_gram101_run32_eq : (box12112_8_gram101_run0.bind (run row12112Orientation.signs 21 0x53989286a8b586739563b26372639582b372b532653253989286a28576b3b87386739563b26372639582)) = box12112_8_gram101_run32 := by decide +kernel

private theorem box12112_8_gram101_run : box12112_8_gram99_right.bind (run row12112Orientation.signs 53 0x53989286a8b586739563b26372639582b372b532653253989286a28576b3b87386739563b26372639582b37293625398928676b386739563b26372639582b37276b3b263b372b2637263b37276b3b263b372726376b3b263b372b263b372b2639263b372863276326532) = box12112_8_gram101_run32 :=
  run_from_eq row12112Orientation.signs 32 21 0x53989286a8b586739563b26372639582b372b532653253989286a28576b3b87386739563b26372639582b37293625398928676b386739563b26372639582b37276b3b263b372b2637263b37276b3b263b372726376b3b263b372b263b372b2639263b372863276326532 box12112_8_gram101_run0_eq (box12112_8_gram101_run32_eq)

private def box12112_8_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram101_run32 0 0 2 8 (-123399230123299) false).map Grid.toRows)
private def box12112_8_gram101_left : Option (Grid 12) := box12112_8_gram101_leftRows.map Grid.ofRows
private theorem box12112_8_gram101_left_eq : splitChild? row12112Orientation.signs box12112_8_gram101_run32 0 0 2 8 (-123399230123299) false = box12112_8_gram101_left := by decide +kernel

private def box12112_8_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram101_run32 0 0 2 8 (-123399230123299) true).map Grid.toRows)
private def box12112_8_gram101_right : Option (Grid 12) := box12112_8_gram101_rightRows.map Grid.ofRows
private theorem box12112_8_gram101_right_eq : splitChild? row12112Orientation.signs box12112_8_gram101_run32 0 0 2 8 (-123399230123299) true = box12112_8_gram101_right := by decide +kernel

private def box12112_8_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram101_left.bind (run row12112Orientation.signs 12 0x328772969286928576b3728395635382b372936286326532))).map Grid.toRows)
private def box12112_8_gram102_run0 : Option (Grid 12) := box12112_8_gram102_run0Rows.map Grid.ofRows
private theorem box12112_8_gram102_run0_eq : (box12112_8_gram101_left.bind (run row12112Orientation.signs 12 0x328772969286928576b3728395635382b372936286326532)) = box12112_8_gram102_run0 := by decide +kernel

private theorem box12112_8_gram102_run : box12112_8_gram101_left.bind (run row12112Orientation.signs 12 0x328772969286928576b3728395635382b372936286326532) = box12112_8_gram102_run0 :=
  box12112_8_gram102_run0_eq

def box12112_8_gram102 : Tree 12 := .close 12 0x328772969286928576b3728395635382b372936286326532
private theorem box12112_8_gram102_checked : box12112_8_gram102.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram101_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram102_run (by decide +kernel)

private def box12112_8_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram101_right.bind (run row12112Orientation.signs 12 0xb1a5a194b56365825382a182918251828632b13281325132))).map Grid.toRows)
private def box12112_8_gram103_run0 : Option (Grid 12) := box12112_8_gram103_run0Rows.map Grid.ofRows
private theorem box12112_8_gram103_run0_eq : (box12112_8_gram101_right.bind (run row12112Orientation.signs 12 0xb1a5a194b56365825382a182918251828632b13281325132)) = box12112_8_gram103_run0 := by decide +kernel

private theorem box12112_8_gram103_run : box12112_8_gram101_right.bind (run row12112Orientation.signs 12 0xb1a5a194b56365825382a182918251828632b13281325132) = box12112_8_gram103_run0 :=
  box12112_8_gram103_run0_eq

def box12112_8_gram103 : Tree 12 := .close 12 0xb1a5a194b56365825382a182918251828632b13281325132
private theorem box12112_8_gram103_checked : box12112_8_gram103.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram101_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram103_run (by decide +kernel)

def box12112_8_gram101 : Tree 12 := .split 53 0x53989286a8b586739563b26372639582b372b532653253989286a28576b3b87386739563b26372639582b37293625398928676b386739563b26372639582b37276b3b263b372b2637263b37276b3b263b372726376b3b263b372b263b372b2639263b372863276326532 2 8 (-123399230123299) box12112_8_gram102 box12112_8_gram103
private theorem box12112_8_gram101_checked : box12112_8_gram101.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram99_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram101_run box12112_8_gram101_left_eq box12112_8_gram101_right_eq box12112_8_gram102_checked box12112_8_gram103_checked

def box12112_8_gram99 : Tree 12 := .split 33 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3729562b296926392719182936265328132713292717283b26381635382b1625162863261322130 3 6 (-47583202364906) box12112_8_gram100 box12112_8_gram101
private theorem box12112_8_gram99_checked : box12112_8_gram99.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram97_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram99_run box12112_8_gram99_left_eq box12112_8_gram99_right_eq box12112_8_gram100_checked box12112_8_gram101_checked

def box12112_8_gram97 : Tree 12 := .split 1 0x8652 2 3 (32817281340740) box12112_8_gram98 box12112_8_gram99
private theorem box12112_8_gram97_checked : box12112_8_gram97.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram87_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram97_run box12112_8_gram97_left_eq box12112_8_gram97_right_eq box12112_8_gram98_checked box12112_8_gram99_checked

def box12112_8_gram87 : Tree 12 := .split 3 0x726365326130 2 8 (-135120817922786) box12112_8_gram88 box12112_8_gram97
private theorem box12112_8_gram87_checked : box12112_8_gram87.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram77_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram87_run box12112_8_gram87_left_eq box12112_8_gram87_right_eq box12112_8_gram88_checked box12112_8_gram97_checked

def box12112_8_gram77 : Tree 12 := .split 1 0x6032 3 6 (-59632418892745) box12112_8_gram78 box12112_8_gram87
private theorem box12112_8_gram77_checked : box12112_8_gram77.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram76_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram77_run box12112_8_gram77_left_eq box12112_8_gram77_right_eq box12112_8_gram78_checked box12112_8_gram87_checked

private def box12112_8_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram76_right.bind (run row12112Orientation.signs 5 0x92719172728372632130))).map Grid.toRows)
private def box12112_8_gram104_run0 : Option (Grid 12) := box12112_8_gram104_run0Rows.map Grid.ofRows
private theorem box12112_8_gram104_run0_eq : (box12112_8_gram76_right.bind (run row12112Orientation.signs 5 0x92719172728372632130)) = box12112_8_gram104_run0 := by decide +kernel

private theorem box12112_8_gram104_run : box12112_8_gram76_right.bind (run row12112Orientation.signs 5 0x92719172728372632130) = box12112_8_gram104_run0 :=
  box12112_8_gram104_run0_eq

private def box12112_8_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram104_run0 0 0 3 6 (-59632418892745) false).map Grid.toRows)
private def box12112_8_gram104_left : Option (Grid 12) := box12112_8_gram104_leftRows.map Grid.ofRows
private theorem box12112_8_gram104_left_eq : splitChild? row12112Orientation.signs box12112_8_gram104_run0 0 0 3 6 (-59632418892745) false = box12112_8_gram104_left := by decide +kernel

private def box12112_8_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram104_run0 0 0 3 6 (-59632418892745) true).map Grid.toRows)
private def box12112_8_gram104_right : Option (Grid 12) := box12112_8_gram104_rightRows.map Grid.ofRows
private theorem box12112_8_gram104_right_eq : splitChild? row12112Orientation.signs box12112_8_gram104_run0 0 0 3 6 (-59632418892745) true = box12112_8_gram104_right := by decide +kernel

private def box12112_8_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram104_left.bind (run row12112Orientation.signs 19 0x9285926595826582956265988296928595628632927165988296728386328296956286326532))).map Grid.toRows)
private def box12112_8_gram105_run0 : Option (Grid 12) := box12112_8_gram105_run0Rows.map Grid.ofRows
private theorem box12112_8_gram105_run0_eq : (box12112_8_gram104_left.bind (run row12112Orientation.signs 19 0x9285926595826582956265988296928595628632927165988296728386328296956286326532)) = box12112_8_gram105_run0 := by decide +kernel

private theorem box12112_8_gram105_run : box12112_8_gram104_left.bind (run row12112Orientation.signs 19 0x9285926595826582956265988296928595628632927165988296728386328296956286326532) = box12112_8_gram105_run0 :=
  box12112_8_gram105_run0_eq

def box12112_8_gram105 : Tree 12 := .close 19 0x9285926595826582956265988296928595628632927165988296728386328296956286326532
private theorem box12112_8_gram105_checked : box12112_8_gram105.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram104_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram105_run (by decide +kernel)

private def box12112_8_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram104_right.bind (run row12112Orientation.signs 2 0x86737263))).map Grid.toRows)
private def box12112_8_gram106_run0 : Option (Grid 12) := box12112_8_gram106_run0Rows.map Grid.ofRows
private theorem box12112_8_gram106_run0_eq : (box12112_8_gram104_right.bind (run row12112Orientation.signs 2 0x86737263)) = box12112_8_gram106_run0 := by decide +kernel

private theorem box12112_8_gram106_run : box12112_8_gram104_right.bind (run row12112Orientation.signs 2 0x86737263) = box12112_8_gram106_run0 :=
  box12112_8_gram106_run0_eq

private def box12112_8_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram106_run0 0 0 2 8 (-135120817922786) false).map Grid.toRows)
private def box12112_8_gram106_left : Option (Grid 12) := box12112_8_gram106_leftRows.map Grid.ofRows
private theorem box12112_8_gram106_left_eq : splitChild? row12112Orientation.signs box12112_8_gram106_run0 0 0 2 8 (-135120817922786) false = box12112_8_gram106_left := by decide +kernel

private def box12112_8_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram106_run0 0 0 2 8 (-135120817922786) true).map Grid.toRows)
private def box12112_8_gram106_right : Option (Grid 12) := box12112_8_gram106_rightRows.map Grid.ofRows
private theorem box12112_8_gram106_right_eq : splitChild? row12112Orientation.signs box12112_8_gram106_run0 0 0 2 8 (-135120817922786) true = box12112_8_gram106_right := by decide +kernel

private def box12112_8_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram106_left.bind (run row12112Orientation.signs 10 0x9286869286329271829672969286768372838632))).map Grid.toRows)
private def box12112_8_gram107_run0 : Option (Grid 12) := box12112_8_gram107_run0Rows.map Grid.ofRows
private theorem box12112_8_gram107_run0_eq : (box12112_8_gram106_left.bind (run row12112Orientation.signs 10 0x9286869286329271829672969286768372838632)) = box12112_8_gram107_run0 := by decide +kernel

private theorem box12112_8_gram107_run : box12112_8_gram106_left.bind (run row12112Orientation.signs 10 0x9286869286329271829672969286768372838632) = box12112_8_gram107_run0 :=
  box12112_8_gram107_run0_eq

def box12112_8_gram107 : Tree 12 := .close 10 0x9286869286329271829672969286768372838632
private theorem box12112_8_gram107_checked : box12112_8_gram107.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram106_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram107_run (by decide +kernel)

private theorem box12112_8_gram108_run : box12112_8_gram106_right.bind (run row12112Orientation.signs 0 0x0) = box12112_8_gram106_right :=
  run_from_zero row12112Orientation.signs 0 box12112_8_gram106_right

private def box12112_8_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram106_right 0 0 2 3 (62641964166400) false).map Grid.toRows)
private def box12112_8_gram108_left : Option (Grid 12) := box12112_8_gram108_leftRows.map Grid.ofRows
private theorem box12112_8_gram108_left_eq : splitChild? row12112Orientation.signs box12112_8_gram106_right 0 0 2 3 (62641964166400) false = box12112_8_gram108_left := by decide +kernel

private def box12112_8_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram106_right 0 0 2 3 (62641964166400) true).map Grid.toRows)
private def box12112_8_gram108_right : Option (Grid 12) := box12112_8_gram108_rightRows.map Grid.ofRows
private theorem box12112_8_gram108_right_eq : splitChild? row12112Orientation.signs box12112_8_gram106_right 0 0 2 3 (62641964166400) true = box12112_8_gram108_right := by decide +kernel

private def box12112_8_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram108_left.bind (run row12112Orientation.signs 13 0x9562927190717132703290317283918393628632653281322130))).map Grid.toRows)
private def box12112_8_gram109_run0 : Option (Grid 12) := box12112_8_gram109_run0Rows.map Grid.ofRows
private theorem box12112_8_gram109_run0_eq : (box12112_8_gram108_left.bind (run row12112Orientation.signs 13 0x9562927190717132703290317283918393628632653281322130)) = box12112_8_gram109_run0 := by decide +kernel

private theorem box12112_8_gram109_run : box12112_8_gram108_left.bind (run row12112Orientation.signs 13 0x9562927190717132703290317283918393628632653281322130) = box12112_8_gram109_run0 :=
  box12112_8_gram109_run0_eq

private def box12112_8_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram109_run0 0 0 3 6 (-47583202364906) false).map Grid.toRows)
private def box12112_8_gram109_left : Option (Grid 12) := box12112_8_gram109_leftRows.map Grid.ofRows
private theorem box12112_8_gram109_left_eq : splitChild? row12112Orientation.signs box12112_8_gram109_run0 0 0 3 6 (-47583202364906) false = box12112_8_gram109_left := by decide +kernel

private def box12112_8_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram109_run0 0 0 3 6 (-47583202364906) true).map Grid.toRows)
private def box12112_8_gram109_right : Option (Grid 12) := box12112_8_gram109_rightRows.map Grid.ofRows
private theorem box12112_8_gram109_right_eq : splitChild? row12112Orientation.signs box12112_8_gram109_run0 0 0 3 6 (-47583202364906) true = box12112_8_gram109_right := by decide +kernel

private def box12112_8_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram109_left.bind (run row12112Orientation.signs 4 0x8296928595638632))).map Grid.toRows)
private def box12112_8_gram110_run0 : Option (Grid 12) := box12112_8_gram110_run0Rows.map Grid.ofRows
private theorem box12112_8_gram110_run0_eq : (box12112_8_gram109_left.bind (run row12112Orientation.signs 4 0x8296928595638632)) = box12112_8_gram110_run0 := by decide +kernel

private theorem box12112_8_gram110_run : box12112_8_gram109_left.bind (run row12112Orientation.signs 4 0x8296928595638632) = box12112_8_gram110_run0 :=
  box12112_8_gram110_run0_eq

def box12112_8_gram110 : Tree 12 := .close 4 0x8296928595638632
private theorem box12112_8_gram110_checked : box12112_8_gram110.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram109_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram110_run (by decide +kernel)

private def box12112_8_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram109_right.bind (run row12112Orientation.signs 17 0x98628652659882969286928595638652869065988673907395639362763265326032))).map Grid.toRows)
private def box12112_8_gram111_run0 : Option (Grid 12) := box12112_8_gram111_run0Rows.map Grid.ofRows
private theorem box12112_8_gram111_run0_eq : (box12112_8_gram109_right.bind (run row12112Orientation.signs 17 0x98628652659882969286928595638652869065988673907395639362763265326032)) = box12112_8_gram111_run0 := by decide +kernel

private theorem box12112_8_gram111_run : box12112_8_gram109_right.bind (run row12112Orientation.signs 17 0x98628652659882969286928595638652869065988673907395639362763265326032) = box12112_8_gram111_run0 :=
  box12112_8_gram111_run0_eq

def box12112_8_gram111 : Tree 12 := .close 17 0x98628652659882969286928595638652869065988673907395639362763265326032
private theorem box12112_8_gram111_checked : box12112_8_gram111.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram109_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram111_run (by decide +kernel)

def box12112_8_gram109 : Tree 12 := .split 13 0x9562927190717132703290317283918393628632653281322130 3 6 (-47583202364906) box12112_8_gram110 box12112_8_gram111
private theorem box12112_8_gram109_checked : box12112_8_gram109.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram108_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram109_run box12112_8_gram109_left_eq box12112_8_gram109_right_eq box12112_8_gram110_checked box12112_8_gram111_checked

private def box12112_8_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram108_right.bind (run row12112Orientation.signs 11 0x92859265958295626598829695628632653292712130))).map Grid.toRows)
private def box12112_8_gram112_run0 : Option (Grid 12) := box12112_8_gram112_run0Rows.map Grid.ofRows
private theorem box12112_8_gram112_run0_eq : (box12112_8_gram108_right.bind (run row12112Orientation.signs 11 0x92859265958295626598829695628632653292712130)) = box12112_8_gram112_run0 := by decide +kernel

private theorem box12112_8_gram112_run : box12112_8_gram108_right.bind (run row12112Orientation.signs 11 0x92859265958295626598829695628632653292712130) = box12112_8_gram112_run0 :=
  box12112_8_gram112_run0_eq

def box12112_8_gram112 : Tree 12 := .close 11 0x92859265958295626598829695628632653292712130
private theorem box12112_8_gram112_checked : box12112_8_gram112.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram108_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram112_run (by decide +kernel)

def box12112_8_gram108 : Tree 12 := .split 0 0x0 2 3 (62641964166400) box12112_8_gram109 box12112_8_gram112
private theorem box12112_8_gram108_checked : box12112_8_gram108.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram106_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram108_run box12112_8_gram108_left_eq box12112_8_gram108_right_eq box12112_8_gram109_checked box12112_8_gram112_checked

def box12112_8_gram106 : Tree 12 := .split 2 0x86737263 2 8 (-135120817922786) box12112_8_gram107 box12112_8_gram108
private theorem box12112_8_gram106_checked : box12112_8_gram106.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram104_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram106_run box12112_8_gram106_left_eq box12112_8_gram106_right_eq box12112_8_gram107_checked box12112_8_gram108_checked

def box12112_8_gram104 : Tree 12 := .split 5 0x92719172728372632130 3 6 (-59632418892745) box12112_8_gram105 box12112_8_gram106
private theorem box12112_8_gram104_checked : box12112_8_gram104.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram76_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram104_run box12112_8_gram104_left_eq box12112_8_gram104_right_eq box12112_8_gram105_checked box12112_8_gram106_checked

def box12112_8_gram76 : Tree 12 := .split 0 0x0 2 3 (47729622753570) box12112_8_gram77 box12112_8_gram104
private theorem box12112_8_gram76_checked : box12112_8_gram76.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram58_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram76_run box12112_8_gram76_left_eq box12112_8_gram76_right_eq box12112_8_gram77_checked box12112_8_gram104_checked

def box12112_8_gram58 : Tree 12 := .split 0 0x0 2 8 (-158563993521761) box12112_8_gram59 box12112_8_gram76
theorem box12112_8_gram58_checked : box12112_8_gram58.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram57_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram58_run box12112_8_gram58_left_eq box12112_8_gram58_right_eq box12112_8_gram59_checked box12112_8_gram76_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
