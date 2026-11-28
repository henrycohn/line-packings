module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box00.Bounds

/-! # Gram checks for row 12112 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_0_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram57_left.bind (run row12112Orientation.signs 2 0xb2637263))).map Grid.toRows)
private def box12112_0_gram58_run0 : Option (Grid 12) := box12112_0_gram58_run0Rows.map Grid.ofRows
private theorem box12112_0_gram58_run0_eq : (box12112_0_gram57_left.bind (run row12112Orientation.signs 2 0xb2637263)) = box12112_0_gram58_run0 := by decide +kernel

private theorem box12112_0_gram58_run : box12112_0_gram57_left.bind (run row12112Orientation.signs 2 0xb2637263) = box12112_0_gram58_run0 :=
  box12112_0_gram58_run0_eq

private def box12112_0_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram58_run0 0 0 2 8 (-156381920337463) false).map Grid.toRows)
private def box12112_0_gram58_left : Option (Grid 12) := box12112_0_gram58_leftRows.map Grid.ofRows
private theorem box12112_0_gram58_left_eq : splitChild? row12112Orientation.signs box12112_0_gram58_run0 0 0 2 8 (-156381920337463) false = box12112_0_gram58_left := by decide +kernel

private def box12112_0_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram58_run0 0 0 2 8 (-156381920337463) true).map Grid.toRows)
private def box12112_0_gram58_right : Option (Grid 12) := box12112_0_gram58_rightRows.map Grid.ofRows
private theorem box12112_0_gram58_right_eq : splitChild? row12112Orientation.signs box12112_0_gram58_run0 0 0 2 8 (-156381920337463) true = box12112_0_gram58_right := by decide +kernel

private def box12112_0_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram58_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_0_gram59_run0 : Option (Grid 12) := box12112_0_gram59_run0Rows.map Grid.ofRows
private theorem box12112_0_gram59_run0_eq : (box12112_0_gram58_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_0_gram59_run0 := by decide +kernel

private theorem box12112_0_gram59_run : box12112_0_gram58_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_0_gram59_run0 :=
  box12112_0_gram59_run0_eq

private def box12112_0_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram59_run0 0 0 2 3 (45428816781313) false).map Grid.toRows)
private def box12112_0_gram59_left : Option (Grid 12) := box12112_0_gram59_leftRows.map Grid.ofRows
private theorem box12112_0_gram59_left_eq : splitChild? row12112Orientation.signs box12112_0_gram59_run0 0 0 2 3 (45428816781313) false = box12112_0_gram59_left := by decide +kernel

private def box12112_0_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram59_run0 0 0 2 3 (45428816781313) true).map Grid.toRows)
private def box12112_0_gram59_right : Option (Grid 12) := box12112_0_gram59_rightRows.map Grid.ofRows
private theorem box12112_0_gram59_right_eq : splitChild? row12112Orientation.signs box12112_0_gram59_run0 0 0 2 3 (45428816781313) true = box12112_0_gram59_right := by decide +kernel

private def box12112_0_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram59_left.bind (run row12112Orientation.signs 2 0x60322130))).map Grid.toRows)
private def box12112_0_gram60_run0 : Option (Grid 12) := box12112_0_gram60_run0Rows.map Grid.ofRows
private theorem box12112_0_gram60_run0_eq : (box12112_0_gram59_left.bind (run row12112Orientation.signs 2 0x60322130)) = box12112_0_gram60_run0 := by decide +kernel

private theorem box12112_0_gram60_run : box12112_0_gram59_left.bind (run row12112Orientation.signs 2 0x60322130) = box12112_0_gram60_run0 :=
  box12112_0_gram60_run0_eq

private def box12112_0_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram60_run0 0 0 3 6 (-63475444163566) false).map Grid.toRows)
private def box12112_0_gram60_left : Option (Grid 12) := box12112_0_gram60_leftRows.map Grid.ofRows
private theorem box12112_0_gram60_left_eq : splitChild? row12112Orientation.signs box12112_0_gram60_run0 0 0 3 6 (-63475444163566) false = box12112_0_gram60_left := by decide +kernel

private def box12112_0_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram60_run0 0 0 3 6 (-63475444163566) true).map Grid.toRows)
private def box12112_0_gram60_right : Option (Grid 12) := box12112_0_gram60_rightRows.map Grid.ofRows
private theorem box12112_0_gram60_right_eq : splitChild? row12112Orientation.signs box12112_0_gram60_run0 0 0 3 6 (-63475444163566) true = box12112_0_gram60_right := by decide +kernel

private def box12112_0_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram60_left.bind (run row12112Orientation.signs 3 0x936292717263))).map Grid.toRows)
private def box12112_0_gram61_run0 : Option (Grid 12) := box12112_0_gram61_run0Rows.map Grid.ofRows
private theorem box12112_0_gram61_run0_eq : (box12112_0_gram60_left.bind (run row12112Orientation.signs 3 0x936292717263)) = box12112_0_gram61_run0 := by decide +kernel

private theorem box12112_0_gram61_run : box12112_0_gram60_left.bind (run row12112Orientation.signs 3 0x936292717263) = box12112_0_gram61_run0 :=
  box12112_0_gram61_run0_eq

private def box12112_0_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram61_run0 0 0 2 8 (-180177260714722) false).map Grid.toRows)
private def box12112_0_gram61_left : Option (Grid 12) := box12112_0_gram61_leftRows.map Grid.ofRows
private theorem box12112_0_gram61_left_eq : splitChild? row12112Orientation.signs box12112_0_gram61_run0 0 0 2 8 (-180177260714722) false = box12112_0_gram61_left := by decide +kernel

private def box12112_0_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram61_run0 0 0 2 8 (-180177260714722) true).map Grid.toRows)
private def box12112_0_gram61_right : Option (Grid 12) := box12112_0_gram61_rightRows.map Grid.ofRows
private theorem box12112_0_gram61_right_eq : splitChild? row12112Orientation.signs box12112_0_gram61_run0 0 0 2 8 (-180177260714722) true = box12112_0_gram61_right := by decide +kernel

private def box12112_0_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram61_left.bind (run row12112Orientation.signs 7 0x3296938692769285768395828632))).map Grid.toRows)
private def box12112_0_gram62_run0 : Option (Grid 12) := box12112_0_gram62_run0Rows.map Grid.ofRows
private theorem box12112_0_gram62_run0_eq : (box12112_0_gram61_left.bind (run row12112Orientation.signs 7 0x3296938692769285768395828632)) = box12112_0_gram62_run0 := by decide +kernel

private theorem box12112_0_gram62_run : box12112_0_gram61_left.bind (run row12112Orientation.signs 7 0x3296938692769285768395828632) = box12112_0_gram62_run0 :=
  box12112_0_gram62_run0_eq

def box12112_0_gram62 : Tree 12 := .close 7 0x3296938692769285768395828632
private theorem box12112_0_gram62_checked : box12112_0_gram62.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram61_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram62_run (by decide +kernel)

private theorem box12112_0_gram63_run : box12112_0_gram61_right.bind (run row12112Orientation.signs 0 0x0) = box12112_0_gram61_right :=
  run_from_zero row12112Orientation.signs 0 box12112_0_gram61_right

private def box12112_0_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram61_right 0 0 2 3 (29519347427611) false).map Grid.toRows)
private def box12112_0_gram63_left : Option (Grid 12) := box12112_0_gram63_leftRows.map Grid.ofRows
private theorem box12112_0_gram63_left_eq : splitChild? row12112Orientation.signs box12112_0_gram61_right 0 0 2 3 (29519347427611) false = box12112_0_gram63_left := by decide +kernel

private def box12112_0_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram61_right 0 0 2 3 (29519347427611) true).map Grid.toRows)
private def box12112_0_gram63_right : Option (Grid 12) := box12112_0_gram63_rightRows.map Grid.ofRows
private theorem box12112_0_gram63_right_eq : splitChild? row12112Orientation.signs box12112_0_gram61_right 0 0 2 3 (29519347427611) true = box12112_0_gram63_right := by decide +kernel

private def box12112_0_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram63_left.bind (run row12112Orientation.signs 7 0x9286869592859563958286326532))).map Grid.toRows)
private def box12112_0_gram64_run0 : Option (Grid 12) := box12112_0_gram64_run0Rows.map Grid.ofRows
private theorem box12112_0_gram64_run0_eq : (box12112_0_gram63_left.bind (run row12112Orientation.signs 7 0x9286869592859563958286326532)) = box12112_0_gram64_run0 := by decide +kernel

private theorem box12112_0_gram64_run : box12112_0_gram63_left.bind (run row12112Orientation.signs 7 0x9286869592859563958286326532) = box12112_0_gram64_run0 :=
  box12112_0_gram64_run0_eq

def box12112_0_gram64 : Tree 12 := .close 7 0x9286869592859563958286326532
private theorem box12112_0_gram64_checked : box12112_0_gram64.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram63_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram64_run (by decide +kernel)

private def box12112_0_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram63_right.bind (run row12112Orientation.signs 10 0x9285926565939563958295629362653292712130))).map Grid.toRows)
private def box12112_0_gram65_run0 : Option (Grid 12) := box12112_0_gram65_run0Rows.map Grid.ofRows
private theorem box12112_0_gram65_run0_eq : (box12112_0_gram63_right.bind (run row12112Orientation.signs 10 0x9285926565939563958295629362653292712130)) = box12112_0_gram65_run0 := by decide +kernel

private theorem box12112_0_gram65_run : box12112_0_gram63_right.bind (run row12112Orientation.signs 10 0x9285926565939563958295629362653292712130) = box12112_0_gram65_run0 :=
  box12112_0_gram65_run0_eq

def box12112_0_gram65 : Tree 12 := .close 10 0x9285926565939563958295629362653292712130
private theorem box12112_0_gram65_checked : box12112_0_gram65.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram63_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram65_run (by decide +kernel)

def box12112_0_gram63 : Tree 12 := .split 0 0x0 2 3 (29519347427611) box12112_0_gram64 box12112_0_gram65
private theorem box12112_0_gram63_checked : box12112_0_gram63.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram61_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram63_run box12112_0_gram63_left_eq box12112_0_gram63_right_eq box12112_0_gram64_checked box12112_0_gram65_checked

def box12112_0_gram61 : Tree 12 := .split 3 0x936292717263 2 8 (-180177260714722) box12112_0_gram62 box12112_0_gram63
private theorem box12112_0_gram61_checked : box12112_0_gram61.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram60_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram61_run box12112_0_gram61_left_eq box12112_0_gram61_right_eq box12112_0_gram62_checked box12112_0_gram63_checked

private def box12112_0_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram60_right.bind (run row12112Orientation.signs 5 0x86737263653261326130))).map Grid.toRows)
private def box12112_0_gram66_run0 : Option (Grid 12) := box12112_0_gram66_run0Rows.map Grid.ofRows
private theorem box12112_0_gram66_run0_eq : (box12112_0_gram60_right.bind (run row12112Orientation.signs 5 0x86737263653261326130)) = box12112_0_gram66_run0 := by decide +kernel

private theorem box12112_0_gram66_run : box12112_0_gram60_right.bind (run row12112Orientation.signs 5 0x86737263653261326130) = box12112_0_gram66_run0 :=
  box12112_0_gram66_run0_eq

private def box12112_0_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram66_run0 0 0 2 8 (-180177260714722) false).map Grid.toRows)
private def box12112_0_gram66_left : Option (Grid 12) := box12112_0_gram66_leftRows.map Grid.ofRows
private theorem box12112_0_gram66_left_eq : splitChild? row12112Orientation.signs box12112_0_gram66_run0 0 0 2 8 (-180177260714722) false = box12112_0_gram66_left := by decide +kernel

private def box12112_0_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram66_run0 0 0 2 8 (-180177260714722) true).map Grid.toRows)
private def box12112_0_gram66_right : Option (Grid 12) := box12112_0_gram66_rightRows.map Grid.ofRows
private theorem box12112_0_gram66_right_eq : splitChild? row12112Orientation.signs box12112_0_gram66_run0 0 0 2 8 (-180177260714722) true = box12112_0_gram66_right := by decide +kernel

private def box12112_0_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram66_left.bind (run row12112Orientation.signs 17 0x63216197719691766198819397839183936595826598927692857683728386328132))).map Grid.toRows)
private def box12112_0_gram67_run0 : Option (Grid 12) := box12112_0_gram67_run0Rows.map Grid.ofRows
private theorem box12112_0_gram67_run0_eq : (box12112_0_gram66_left.bind (run row12112Orientation.signs 17 0x63216197719691766198819397839183936595826598927692857683728386328132)) = box12112_0_gram67_run0 := by decide +kernel

private theorem box12112_0_gram67_run : box12112_0_gram66_left.bind (run row12112Orientation.signs 17 0x63216197719691766198819397839183936595826598927692857683728386328132) = box12112_0_gram67_run0 :=
  box12112_0_gram67_run0_eq

def box12112_0_gram67 : Tree 12 := .close 17 0x63216197719691766198819397839183936595826598927692857683728386328132
private theorem box12112_0_gram67_checked : box12112_0_gram67.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram66_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram67_run (by decide +kernel)

private theorem box12112_0_gram68_run : box12112_0_gram66_right.bind (run row12112Orientation.signs 0 0x0) = box12112_0_gram66_right :=
  run_from_zero row12112Orientation.signs 0 box12112_0_gram66_right

private def box12112_0_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram66_right 0 0 2 3 (29519347427611) false).map Grid.toRows)
private def box12112_0_gram68_left : Option (Grid 12) := box12112_0_gram68_leftRows.map Grid.ofRows
private theorem box12112_0_gram68_left_eq : splitChild? row12112Orientation.signs box12112_0_gram66_right 0 0 2 3 (29519347427611) false = box12112_0_gram68_left := by decide +kernel

private def box12112_0_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram66_right 0 0 2 3 (29519347427611) true).map Grid.toRows)
private def box12112_0_gram68_right : Option (Grid 12) := box12112_0_gram68_rightRows.map Grid.ofRows
private theorem box12112_0_gram68_right_eq : splitChild? row12112Orientation.signs box12112_0_gram66_right 0 0 2 3 (29519347427611) true = box12112_0_gram68_right := by decide +kernel

private def box12112_0_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram68_left.bind (run row12112Orientation.signs 4 0x9582863292712130))).map Grid.toRows)
private def box12112_0_gram69_run0 : Option (Grid 12) := box12112_0_gram69_run0Rows.map Grid.ofRows
private theorem box12112_0_gram69_run0_eq : (box12112_0_gram68_left.bind (run row12112Orientation.signs 4 0x9582863292712130)) = box12112_0_gram69_run0 := by decide +kernel

private theorem box12112_0_gram69_run : box12112_0_gram68_left.bind (run row12112Orientation.signs 4 0x9582863292712130) = box12112_0_gram69_run0 :=
  box12112_0_gram69_run0_eq

private def box12112_0_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram69_run0 0 0 3 6 (-51318714833769) false).map Grid.toRows)
private def box12112_0_gram69_left : Option (Grid 12) := box12112_0_gram69_leftRows.map Grid.ofRows
private theorem box12112_0_gram69_left_eq : splitChild? row12112Orientation.signs box12112_0_gram69_run0 0 0 3 6 (-51318714833769) false = box12112_0_gram69_left := by decide +kernel

private def box12112_0_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram69_run0 0 0 3 6 (-51318714833769) true).map Grid.toRows)
private def box12112_0_gram69_right : Option (Grid 12) := box12112_0_gram69_rightRows.map Grid.ofRows
private theorem box12112_0_gram69_right_eq : splitChild? row12112Orientation.signs box12112_0_gram69_run0 0 0 3 6 (-51318714833769) true = box12112_0_gram69_right := by decide +kernel

private def box12112_0_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram69_left.bind (run row12112Orientation.signs 5 0x92868695928595639362))).map Grid.toRows)
private def box12112_0_gram70_run0 : Option (Grid 12) := box12112_0_gram70_run0Rows.map Grid.ofRows
private theorem box12112_0_gram70_run0_eq : (box12112_0_gram69_left.bind (run row12112Orientation.signs 5 0x92868695928595639362)) = box12112_0_gram70_run0 := by decide +kernel

private theorem box12112_0_gram70_run : box12112_0_gram69_left.bind (run row12112Orientation.signs 5 0x92868695928595639362) = box12112_0_gram70_run0 :=
  box12112_0_gram70_run0_eq

def box12112_0_gram70 : Tree 12 := .close 5 0x92868695928595639362
private theorem box12112_0_gram70_checked : box12112_0_gram70.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram69_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram70_run (by decide +kernel)

private def box12112_0_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram69_right.bind (run row12112Orientation.signs 6 0x928686959285956393626532))).map Grid.toRows)
private def box12112_0_gram71_run0 : Option (Grid 12) := box12112_0_gram71_run0Rows.map Grid.ofRows
private theorem box12112_0_gram71_run0_eq : (box12112_0_gram69_right.bind (run row12112Orientation.signs 6 0x928686959285956393626532)) = box12112_0_gram71_run0 := by decide +kernel

private theorem box12112_0_gram71_run : box12112_0_gram69_right.bind (run row12112Orientation.signs 6 0x928686959285956393626532) = box12112_0_gram71_run0 :=
  box12112_0_gram71_run0_eq

def box12112_0_gram71 : Tree 12 := .close 6 0x928686959285956393626532
private theorem box12112_0_gram71_checked : box12112_0_gram71.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram69_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram71_run (by decide +kernel)

def box12112_0_gram69 : Tree 12 := .split 4 0x9582863292712130 3 6 (-51318714833769) box12112_0_gram70 box12112_0_gram71
private theorem box12112_0_gram69_checked : box12112_0_gram69.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram68_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram69_run box12112_0_gram69_left_eq box12112_0_gram69_right_eq box12112_0_gram70_checked box12112_0_gram71_checked

private def box12112_0_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram68_right.bind (run row12112Orientation.signs 8 0x32988296928692639362863292712130))).map Grid.toRows)
private def box12112_0_gram72_run0 : Option (Grid 12) := box12112_0_gram72_run0Rows.map Grid.ofRows
private theorem box12112_0_gram72_run0_eq : (box12112_0_gram68_right.bind (run row12112Orientation.signs 8 0x32988296928692639362863292712130)) = box12112_0_gram72_run0 := by decide +kernel

private theorem box12112_0_gram72_run : box12112_0_gram68_right.bind (run row12112Orientation.signs 8 0x32988296928692639362863292712130) = box12112_0_gram72_run0 :=
  box12112_0_gram72_run0_eq

def box12112_0_gram72 : Tree 12 := .close 8 0x32988296928692639362863292712130
private theorem box12112_0_gram72_checked : box12112_0_gram72.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram68_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram72_run (by decide +kernel)

def box12112_0_gram68 : Tree 12 := .split 0 0x0 2 3 (29519347427611) box12112_0_gram69 box12112_0_gram72
private theorem box12112_0_gram68_checked : box12112_0_gram68.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram66_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram68_run box12112_0_gram68_left_eq box12112_0_gram68_right_eq box12112_0_gram69_checked box12112_0_gram72_checked

def box12112_0_gram66 : Tree 12 := .split 5 0x86737263653261326130 2 8 (-180177260714722) box12112_0_gram67 box12112_0_gram68
private theorem box12112_0_gram66_checked : box12112_0_gram66.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram60_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram66_run box12112_0_gram66_left_eq box12112_0_gram66_right_eq box12112_0_gram67_checked box12112_0_gram68_checked

def box12112_0_gram60 : Tree 12 := .split 2 0x60322130 3 6 (-63475444163566) box12112_0_gram61 box12112_0_gram66
private theorem box12112_0_gram60_checked : box12112_0_gram60.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram59_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram60_run box12112_0_gram60_left_eq box12112_0_gram60_right_eq box12112_0_gram61_checked box12112_0_gram66_checked

private def box12112_0_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram59_right.bind (run row12112Orientation.signs 5 0x82969286863292712130))).map Grid.toRows)
private def box12112_0_gram73_run0 : Option (Grid 12) := box12112_0_gram73_run0Rows.map Grid.ofRows
private theorem box12112_0_gram73_run0_eq : (box12112_0_gram59_right.bind (run row12112Orientation.signs 5 0x82969286863292712130)) = box12112_0_gram73_run0 := by decide +kernel

private theorem box12112_0_gram73_run : box12112_0_gram59_right.bind (run row12112Orientation.signs 5 0x82969286863292712130) = box12112_0_gram73_run0 :=
  box12112_0_gram73_run0_eq

def box12112_0_gram73 : Tree 12 := .close 5 0x82969286863292712130
private theorem box12112_0_gram73_checked : box12112_0_gram73.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram59_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram73_run (by decide +kernel)

def box12112_0_gram59 : Tree 12 := .split 1 0x7283 2 3 (45428816781313) box12112_0_gram60 box12112_0_gram73
private theorem box12112_0_gram59_checked : box12112_0_gram59.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram58_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram59_run box12112_0_gram59_left_eq box12112_0_gram59_right_eq box12112_0_gram60_checked box12112_0_gram73_checked

private theorem box12112_0_gram74_run : box12112_0_gram58_right.bind (run row12112Orientation.signs 0 0x0) = box12112_0_gram58_right :=
  run_from_zero row12112Orientation.signs 0 box12112_0_gram58_right

private def box12112_0_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram58_right 0 0 2 3 (45428816781313) false).map Grid.toRows)
private def box12112_0_gram74_left : Option (Grid 12) := box12112_0_gram74_leftRows.map Grid.ofRows
private theorem box12112_0_gram74_left_eq : splitChild? row12112Orientation.signs box12112_0_gram58_right 0 0 2 3 (45428816781313) false = box12112_0_gram74_left := by decide +kernel

private def box12112_0_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram58_right 0 0 2 3 (45428816781313) true).map Grid.toRows)
private def box12112_0_gram74_right : Option (Grid 12) := box12112_0_gram74_rightRows.map Grid.ofRows
private theorem box12112_0_gram74_right_eq : splitChild? row12112Orientation.signs box12112_0_gram58_right 0 0 2 3 (45428816781313) true = box12112_0_gram74_right := by decide +kernel

private theorem box12112_0_gram75_run : box12112_0_gram74_left.bind (run row12112Orientation.signs 0 0x0) = box12112_0_gram74_left :=
  run_from_zero row12112Orientation.signs 0 box12112_0_gram74_left

private def box12112_0_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram74_left 0 0 3 6 (-63475444163566) false).map Grid.toRows)
private def box12112_0_gram75_left : Option (Grid 12) := box12112_0_gram75_leftRows.map Grid.ofRows
private theorem box12112_0_gram75_left_eq : splitChild? row12112Orientation.signs box12112_0_gram74_left 0 0 3 6 (-63475444163566) false = box12112_0_gram75_left := by decide +kernel

private def box12112_0_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram74_left 0 0 3 6 (-63475444163566) true).map Grid.toRows)
private def box12112_0_gram75_right : Option (Grid 12) := box12112_0_gram75_rightRows.map Grid.ofRows
private theorem box12112_0_gram75_right_eq : splitChild? row12112Orientation.signs box12112_0_gram74_left 0 0 3 6 (-63475444163566) true = box12112_0_gram75_right := by decide +kernel

private def box12112_0_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram75_left.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_0_gram76_run0 : Option (Grid 12) := box12112_0_gram76_run0Rows.map Grid.ofRows
private theorem box12112_0_gram76_run0_eq : (box12112_0_gram75_left.bind (run row12112Orientation.signs 1 0x6532)) = box12112_0_gram76_run0 := by decide +kernel

private theorem box12112_0_gram76_run : box12112_0_gram75_left.bind (run row12112Orientation.signs 1 0x6532) = box12112_0_gram76_run0 :=
  box12112_0_gram76_run0_eq

private def box12112_0_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram76_run0 0 0 2 8 (-132586579960204) false).map Grid.toRows)
private def box12112_0_gram76_left : Option (Grid 12) := box12112_0_gram76_leftRows.map Grid.ofRows
private theorem box12112_0_gram76_left_eq : splitChild? row12112Orientation.signs box12112_0_gram76_run0 0 0 2 8 (-132586579960204) false = box12112_0_gram76_left := by decide +kernel

private def box12112_0_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram76_run0 0 0 2 8 (-132586579960204) true).map Grid.toRows)
private def box12112_0_gram76_right : Option (Grid 12) := box12112_0_gram76_rightRows.map Grid.ofRows
private theorem box12112_0_gram76_right_eq : splitChild? row12112Orientation.signs box12112_0_gram76_run0 0 0 2 8 (-132586579960204) true = box12112_0_gram76_right := by decide +kernel

private def box12112_0_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram76_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_0_gram77_run0 : Option (Grid 12) := box12112_0_gram77_run0Rows.map Grid.ofRows
private theorem box12112_0_gram77_run0_eq : (box12112_0_gram76_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_0_gram77_run0 := by decide +kernel

private theorem box12112_0_gram77_run : box12112_0_gram76_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_0_gram77_run0 :=
  box12112_0_gram77_run0_eq

private def box12112_0_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram77_run0 0 0 2 3 (29519347427611) false).map Grid.toRows)
private def box12112_0_gram77_left : Option (Grid 12) := box12112_0_gram77_leftRows.map Grid.ofRows
private theorem box12112_0_gram77_left_eq : splitChild? row12112Orientation.signs box12112_0_gram77_run0 0 0 2 3 (29519347427611) false = box12112_0_gram77_left := by decide +kernel

private def box12112_0_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram77_run0 0 0 2 3 (29519347427611) true).map Grid.toRows)
private def box12112_0_gram77_right : Option (Grid 12) := box12112_0_gram77_rightRows.map Grid.ofRows
private theorem box12112_0_gram77_right_eq : splitChild? row12112Orientation.signs box12112_0_gram77_run0 0 0 2 3 (29519347427611) true = box12112_0_gram77_right := by decide +kernel

private def box12112_0_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram77_left.bind (run row12112Orientation.signs 7 0x8296869592859563958286326532))).map Grid.toRows)
private def box12112_0_gram78_run0 : Option (Grid 12) := box12112_0_gram78_run0Rows.map Grid.ofRows
private theorem box12112_0_gram78_run0_eq : (box12112_0_gram77_left.bind (run row12112Orientation.signs 7 0x8296869592859563958286326532)) = box12112_0_gram78_run0 := by decide +kernel

private theorem box12112_0_gram78_run : box12112_0_gram77_left.bind (run row12112Orientation.signs 7 0x8296869592859563958286326532) = box12112_0_gram78_run0 :=
  box12112_0_gram78_run0_eq

def box12112_0_gram78 : Tree 12 := .close 7 0x8296869592859563958286326532
private theorem box12112_0_gram78_checked : box12112_0_gram78.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram77_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram78_run (by decide +kernel)

private def box12112_0_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram77_right.bind (run row12112Orientation.signs 10 0x9286869592859563958295628632653292712130))).map Grid.toRows)
private def box12112_0_gram79_run0 : Option (Grid 12) := box12112_0_gram79_run0Rows.map Grid.ofRows
private theorem box12112_0_gram79_run0_eq : (box12112_0_gram77_right.bind (run row12112Orientation.signs 10 0x9286869592859563958295628632653292712130)) = box12112_0_gram79_run0 := by decide +kernel

private theorem box12112_0_gram79_run : box12112_0_gram77_right.bind (run row12112Orientation.signs 10 0x9286869592859563958295628632653292712130) = box12112_0_gram79_run0 :=
  box12112_0_gram79_run0_eq

def box12112_0_gram79 : Tree 12 := .close 10 0x9286869592859563958295628632653292712130
private theorem box12112_0_gram79_checked : box12112_0_gram79.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram77_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram79_run (by decide +kernel)

def box12112_0_gram77 : Tree 12 := .split 1 0x7283 2 3 (29519347427611) box12112_0_gram78 box12112_0_gram79
private theorem box12112_0_gram77_checked : box12112_0_gram77.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram76_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram77_run box12112_0_gram77_left_eq box12112_0_gram77_right_eq box12112_0_gram78_checked box12112_0_gram79_checked

private def box12112_0_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram76_right.bind (run row12112Orientation.signs 2 0x72838652))).map Grid.toRows)
private def box12112_0_gram80_run0 : Option (Grid 12) := box12112_0_gram80_run0Rows.map Grid.ofRows
private theorem box12112_0_gram80_run0_eq : (box12112_0_gram76_right.bind (run row12112Orientation.signs 2 0x72838652)) = box12112_0_gram80_run0 := by decide +kernel

private theorem box12112_0_gram80_run : box12112_0_gram76_right.bind (run row12112Orientation.signs 2 0x72838652) = box12112_0_gram80_run0 :=
  box12112_0_gram80_run0_eq

private def box12112_0_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram80_run0 0 0 2 3 (29519347427611) false).map Grid.toRows)
private def box12112_0_gram80_left : Option (Grid 12) := box12112_0_gram80_leftRows.map Grid.ofRows
private theorem box12112_0_gram80_left_eq : splitChild? row12112Orientation.signs box12112_0_gram80_run0 0 0 2 3 (29519347427611) false = box12112_0_gram80_left := by decide +kernel

private def box12112_0_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram80_run0 0 0 2 3 (29519347427611) true).map Grid.toRows)
private def box12112_0_gram80_right : Option (Grid 12) := box12112_0_gram80_rightRows.map Grid.ofRows
private theorem box12112_0_gram80_right_eq : splitChild? row12112Orientation.signs box12112_0_gram80_run0 0 0 2 3 (29519347427611) true = box12112_0_gram80_right := by decide +kernel

private def box12112_0_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram80_left.bind (run row12112Orientation.signs 25 0x8296928692859563869286526598639853989285956386929582936265326598928595639582538293628632653292712130))).map Grid.toRows)
private def box12112_0_gram81_run0 : Option (Grid 12) := box12112_0_gram81_run0Rows.map Grid.ofRows
private theorem box12112_0_gram81_run0_eq : (box12112_0_gram80_left.bind (run row12112Orientation.signs 25 0x8296928692859563869286526598639853989285956386929582936265326598928595639582538293628632653292712130)) = box12112_0_gram81_run0 := by decide +kernel

private theorem box12112_0_gram81_run : box12112_0_gram80_left.bind (run row12112Orientation.signs 25 0x8296928692859563869286526598639853989285956386929582936265326598928595639582538293628632653292712130) = box12112_0_gram81_run0 :=
  box12112_0_gram81_run0_eq

def box12112_0_gram81 : Tree 12 := .close 25 0x8296928692859563869286526598639853989285956386929582936265326598928595639582538293628632653292712130
private theorem box12112_0_gram81_checked : box12112_0_gram81.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram80_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram81_run (by decide +kernel)

private def box12112_0_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram80_right.bind (run row12112Orientation.signs 10 0x8296928692859563538293628632653292712130))).map Grid.toRows)
private def box12112_0_gram82_run0 : Option (Grid 12) := box12112_0_gram82_run0Rows.map Grid.ofRows
private theorem box12112_0_gram82_run0_eq : (box12112_0_gram80_right.bind (run row12112Orientation.signs 10 0x8296928692859563538293628632653292712130)) = box12112_0_gram82_run0 := by decide +kernel

private theorem box12112_0_gram82_run : box12112_0_gram80_right.bind (run row12112Orientation.signs 10 0x8296928692859563538293628632653292712130) = box12112_0_gram82_run0 :=
  box12112_0_gram82_run0_eq

def box12112_0_gram82 : Tree 12 := .close 10 0x8296928692859563538293628632653292712130
private theorem box12112_0_gram82_checked : box12112_0_gram82.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram80_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram82_run (by decide +kernel)

def box12112_0_gram80 : Tree 12 := .split 2 0x72838652 2 3 (29519347427611) box12112_0_gram81 box12112_0_gram82
private theorem box12112_0_gram80_checked : box12112_0_gram80.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram76_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram80_run box12112_0_gram80_left_eq box12112_0_gram80_right_eq box12112_0_gram81_checked box12112_0_gram82_checked

def box12112_0_gram76 : Tree 12 := .split 1 0x6532 2 8 (-132586579960204) box12112_0_gram77 box12112_0_gram80
private theorem box12112_0_gram76_checked : box12112_0_gram76.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram75_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram76_run box12112_0_gram76_left_eq box12112_0_gram76_right_eq box12112_0_gram77_checked box12112_0_gram80_checked

private def box12112_0_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram75_right.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_0_gram83_run0 : Option (Grid 12) := box12112_0_gram83_run0Rows.map Grid.ofRows
private theorem box12112_0_gram83_run0_eq : (box12112_0_gram75_right.bind (run row12112Orientation.signs 1 0x6532)) = box12112_0_gram83_run0 := by decide +kernel

private theorem box12112_0_gram83_run : box12112_0_gram75_right.bind (run row12112Orientation.signs 1 0x6532) = box12112_0_gram83_run0 :=
  box12112_0_gram83_run0_eq

private def box12112_0_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram83_run0 0 0 2 8 (-132586579960204) false).map Grid.toRows)
private def box12112_0_gram83_left : Option (Grid 12) := box12112_0_gram83_leftRows.map Grid.ofRows
private theorem box12112_0_gram83_left_eq : splitChild? row12112Orientation.signs box12112_0_gram83_run0 0 0 2 8 (-132586579960204) false = box12112_0_gram83_left := by decide +kernel

private def box12112_0_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram83_run0 0 0 2 8 (-132586579960204) true).map Grid.toRows)
private def box12112_0_gram83_right : Option (Grid 12) := box12112_0_gram83_rightRows.map Grid.ofRows
private theorem box12112_0_gram83_right_eq : splitChild? row12112Orientation.signs box12112_0_gram83_run0 0 0 2 8 (-132586579960204) true = box12112_0_gram83_right := by decide +kernel

private def box12112_0_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram83_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_0_gram84_run0 : Option (Grid 12) := box12112_0_gram84_run0Rows.map Grid.ofRows
private theorem box12112_0_gram84_run0_eq : (box12112_0_gram83_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_0_gram84_run0 := by decide +kernel

private theorem box12112_0_gram84_run : box12112_0_gram83_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_0_gram84_run0 :=
  box12112_0_gram84_run0_eq

private def box12112_0_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram84_run0 0 0 2 3 (29519347427611) false).map Grid.toRows)
private def box12112_0_gram84_left : Option (Grid 12) := box12112_0_gram84_leftRows.map Grid.ofRows
private theorem box12112_0_gram84_left_eq : splitChild? row12112Orientation.signs box12112_0_gram84_run0 0 0 2 3 (29519347427611) false = box12112_0_gram84_left := by decide +kernel

private def box12112_0_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram84_run0 0 0 2 3 (29519347427611) true).map Grid.toRows)
private def box12112_0_gram84_right : Option (Grid 12) := box12112_0_gram84_rightRows.map Grid.ofRows
private theorem box12112_0_gram84_right_eq : splitChild? row12112Orientation.signs box12112_0_gram84_run0 0 0 2 3 (29519347427611) true = box12112_0_gram84_right := by decide +kernel

private def box12112_0_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram84_left.bind (run row12112Orientation.signs 32 0x208782967296927676b376838692b37292859563b263b372653253989563b2639582b3729562b2639263b3729362b276768392839362863292717283865265322130))).map Grid.toRows)
private def box12112_0_gram85_run0 : Option (Grid 12) := box12112_0_gram85_run0Rows.map Grid.ofRows
private theorem box12112_0_gram85_run0_eq : (box12112_0_gram84_left.bind (run row12112Orientation.signs 32 0x208782967296927676b376838692b37292859563b263b372653253989563b2639582b3729562b2639263b3729362b276768392839362863292717283865265322130)) = box12112_0_gram85_run0 := by decide +kernel

private def box12112_0_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram85_run0.bind (run row12112Orientation.signs 1 0x2087))).map Grid.toRows)
private def box12112_0_gram85_run32 : Option (Grid 12) := box12112_0_gram85_run32Rows.map Grid.ofRows
private theorem box12112_0_gram85_run32_eq : (box12112_0_gram85_run0.bind (run row12112Orientation.signs 1 0x2087)) = box12112_0_gram85_run32 := by decide +kernel

private theorem box12112_0_gram85_run : box12112_0_gram84_left.bind (run row12112Orientation.signs 33 0x208782967296927676b376838692b37292859563b263b372653253989563b2639582b3729562b2639263b3729362b276768392839362863292717283865265322130) = box12112_0_gram85_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x208782967296927676b376838692b37292859563b263b372653253989563b2639582b3729562b2639263b3729362b276768392839362863292717283865265322130 box12112_0_gram85_run0_eq (box12112_0_gram85_run32_eq)

def box12112_0_gram85 : Tree 12 := .close 33 0x208782967296927676b376838692b37292859563b263b372653253989563b2639582b3729562b2639263b3729362b276768392839362863292717283865265322130
private theorem box12112_0_gram85_checked : box12112_0_gram85.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram84_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram85_run (by decide +kernel)

private def box12112_0_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram84_right.bind (run row12112Orientation.signs 13 0x9862865265989285956386929562926393628632653292712130))).map Grid.toRows)
private def box12112_0_gram86_run0 : Option (Grid 12) := box12112_0_gram86_run0Rows.map Grid.ofRows
private theorem box12112_0_gram86_run0_eq : (box12112_0_gram84_right.bind (run row12112Orientation.signs 13 0x9862865265989285956386929562926393628632653292712130)) = box12112_0_gram86_run0 := by decide +kernel

private theorem box12112_0_gram86_run : box12112_0_gram84_right.bind (run row12112Orientation.signs 13 0x9862865265989285956386929562926393628632653292712130) = box12112_0_gram86_run0 :=
  box12112_0_gram86_run0_eq

def box12112_0_gram86 : Tree 12 := .close 13 0x9862865265989285956386929562926393628632653292712130
private theorem box12112_0_gram86_checked : box12112_0_gram86.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram84_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram86_run (by decide +kernel)

def box12112_0_gram84 : Tree 12 := .split 1 0x7283 2 3 (29519347427611) box12112_0_gram85 box12112_0_gram86
private theorem box12112_0_gram84_checked : box12112_0_gram84.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram83_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram84_run box12112_0_gram84_left_eq box12112_0_gram84_right_eq box12112_0_gram85_checked box12112_0_gram86_checked

private def box12112_0_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram83_right.bind (run row12112Orientation.signs 2 0x72838652))).map Grid.toRows)
private def box12112_0_gram87_run0 : Option (Grid 12) := box12112_0_gram87_run0Rows.map Grid.ofRows
private theorem box12112_0_gram87_run0_eq : (box12112_0_gram83_right.bind (run row12112Orientation.signs 2 0x72838652)) = box12112_0_gram87_run0 := by decide +kernel

private theorem box12112_0_gram87_run : box12112_0_gram83_right.bind (run row12112Orientation.signs 2 0x72838652) = box12112_0_gram87_run0 :=
  box12112_0_gram87_run0_eq

private def box12112_0_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram87_run0 0 0 2 3 (29519347427611) false).map Grid.toRows)
private def box12112_0_gram87_left : Option (Grid 12) := box12112_0_gram87_leftRows.map Grid.ofRows
private theorem box12112_0_gram87_left_eq : splitChild? row12112Orientation.signs box12112_0_gram87_run0 0 0 2 3 (29519347427611) false = box12112_0_gram87_left := by decide +kernel

private def box12112_0_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram87_run0 0 0 2 3 (29519347427611) true).map Grid.toRows)
private def box12112_0_gram87_right : Option (Grid 12) := box12112_0_gram87_rightRows.map Grid.ofRows
private theorem box12112_0_gram87_right_eq : splitChild? row12112Orientation.signs box12112_0_gram87_run0 0 0 2 3 (29519347427611) true = box12112_0_gram87_right := by decide +kernel

private def box12112_0_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram87_left.bind (run row12112Orientation.signs 20 0xb273b263b387729676b3b873b832b387b873b863b263b372b2767683928372839362863292712130))).map Grid.toRows)
private def box12112_0_gram88_run0 : Option (Grid 12) := box12112_0_gram88_run0Rows.map Grid.ofRows
private theorem box12112_0_gram88_run0_eq : (box12112_0_gram87_left.bind (run row12112Orientation.signs 20 0xb273b263b387729676b3b873b832b387b873b863b263b372b2767683928372839362863292712130)) = box12112_0_gram88_run0 := by decide +kernel

private theorem box12112_0_gram88_run : box12112_0_gram87_left.bind (run row12112Orientation.signs 20 0xb273b263b387729676b3b873b832b387b873b863b263b372b2767683928372839362863292712130) = box12112_0_gram88_run0 :=
  box12112_0_gram88_run0_eq

def box12112_0_gram88 : Tree 12 := .close 20 0xb273b263b387729676b3b873b832b387b873b863b263b372b2767683928372839362863292712130
private theorem box12112_0_gram88_checked : box12112_0_gram88.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram87_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram88_run (by decide +kernel)

private def box12112_0_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram87_right.bind (run row12112Orientation.signs 32 0xb38776b3b873b832b387b873b263b832b387b873b263b832b387b873b832b387b263b832b387b873b832b263b372b263b372b263b372b263b372b27676837283863292712130))).map Grid.toRows)
private def box12112_0_gram89_run0 : Option (Grid 12) := box12112_0_gram89_run0Rows.map Grid.ofRows
private theorem box12112_0_gram89_run0_eq : (box12112_0_gram87_right.bind (run row12112Orientation.signs 32 0xb38776b3b873b832b387b873b263b832b387b873b263b832b387b873b832b387b263b832b387b873b832b263b372b263b372b263b372b263b372b27676837283863292712130)) = box12112_0_gram89_run0 := by decide +kernel

private def box12112_0_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram89_run0.bind (run row12112Orientation.signs 3 0xb38776b3b873))).map Grid.toRows)
private def box12112_0_gram89_run32 : Option (Grid 12) := box12112_0_gram89_run32Rows.map Grid.ofRows
private theorem box12112_0_gram89_run32_eq : (box12112_0_gram89_run0.bind (run row12112Orientation.signs 3 0xb38776b3b873)) = box12112_0_gram89_run32 := by decide +kernel

private theorem box12112_0_gram89_run : box12112_0_gram87_right.bind (run row12112Orientation.signs 35 0xb38776b3b873b832b387b873b263b832b387b873b263b832b387b873b832b387b263b832b387b873b832b263b372b263b372b263b372b263b372b27676837283863292712130) = box12112_0_gram89_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb38776b3b873b832b387b873b263b832b387b873b263b832b387b873b832b387b263b832b387b873b832b263b372b263b372b263b372b263b372b27676837283863292712130 box12112_0_gram89_run0_eq (box12112_0_gram89_run32_eq)

private def box12112_0_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram89_run32 0 0 3 6 (-51318714833769) false).map Grid.toRows)
private def box12112_0_gram89_left : Option (Grid 12) := box12112_0_gram89_leftRows.map Grid.ofRows
private theorem box12112_0_gram89_left_eq : splitChild? row12112Orientation.signs box12112_0_gram89_run32 0 0 3 6 (-51318714833769) false = box12112_0_gram89_left := by decide +kernel

private def box12112_0_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram89_run32 0 0 3 6 (-51318714833769) true).map Grid.toRows)
private def box12112_0_gram89_right : Option (Grid 12) := box12112_0_gram89_rightRows.map Grid.ofRows
private theorem box12112_0_gram89_right_eq : splitChild? row12112Orientation.signs box12112_0_gram89_run32 0 0 3 6 (-51318714833769) true = box12112_0_gram89_right := by decide +kernel

private def box12112_0_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram89_left.bind (run row12112Orientation.signs 9 0x829692869276928576b38693956393628632))).map Grid.toRows)
private def box12112_0_gram90_run0 : Option (Grid 12) := box12112_0_gram90_run0Rows.map Grid.ofRows
private theorem box12112_0_gram90_run0_eq : (box12112_0_gram89_left.bind (run row12112Orientation.signs 9 0x829692869276928576b38693956393628632)) = box12112_0_gram90_run0 := by decide +kernel

private theorem box12112_0_gram90_run : box12112_0_gram89_left.bind (run row12112Orientation.signs 9 0x829692869276928576b38693956393628632) = box12112_0_gram90_run0 :=
  box12112_0_gram90_run0_eq

def box12112_0_gram90 : Tree 12 := .close 9 0x829692869276928576b38693956393628632
private theorem box12112_0_gram90_checked : box12112_0_gram90.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram89_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram90_run (by decide +kernel)

private def box12112_0_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram89_right.bind (run row12112Orientation.signs 9 0x9286927676b3768386739263726393628632))).map Grid.toRows)
private def box12112_0_gram91_run0 : Option (Grid 12) := box12112_0_gram91_run0Rows.map Grid.ofRows
private theorem box12112_0_gram91_run0_eq : (box12112_0_gram89_right.bind (run row12112Orientation.signs 9 0x9286927676b3768386739263726393628632)) = box12112_0_gram91_run0 := by decide +kernel

private theorem box12112_0_gram91_run : box12112_0_gram89_right.bind (run row12112Orientation.signs 9 0x9286927676b3768386739263726393628632) = box12112_0_gram91_run0 :=
  box12112_0_gram91_run0_eq

def box12112_0_gram91 : Tree 12 := .close 9 0x9286927676b3768386739263726393628632
private theorem box12112_0_gram91_checked : box12112_0_gram91.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram89_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram91_run (by decide +kernel)

def box12112_0_gram89 : Tree 12 := .split 35 0xb38776b3b873b832b387b873b263b832b387b873b263b832b387b873b832b387b263b832b387b873b832b263b372b263b372b263b372b263b372b27676837283863292712130 3 6 (-51318714833769) box12112_0_gram90 box12112_0_gram91
private theorem box12112_0_gram89_checked : box12112_0_gram89.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram87_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram89_run box12112_0_gram89_left_eq box12112_0_gram89_right_eq box12112_0_gram90_checked box12112_0_gram91_checked

def box12112_0_gram87 : Tree 12 := .split 2 0x72838652 2 3 (29519347427611) box12112_0_gram88 box12112_0_gram89
private theorem box12112_0_gram87_checked : box12112_0_gram87.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram83_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram87_run box12112_0_gram87_left_eq box12112_0_gram87_right_eq box12112_0_gram88_checked box12112_0_gram89_checked

def box12112_0_gram83 : Tree 12 := .split 1 0x6532 2 8 (-132586579960204) box12112_0_gram84 box12112_0_gram87
private theorem box12112_0_gram83_checked : box12112_0_gram83.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram75_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram83_run box12112_0_gram83_left_eq box12112_0_gram83_right_eq box12112_0_gram84_checked box12112_0_gram87_checked

def box12112_0_gram75 : Tree 12 := .split 0 0x0 3 6 (-63475444163566) box12112_0_gram76 box12112_0_gram83
private theorem box12112_0_gram75_checked : box12112_0_gram75.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram74_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram75_run box12112_0_gram75_left_eq box12112_0_gram75_right_eq box12112_0_gram76_checked box12112_0_gram83_checked

private def box12112_0_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram74_right.bind (run row12112Orientation.signs 4 0x9271917272832130))).map Grid.toRows)
private def box12112_0_gram92_run0 : Option (Grid 12) := box12112_0_gram92_run0Rows.map Grid.ofRows
private theorem box12112_0_gram92_run0_eq : (box12112_0_gram74_right.bind (run row12112Orientation.signs 4 0x9271917272832130)) = box12112_0_gram92_run0 := by decide +kernel

private theorem box12112_0_gram92_run : box12112_0_gram74_right.bind (run row12112Orientation.signs 4 0x9271917272832130) = box12112_0_gram92_run0 :=
  box12112_0_gram92_run0_eq

private def box12112_0_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram92_run0 0 0 3 6 (-63475444163566) false).map Grid.toRows)
private def box12112_0_gram92_left : Option (Grid 12) := box12112_0_gram92_leftRows.map Grid.ofRows
private theorem box12112_0_gram92_left_eq : splitChild? row12112Orientation.signs box12112_0_gram92_run0 0 0 3 6 (-63475444163566) false = box12112_0_gram92_left := by decide +kernel

private def box12112_0_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram92_run0 0 0 3 6 (-63475444163566) true).map Grid.toRows)
private def box12112_0_gram92_right : Option (Grid 12) := box12112_0_gram92_rightRows.map Grid.ofRows
private theorem box12112_0_gram92_right_eq : splitChild? row12112Orientation.signs box12112_0_gram92_run0 0 0 3 6 (-63475444163566) true = box12112_0_gram92_right := by decide +kernel

private def box12112_0_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram92_left.bind (run row12112Orientation.signs 19 0x9286869592859563958295628632927165988296728391728632829672639562936286326532))).map Grid.toRows)
private def box12112_0_gram93_run0 : Option (Grid 12) := box12112_0_gram93_run0Rows.map Grid.ofRows
private theorem box12112_0_gram93_run0_eq : (box12112_0_gram92_left.bind (run row12112Orientation.signs 19 0x9286869592859563958295628632927165988296728391728632829672639562936286326532)) = box12112_0_gram93_run0 := by decide +kernel

private theorem box12112_0_gram93_run : box12112_0_gram92_left.bind (run row12112Orientation.signs 19 0x9286869592859563958295628632927165988296728391728632829672639562936286326532) = box12112_0_gram93_run0 :=
  box12112_0_gram93_run0_eq

def box12112_0_gram93 : Tree 12 := .close 19 0x9286869592859563958295628632927165988296728391728632829672639562936286326532
private theorem box12112_0_gram93_checked : box12112_0_gram93.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram92_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram93_run (by decide +kernel)

private def box12112_0_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram92_right.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_0_gram94_run0 : Option (Grid 12) := box12112_0_gram94_run0Rows.map Grid.ofRows
private theorem box12112_0_gram94_run0_eq : (box12112_0_gram92_right.bind (run row12112Orientation.signs 1 0x7263)) = box12112_0_gram94_run0 := by decide +kernel

private theorem box12112_0_gram94_run : box12112_0_gram92_right.bind (run row12112Orientation.signs 1 0x7263) = box12112_0_gram94_run0 :=
  box12112_0_gram94_run0_eq

private def box12112_0_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram94_run0 0 0 2 8 (-132586579960204) false).map Grid.toRows)
private def box12112_0_gram94_left : Option (Grid 12) := box12112_0_gram94_leftRows.map Grid.ofRows
private theorem box12112_0_gram94_left_eq : splitChild? row12112Orientation.signs box12112_0_gram94_run0 0 0 2 8 (-132586579960204) false = box12112_0_gram94_left := by decide +kernel

private def box12112_0_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram94_run0 0 0 2 8 (-132586579960204) true).map Grid.toRows)
private def box12112_0_gram94_right : Option (Grid 12) := box12112_0_gram94_rightRows.map Grid.ofRows
private theorem box12112_0_gram94_right_eq : splitChild? row12112Orientation.signs box12112_0_gram94_run0 0 0 2 8 (-132586579960204) true = box12112_0_gram94_right := by decide +kernel

private def box12112_0_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram94_left.bind (run row12112Orientation.signs 6 0x829692868692863292717283))).map Grid.toRows)
private def box12112_0_gram95_run0 : Option (Grid 12) := box12112_0_gram95_run0Rows.map Grid.ofRows
private theorem box12112_0_gram95_run0_eq : (box12112_0_gram94_left.bind (run row12112Orientation.signs 6 0x829692868692863292717283)) = box12112_0_gram95_run0 := by decide +kernel

private theorem box12112_0_gram95_run : box12112_0_gram94_left.bind (run row12112Orientation.signs 6 0x829692868692863292717283) = box12112_0_gram95_run0 :=
  box12112_0_gram95_run0_eq

def box12112_0_gram95 : Tree 12 := .close 6 0x829692868692863292717283
private theorem box12112_0_gram95_checked : box12112_0_gram95.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram94_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram95_run (by decide +kernel)

private theorem box12112_0_gram96_run : box12112_0_gram94_right.bind (run row12112Orientation.signs 0 0x0) = box12112_0_gram94_right :=
  run_from_zero row12112Orientation.signs 0 box12112_0_gram94_right

private def box12112_0_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram94_right 0 0 2 3 (61338286135015) false).map Grid.toRows)
private def box12112_0_gram96_left : Option (Grid 12) := box12112_0_gram96_leftRows.map Grid.ofRows
private theorem box12112_0_gram96_left_eq : splitChild? row12112Orientation.signs box12112_0_gram94_right 0 0 2 3 (61338286135015) false = box12112_0_gram96_left := by decide +kernel

private def box12112_0_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram94_right 0 0 2 3 (61338286135015) true).map Grid.toRows)
private def box12112_0_gram96_right : Option (Grid 12) := box12112_0_gram96_rightRows.map Grid.ofRows
private theorem box12112_0_gram96_right_eq : splitChild? row12112Orientation.signs box12112_0_gram94_right 0 0 2 3 (61338286135015) true = box12112_0_gram96_right := by decide +kernel

private def box12112_0_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram96_left.bind (run row12112Orientation.signs 20 0x82969286928595628652659892859563869265326598539892859563958295629263936286326532))).map Grid.toRows)
private def box12112_0_gram97_run0 : Option (Grid 12) := box12112_0_gram97_run0Rows.map Grid.ofRows
private theorem box12112_0_gram97_run0_eq : (box12112_0_gram96_left.bind (run row12112Orientation.signs 20 0x82969286928595628652659892859563869265326598539892859563958295629263936286326532)) = box12112_0_gram97_run0 := by decide +kernel

private theorem box12112_0_gram97_run : box12112_0_gram96_left.bind (run row12112Orientation.signs 20 0x82969286928595628652659892859563869265326598539892859563958295629263936286326532) = box12112_0_gram97_run0 :=
  box12112_0_gram97_run0_eq

def box12112_0_gram97 : Tree 12 := .close 20 0x82969286928595628652659892859563869265326598539892859563958295629263936286326532
private theorem box12112_0_gram97_checked : box12112_0_gram97.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram96_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram97_run (by decide +kernel)

private def box12112_0_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram96_right.bind (run row12112Orientation.signs 8 0x82969285956395628632653292712130))).map Grid.toRows)
private def box12112_0_gram98_run0 : Option (Grid 12) := box12112_0_gram98_run0Rows.map Grid.ofRows
private theorem box12112_0_gram98_run0_eq : (box12112_0_gram96_right.bind (run row12112Orientation.signs 8 0x82969285956395628632653292712130)) = box12112_0_gram98_run0 := by decide +kernel

private theorem box12112_0_gram98_run : box12112_0_gram96_right.bind (run row12112Orientation.signs 8 0x82969285956395628632653292712130) = box12112_0_gram98_run0 :=
  box12112_0_gram98_run0_eq

def box12112_0_gram98 : Tree 12 := .close 8 0x82969285956395628632653292712130
private theorem box12112_0_gram98_checked : box12112_0_gram98.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram96_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram98_run (by decide +kernel)

def box12112_0_gram96 : Tree 12 := .split 0 0x0 2 3 (61338286135015) box12112_0_gram97 box12112_0_gram98
private theorem box12112_0_gram96_checked : box12112_0_gram96.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram94_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram96_run box12112_0_gram96_left_eq box12112_0_gram96_right_eq box12112_0_gram97_checked box12112_0_gram98_checked

def box12112_0_gram94 : Tree 12 := .split 1 0x7263 2 8 (-132586579960204) box12112_0_gram95 box12112_0_gram96
private theorem box12112_0_gram94_checked : box12112_0_gram94.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram92_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram94_run box12112_0_gram94_left_eq box12112_0_gram94_right_eq box12112_0_gram95_checked box12112_0_gram96_checked

def box12112_0_gram92 : Tree 12 := .split 4 0x9271917272832130 3 6 (-63475444163566) box12112_0_gram93 box12112_0_gram94
private theorem box12112_0_gram92_checked : box12112_0_gram92.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram74_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram92_run box12112_0_gram92_left_eq box12112_0_gram92_right_eq box12112_0_gram93_checked box12112_0_gram94_checked

def box12112_0_gram74 : Tree 12 := .split 0 0x0 2 3 (45428816781313) box12112_0_gram75 box12112_0_gram92
private theorem box12112_0_gram74_checked : box12112_0_gram74.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram58_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram74_run box12112_0_gram74_left_eq box12112_0_gram74_right_eq box12112_0_gram75_checked box12112_0_gram92_checked

def box12112_0_gram58 : Tree 12 := .split 2 0xb2637263 2 8 (-156381920337463) box12112_0_gram59 box12112_0_gram74
theorem box12112_0_gram58_checked : box12112_0_gram58.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram57_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram58_run box12112_0_gram58_left_eq box12112_0_gram58_right_eq box12112_0_gram59_checked box12112_0_gram74_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
