module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box04.Bounds

/-! # Gram checks for row 12112 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_4_gram58_run : box12112_4_gram57_left.bind (run row12112Orientation.signs 0 0x0) = box12112_4_gram57_left :=
  run_from_zero row12112Orientation.signs 0 box12112_4_gram57_left

private def box12112_4_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram57_left 0 0 2 8 (-157471987160356) false).map Grid.toRows)
private def box12112_4_gram58_left : Option (Grid 12) := box12112_4_gram58_leftRows.map Grid.ofRows
private theorem box12112_4_gram58_left_eq : splitChild? row12112Orientation.signs box12112_4_gram57_left 0 0 2 8 (-157471987160356) false = box12112_4_gram58_left := by decide +kernel

private def box12112_4_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram57_left 0 0 2 8 (-157471987160356) true).map Grid.toRows)
private def box12112_4_gram58_right : Option (Grid 12) := box12112_4_gram58_rightRows.map Grid.ofRows
private theorem box12112_4_gram58_right_eq : splitChild? row12112Orientation.signs box12112_4_gram57_left 0 0 2 8 (-157471987160356) true = box12112_4_gram58_right := by decide +kernel

private theorem box12112_4_gram59_run : box12112_4_gram58_left.bind (run row12112Orientation.signs 0 0x0) = box12112_4_gram58_left :=
  run_from_zero row12112Orientation.signs 0 box12112_4_gram58_left

private def box12112_4_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram58_left 0 0 2 3 (46583895623567) false).map Grid.toRows)
private def box12112_4_gram59_left : Option (Grid 12) := box12112_4_gram59_leftRows.map Grid.ofRows
private theorem box12112_4_gram59_left_eq : splitChild? row12112Orientation.signs box12112_4_gram58_left 0 0 2 3 (46583895623567) false = box12112_4_gram59_left := by decide +kernel

private def box12112_4_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram58_left 0 0 2 3 (46583895623567) true).map Grid.toRows)
private def box12112_4_gram59_right : Option (Grid 12) := box12112_4_gram59_rightRows.map Grid.ofRows
private theorem box12112_4_gram59_right_eq : splitChild? row12112Orientation.signs box12112_4_gram58_left 0 0 2 3 (46583895623567) true = box12112_4_gram59_right := by decide +kernel

private def box12112_4_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram59_left.bind (run row12112Orientation.signs 2 0x72838632))).map Grid.toRows)
private def box12112_4_gram60_run0 : Option (Grid 12) := box12112_4_gram60_run0Rows.map Grid.ofRows
private theorem box12112_4_gram60_run0_eq : (box12112_4_gram59_left.bind (run row12112Orientation.signs 2 0x72838632)) = box12112_4_gram60_run0 := by decide +kernel

private theorem box12112_4_gram60_run : box12112_4_gram59_left.bind (run row12112Orientation.signs 2 0x72838632) = box12112_4_gram60_run0 :=
  box12112_4_gram60_run0_eq

private def box12112_4_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram60_run0 0 0 3 6 (-61565551112582) false).map Grid.toRows)
private def box12112_4_gram60_left : Option (Grid 12) := box12112_4_gram60_leftRows.map Grid.ofRows
private theorem box12112_4_gram60_left_eq : splitChild? row12112Orientation.signs box12112_4_gram60_run0 0 0 3 6 (-61565551112582) false = box12112_4_gram60_left := by decide +kernel

private def box12112_4_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram60_run0 0 0 3 6 (-61565551112582) true).map Grid.toRows)
private def box12112_4_gram60_right : Option (Grid 12) := box12112_4_gram60_rightRows.map Grid.ofRows
private theorem box12112_4_gram60_right_eq : splitChild? row12112Orientation.signs box12112_4_gram60_run0 0 0 3 6 (-61565551112582) true = box12112_4_gram60_right := by decide +kernel

private def box12112_4_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram60_left.bind (run row12112Orientation.signs 3 0x867372638632))).map Grid.toRows)
private def box12112_4_gram61_run0 : Option (Grid 12) := box12112_4_gram61_run0Rows.map Grid.ofRows
private theorem box12112_4_gram61_run0_eq : (box12112_4_gram60_left.bind (run row12112Orientation.signs 3 0x867372638632)) = box12112_4_gram61_run0 := by decide +kernel

private theorem box12112_4_gram61_run : box12112_4_gram60_left.bind (run row12112Orientation.signs 3 0x867372638632) = box12112_4_gram61_run0 :=
  box12112_4_gram61_run0_eq

private def box12112_4_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram61_run0 0 0 2 8 (-181091730033101) false).map Grid.toRows)
private def box12112_4_gram61_left : Option (Grid 12) := box12112_4_gram61_leftRows.map Grid.ofRows
private theorem box12112_4_gram61_left_eq : splitChild? row12112Orientation.signs box12112_4_gram61_run0 0 0 2 8 (-181091730033101) false = box12112_4_gram61_left := by decide +kernel

private def box12112_4_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram61_run0 0 0 2 8 (-181091730033101) true).map Grid.toRows)
private def box12112_4_gram61_right : Option (Grid 12) := box12112_4_gram61_rightRows.map Grid.ofRows
private theorem box12112_4_gram61_right_eq : splitChild? row12112Orientation.signs box12112_4_gram61_run0 0 0 2 8 (-181091730033101) true = box12112_4_gram61_right := by decide +kernel

private def box12112_4_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram61_left.bind (run row12112Orientation.signs 1 0x5283))).map Grid.toRows)
private def box12112_4_gram62_run0 : Option (Grid 12) := box12112_4_gram62_run0Rows.map Grid.ofRows
private theorem box12112_4_gram62_run0_eq : (box12112_4_gram61_left.bind (run row12112Orientation.signs 1 0x5283)) = box12112_4_gram62_run0 := by decide +kernel

private theorem box12112_4_gram62_run : box12112_4_gram61_left.bind (run row12112Orientation.signs 1 0x5283) = box12112_4_gram62_run0 :=
  box12112_4_gram62_run0_eq

def box12112_4_gram62 : Tree 12 := .close 1 0x5283
private theorem box12112_4_gram62_checked : box12112_4_gram62.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram61_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram62_run (by decide +kernel)

private def box12112_4_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram61_right.bind (run row12112Orientation.signs 1 0x9286))).map Grid.toRows)
private def box12112_4_gram63_run0 : Option (Grid 12) := box12112_4_gram63_run0Rows.map Grid.ofRows
private theorem box12112_4_gram63_run0_eq : (box12112_4_gram61_right.bind (run row12112Orientation.signs 1 0x9286)) = box12112_4_gram63_run0 := by decide +kernel

private theorem box12112_4_gram63_run : box12112_4_gram61_right.bind (run row12112Orientation.signs 1 0x9286) = box12112_4_gram63_run0 :=
  box12112_4_gram63_run0_eq

private def box12112_4_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram63_run0 0 0 2 3 (31168712773726) false).map Grid.toRows)
private def box12112_4_gram63_left : Option (Grid 12) := box12112_4_gram63_leftRows.map Grid.ofRows
private theorem box12112_4_gram63_left_eq : splitChild? row12112Orientation.signs box12112_4_gram63_run0 0 0 2 3 (31168712773726) false = box12112_4_gram63_left := by decide +kernel

private def box12112_4_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram63_run0 0 0 2 3 (31168712773726) true).map Grid.toRows)
private def box12112_4_gram63_right : Option (Grid 12) := box12112_4_gram63_rightRows.map Grid.ofRows
private theorem box12112_4_gram63_right_eq : splitChild? row12112Orientation.signs box12112_4_gram63_run0 0 0 2 3 (31168712773726) true = box12112_4_gram63_right := by decide +kernel

private def box12112_4_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram63_left.bind (run row12112Orientation.signs 9 0x928686959285956395829362653292712130))).map Grid.toRows)
private def box12112_4_gram64_run0 : Option (Grid 12) := box12112_4_gram64_run0Rows.map Grid.ofRows
private theorem box12112_4_gram64_run0_eq : (box12112_4_gram63_left.bind (run row12112Orientation.signs 9 0x928686959285956395829362653292712130)) = box12112_4_gram64_run0 := by decide +kernel

private theorem box12112_4_gram64_run : box12112_4_gram63_left.bind (run row12112Orientation.signs 9 0x928686959285956395829362653292712130) = box12112_4_gram64_run0 :=
  box12112_4_gram64_run0_eq

def box12112_4_gram64 : Tree 12 := .close 9 0x928686959285956395829362653292712130
private theorem box12112_4_gram64_checked : box12112_4_gram64.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram63_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram64_run (by decide +kernel)

private def box12112_4_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram63_right.bind (run row12112Orientation.signs 10 0x9285926565939563958295629362653292712130))).map Grid.toRows)
private def box12112_4_gram65_run0 : Option (Grid 12) := box12112_4_gram65_run0Rows.map Grid.ofRows
private theorem box12112_4_gram65_run0_eq : (box12112_4_gram63_right.bind (run row12112Orientation.signs 10 0x9285926565939563958295629362653292712130)) = box12112_4_gram65_run0 := by decide +kernel

private theorem box12112_4_gram65_run : box12112_4_gram63_right.bind (run row12112Orientation.signs 10 0x9285926565939563958295629362653292712130) = box12112_4_gram65_run0 :=
  box12112_4_gram65_run0_eq

def box12112_4_gram65 : Tree 12 := .close 10 0x9285926565939563958295629362653292712130
private theorem box12112_4_gram65_checked : box12112_4_gram65.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram63_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram65_run (by decide +kernel)

def box12112_4_gram63 : Tree 12 := .split 1 0x9286 2 3 (31168712773726) box12112_4_gram64 box12112_4_gram65
private theorem box12112_4_gram63_checked : box12112_4_gram63.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram61_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram63_run box12112_4_gram63_left_eq box12112_4_gram63_right_eq box12112_4_gram64_checked box12112_4_gram65_checked

def box12112_4_gram61 : Tree 12 := .split 3 0x867372638632 2 8 (-181091730033101) box12112_4_gram62 box12112_4_gram63
private theorem box12112_4_gram61_checked : box12112_4_gram61.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram60_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram61_run box12112_4_gram61_left_eq box12112_4_gram61_right_eq box12112_4_gram62_checked box12112_4_gram63_checked

private def box12112_4_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram60_right.bind (run row12112Orientation.signs 5 0x75637683867372636532))).map Grid.toRows)
private def box12112_4_gram66_run0 : Option (Grid 12) := box12112_4_gram66_run0Rows.map Grid.ofRows
private theorem box12112_4_gram66_run0_eq : (box12112_4_gram60_right.bind (run row12112Orientation.signs 5 0x75637683867372636532)) = box12112_4_gram66_run0 := by decide +kernel

private theorem box12112_4_gram66_run : box12112_4_gram60_right.bind (run row12112Orientation.signs 5 0x75637683867372636532) = box12112_4_gram66_run0 :=
  box12112_4_gram66_run0_eq

private def box12112_4_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram66_run0 0 0 2 8 (-181091730033101) false).map Grid.toRows)
private def box12112_4_gram66_left : Option (Grid 12) := box12112_4_gram66_leftRows.map Grid.ofRows
private theorem box12112_4_gram66_left_eq : splitChild? row12112Orientation.signs box12112_4_gram66_run0 0 0 2 8 (-181091730033101) false = box12112_4_gram66_left := by decide +kernel

private def box12112_4_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram66_run0 0 0 2 8 (-181091730033101) true).map Grid.toRows)
private def box12112_4_gram66_right : Option (Grid 12) := box12112_4_gram66_rightRows.map Grid.ofRows
private theorem box12112_4_gram66_right_eq : splitChild? row12112Orientation.signs box12112_4_gram66_run0 0 0 2 8 (-181091730033101) true = box12112_4_gram66_right := by decide +kernel

private def box12112_4_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram66_left.bind (run row12112Orientation.signs 1 0x5283))).map Grid.toRows)
private def box12112_4_gram67_run0 : Option (Grid 12) := box12112_4_gram67_run0Rows.map Grid.ofRows
private theorem box12112_4_gram67_run0_eq : (box12112_4_gram66_left.bind (run row12112Orientation.signs 1 0x5283)) = box12112_4_gram67_run0 := by decide +kernel

private theorem box12112_4_gram67_run : box12112_4_gram66_left.bind (run row12112Orientation.signs 1 0x5283) = box12112_4_gram67_run0 :=
  box12112_4_gram67_run0_eq

def box12112_4_gram67 : Tree 12 := .close 1 0x5283
private theorem box12112_4_gram67_checked : box12112_4_gram67.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram66_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram67_run (by decide +kernel)

private theorem box12112_4_gram68_run : box12112_4_gram66_right.bind (run row12112Orientation.signs 0 0x0) = box12112_4_gram66_right :=
  run_from_zero row12112Orientation.signs 0 box12112_4_gram66_right

private def box12112_4_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram66_right 0 0 2 3 (31168712773726) false).map Grid.toRows)
private def box12112_4_gram68_left : Option (Grid 12) := box12112_4_gram68_leftRows.map Grid.ofRows
private theorem box12112_4_gram68_left_eq : splitChild? row12112Orientation.signs box12112_4_gram66_right 0 0 2 3 (31168712773726) false = box12112_4_gram68_left := by decide +kernel

private def box12112_4_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram66_right 0 0 2 3 (31168712773726) true).map Grid.toRows)
private def box12112_4_gram68_right : Option (Grid 12) := box12112_4_gram68_rightRows.map Grid.ofRows
private theorem box12112_4_gram68_right_eq : splitChild? row12112Orientation.signs box12112_4_gram66_right 0 0 2 3 (31168712773726) true = box12112_4_gram68_right := by decide +kernel

private def box12112_4_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram68_left.bind (run row12112Orientation.signs 7 0x9582728575327285753292712130))).map Grid.toRows)
private def box12112_4_gram69_run0 : Option (Grid 12) := box12112_4_gram69_run0Rows.map Grid.ofRows
private theorem box12112_4_gram69_run0_eq : (box12112_4_gram68_left.bind (run row12112Orientation.signs 7 0x9582728575327285753292712130)) = box12112_4_gram69_run0 := by decide +kernel

private theorem box12112_4_gram69_run : box12112_4_gram68_left.bind (run row12112Orientation.signs 7 0x9582728575327285753292712130) = box12112_4_gram69_run0 :=
  box12112_4_gram69_run0_eq

private def box12112_4_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram69_run0 0 0 3 6 (-49462050020836) false).map Grid.toRows)
private def box12112_4_gram69_left : Option (Grid 12) := box12112_4_gram69_leftRows.map Grid.ofRows
private theorem box12112_4_gram69_left_eq : splitChild? row12112Orientation.signs box12112_4_gram69_run0 0 0 3 6 (-49462050020836) false = box12112_4_gram69_left := by decide +kernel

private def box12112_4_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram69_run0 0 0 3 6 (-49462050020836) true).map Grid.toRows)
private def box12112_4_gram69_right : Option (Grid 12) := box12112_4_gram69_rightRows.map Grid.ofRows
private theorem box12112_4_gram69_right_eq : splitChild? row12112Orientation.signs box12112_4_gram69_run0 0 0 3 6 (-49462050020836) true = box12112_4_gram69_right := by decide +kernel

private def box12112_4_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram69_left.bind (run row12112Orientation.signs 5 0x92868695928595636532))).map Grid.toRows)
private def box12112_4_gram70_run0 : Option (Grid 12) := box12112_4_gram70_run0Rows.map Grid.ofRows
private theorem box12112_4_gram70_run0_eq : (box12112_4_gram69_left.bind (run row12112Orientation.signs 5 0x92868695928595636532)) = box12112_4_gram70_run0 := by decide +kernel

private theorem box12112_4_gram70_run : box12112_4_gram69_left.bind (run row12112Orientation.signs 5 0x92868695928595636532) = box12112_4_gram70_run0 :=
  box12112_4_gram70_run0_eq

def box12112_4_gram70 : Tree 12 := .close 5 0x92868695928595636532
private theorem box12112_4_gram70_checked : box12112_4_gram70.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram69_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram70_run (by decide +kernel)

private def box12112_4_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram69_right.bind (run row12112Orientation.signs 2 0x93626532))).map Grid.toRows)
private def box12112_4_gram71_run0 : Option (Grid 12) := box12112_4_gram71_run0Rows.map Grid.ofRows
private theorem box12112_4_gram71_run0_eq : (box12112_4_gram69_right.bind (run row12112Orientation.signs 2 0x93626532)) = box12112_4_gram71_run0 := by decide +kernel

private theorem box12112_4_gram71_run : box12112_4_gram69_right.bind (run row12112Orientation.signs 2 0x93626532) = box12112_4_gram71_run0 :=
  box12112_4_gram71_run0_eq

private def box12112_4_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram71_run0 0 0 2 8 (-169281858596729) false).map Grid.toRows)
private def box12112_4_gram71_left : Option (Grid 12) := box12112_4_gram71_leftRows.map Grid.ofRows
private theorem box12112_4_gram71_left_eq : splitChild? row12112Orientation.signs box12112_4_gram71_run0 0 0 2 8 (-169281858596729) false = box12112_4_gram71_left := by decide +kernel

private def box12112_4_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram71_run0 0 0 2 8 (-169281858596729) true).map Grid.toRows)
private def box12112_4_gram71_right : Option (Grid 12) := box12112_4_gram71_rightRows.map Grid.ofRows
private theorem box12112_4_gram71_right_eq : splitChild? row12112Orientation.signs box12112_4_gram71_run0 0 0 2 8 (-169281858596729) true = box12112_4_gram71_right := by decide +kernel

private def box12112_4_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram71_left.bind (run row12112Orientation.signs 11 0x98638653539693659582927192869183865286328132))).map Grid.toRows)
private def box12112_4_gram72_run0 : Option (Grid 12) := box12112_4_gram72_run0Rows.map Grid.ofRows
private theorem box12112_4_gram72_run0_eq : (box12112_4_gram71_left.bind (run row12112Orientation.signs 11 0x98638653539693659582927192869183865286328132)) = box12112_4_gram72_run0 := by decide +kernel

private theorem box12112_4_gram72_run : box12112_4_gram71_left.bind (run row12112Orientation.signs 11 0x98638653539693659582927192869183865286328132) = box12112_4_gram72_run0 :=
  box12112_4_gram72_run0_eq

def box12112_4_gram72 : Tree 12 := .close 11 0x98638653539693659582927192869183865286328132
private theorem box12112_4_gram72_checked : box12112_4_gram72.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram71_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram72_run (by decide +kernel)

private def box12112_4_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram71_right.bind (run row12112Orientation.signs 2 0x92868652))).map Grid.toRows)
private def box12112_4_gram73_run0 : Option (Grid 12) := box12112_4_gram73_run0Rows.map Grid.ofRows
private theorem box12112_4_gram73_run0_eq : (box12112_4_gram71_right.bind (run row12112Orientation.signs 2 0x92868652)) = box12112_4_gram73_run0 := by decide +kernel

private theorem box12112_4_gram73_run : box12112_4_gram71_right.bind (run row12112Orientation.signs 2 0x92868652) = box12112_4_gram73_run0 :=
  box12112_4_gram73_run0_eq

private def box12112_4_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram73_run0 0 0 2 3 (23461121348806) false).map Grid.toRows)
private def box12112_4_gram73_left : Option (Grid 12) := box12112_4_gram73_leftRows.map Grid.ofRows
private theorem box12112_4_gram73_left_eq : splitChild? row12112Orientation.signs box12112_4_gram73_run0 0 0 2 3 (23461121348806) false = box12112_4_gram73_left := by decide +kernel

private def box12112_4_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram73_run0 0 0 2 3 (23461121348806) true).map Grid.toRows)
private def box12112_4_gram73_right : Option (Grid 12) := box12112_4_gram73_rightRows.map Grid.ofRows
private theorem box12112_4_gram73_right_eq : splitChild? row12112Orientation.signs box12112_4_gram73_run0 0 0 2 3 (23461121348806) true = box12112_4_gram73_right := by decide +kernel

private def box12112_4_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram73_left.bind (run row12112Orientation.signs 7 0x9276928576837283956386326532))).map Grid.toRows)
private def box12112_4_gram74_run0 : Option (Grid 12) := box12112_4_gram74_run0Rows.map Grid.ofRows
private theorem box12112_4_gram74_run0_eq : (box12112_4_gram73_left.bind (run row12112Orientation.signs 7 0x9276928576837283956386326532)) = box12112_4_gram74_run0 := by decide +kernel

private theorem box12112_4_gram74_run : box12112_4_gram73_left.bind (run row12112Orientation.signs 7 0x9276928576837283956386326532) = box12112_4_gram74_run0 :=
  box12112_4_gram74_run0_eq

def box12112_4_gram74 : Tree 12 := .close 7 0x9276928576837283956386326532
private theorem box12112_4_gram74_checked : box12112_4_gram74.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram73_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram74_run (by decide +kernel)

private def box12112_4_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram73_right.bind (run row12112Orientation.signs 7 0x9285928395639362653292712130))).map Grid.toRows)
private def box12112_4_gram75_run0 : Option (Grid 12) := box12112_4_gram75_run0Rows.map Grid.ofRows
private theorem box12112_4_gram75_run0_eq : (box12112_4_gram73_right.bind (run row12112Orientation.signs 7 0x9285928395639362653292712130)) = box12112_4_gram75_run0 := by decide +kernel

private theorem box12112_4_gram75_run : box12112_4_gram73_right.bind (run row12112Orientation.signs 7 0x9285928395639362653292712130) = box12112_4_gram75_run0 :=
  box12112_4_gram75_run0_eq

def box12112_4_gram75 : Tree 12 := .close 7 0x9285928395639362653292712130
private theorem box12112_4_gram75_checked : box12112_4_gram75.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram73_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram75_run (by decide +kernel)

def box12112_4_gram73 : Tree 12 := .split 2 0x92868652 2 3 (23461121348806) box12112_4_gram74 box12112_4_gram75
private theorem box12112_4_gram73_checked : box12112_4_gram73.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram71_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram73_run box12112_4_gram73_left_eq box12112_4_gram73_right_eq box12112_4_gram74_checked box12112_4_gram75_checked

def box12112_4_gram71 : Tree 12 := .split 2 0x93626532 2 8 (-169281858596729) box12112_4_gram72 box12112_4_gram73
private theorem box12112_4_gram71_checked : box12112_4_gram71.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram69_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram71_run box12112_4_gram71_left_eq box12112_4_gram71_right_eq box12112_4_gram72_checked box12112_4_gram73_checked

def box12112_4_gram69 : Tree 12 := .split 7 0x9582728575327285753292712130 3 6 (-49462050020836) box12112_4_gram70 box12112_4_gram71
private theorem box12112_4_gram69_checked : box12112_4_gram69.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram68_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram69_run box12112_4_gram69_left_eq box12112_4_gram69_right_eq box12112_4_gram70_checked box12112_4_gram71_checked

private def box12112_4_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram68_right.bind (run row12112Orientation.signs 7 0x8296928692639362863292712130))).map Grid.toRows)
private def box12112_4_gram76_run0 : Option (Grid 12) := box12112_4_gram76_run0Rows.map Grid.ofRows
private theorem box12112_4_gram76_run0_eq : (box12112_4_gram68_right.bind (run row12112Orientation.signs 7 0x8296928692639362863292712130)) = box12112_4_gram76_run0 := by decide +kernel

private theorem box12112_4_gram76_run : box12112_4_gram68_right.bind (run row12112Orientation.signs 7 0x8296928692639362863292712130) = box12112_4_gram76_run0 :=
  box12112_4_gram76_run0_eq

def box12112_4_gram76 : Tree 12 := .close 7 0x8296928692639362863292712130
private theorem box12112_4_gram76_checked : box12112_4_gram76.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram68_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram76_run (by decide +kernel)

def box12112_4_gram68 : Tree 12 := .split 0 0x0 2 3 (31168712773726) box12112_4_gram69 box12112_4_gram76
private theorem box12112_4_gram68_checked : box12112_4_gram68.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram66_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram68_run box12112_4_gram68_left_eq box12112_4_gram68_right_eq box12112_4_gram69_checked box12112_4_gram76_checked

def box12112_4_gram66 : Tree 12 := .split 5 0x75637683867372636532 2 8 (-181091730033101) box12112_4_gram67 box12112_4_gram68
private theorem box12112_4_gram66_checked : box12112_4_gram66.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram60_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram66_run box12112_4_gram66_left_eq box12112_4_gram66_right_eq box12112_4_gram67_checked box12112_4_gram68_checked

def box12112_4_gram60 : Tree 12 := .split 2 0x72838632 3 6 (-61565551112582) box12112_4_gram61 box12112_4_gram66
private theorem box12112_4_gram60_checked : box12112_4_gram60.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram59_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram60_run box12112_4_gram60_left_eq box12112_4_gram60_right_eq box12112_4_gram61_checked box12112_4_gram66_checked

private def box12112_4_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram59_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_4_gram77_run0 : Option (Grid 12) := box12112_4_gram77_run0Rows.map Grid.ofRows
private theorem box12112_4_gram77_run0_eq : (box12112_4_gram59_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_4_gram77_run0 := by decide +kernel

private theorem box12112_4_gram77_run : box12112_4_gram59_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_4_gram77_run0 :=
  box12112_4_gram77_run0_eq

def box12112_4_gram77 : Tree 12 := .close 1 0x8032
private theorem box12112_4_gram77_checked : box12112_4_gram77.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram59_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram77_run (by decide +kernel)

def box12112_4_gram59 : Tree 12 := .split 0 0x0 2 3 (46583895623567) box12112_4_gram60 box12112_4_gram77
private theorem box12112_4_gram59_checked : box12112_4_gram59.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram58_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram59_run box12112_4_gram59_left_eq box12112_4_gram59_right_eq box12112_4_gram60_checked box12112_4_gram77_checked

private theorem box12112_4_gram78_run : box12112_4_gram58_right.bind (run row12112Orientation.signs 0 0x0) = box12112_4_gram58_right :=
  run_from_zero row12112Orientation.signs 0 box12112_4_gram58_right

private def box12112_4_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram58_right 0 0 2 3 (46583895623567) false).map Grid.toRows)
private def box12112_4_gram78_left : Option (Grid 12) := box12112_4_gram78_leftRows.map Grid.ofRows
private theorem box12112_4_gram78_left_eq : splitChild? row12112Orientation.signs box12112_4_gram58_right 0 0 2 3 (46583895623567) false = box12112_4_gram78_left := by decide +kernel

private def box12112_4_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram58_right 0 0 2 3 (46583895623567) true).map Grid.toRows)
private def box12112_4_gram78_right : Option (Grid 12) := box12112_4_gram78_rightRows.map Grid.ofRows
private theorem box12112_4_gram78_right_eq : splitChild? row12112Orientation.signs box12112_4_gram58_right 0 0 2 3 (46583895623567) true = box12112_4_gram78_right := by decide +kernel

private def box12112_4_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram78_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_4_gram79_run0 : Option (Grid 12) := box12112_4_gram79_run0Rows.map Grid.ofRows
private theorem box12112_4_gram79_run0_eq : (box12112_4_gram78_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_4_gram79_run0 := by decide +kernel

private theorem box12112_4_gram79_run : box12112_4_gram78_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_4_gram79_run0 :=
  box12112_4_gram79_run0_eq

private def box12112_4_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram79_run0 0 0 3 6 (-61565551112582) false).map Grid.toRows)
private def box12112_4_gram79_left : Option (Grid 12) := box12112_4_gram79_leftRows.map Grid.ofRows
private theorem box12112_4_gram79_left_eq : splitChild? row12112Orientation.signs box12112_4_gram79_run0 0 0 3 6 (-61565551112582) false = box12112_4_gram79_left := by decide +kernel

private def box12112_4_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram79_run0 0 0 3 6 (-61565551112582) true).map Grid.toRows)
private def box12112_4_gram79_right : Option (Grid 12) := box12112_4_gram79_rightRows.map Grid.ofRows
private theorem box12112_4_gram79_right_eq : splitChild? row12112Orientation.signs box12112_4_gram79_run0 0 0 3 6 (-61565551112582) true = box12112_4_gram79_right := by decide +kernel

private def box12112_4_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram79_left.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_4_gram80_run0 : Option (Grid 12) := box12112_4_gram80_run0Rows.map Grid.ofRows
private theorem box12112_4_gram80_run0_eq : (box12112_4_gram79_left.bind (run row12112Orientation.signs 1 0x7263)) = box12112_4_gram80_run0 := by decide +kernel

private theorem box12112_4_gram80_run : box12112_4_gram79_left.bind (run row12112Orientation.signs 1 0x7263) = box12112_4_gram80_run0 :=
  box12112_4_gram80_run0_eq

private def box12112_4_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram80_run0 0 0 2 8 (-133852244287611) false).map Grid.toRows)
private def box12112_4_gram80_left : Option (Grid 12) := box12112_4_gram80_leftRows.map Grid.ofRows
private theorem box12112_4_gram80_left_eq : splitChild? row12112Orientation.signs box12112_4_gram80_run0 0 0 2 8 (-133852244287611) false = box12112_4_gram80_left := by decide +kernel

private def box12112_4_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram80_run0 0 0 2 8 (-133852244287611) true).map Grid.toRows)
private def box12112_4_gram80_right : Option (Grid 12) := box12112_4_gram80_rightRows.map Grid.ofRows
private theorem box12112_4_gram80_right_eq : splitChild? row12112Orientation.signs box12112_4_gram80_run0 0 0 2 8 (-133852244287611) true = box12112_4_gram80_right := by decide +kernel

private def box12112_4_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram80_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_4_gram81_run0 : Option (Grid 12) := box12112_4_gram81_run0Rows.map Grid.ofRows
private theorem box12112_4_gram81_run0_eq : (box12112_4_gram80_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_4_gram81_run0 := by decide +kernel

private theorem box12112_4_gram81_run : box12112_4_gram80_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_4_gram81_run0 :=
  box12112_4_gram81_run0_eq

private def box12112_4_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram81_run0 0 0 2 3 (31168712773726) false).map Grid.toRows)
private def box12112_4_gram81_left : Option (Grid 12) := box12112_4_gram81_leftRows.map Grid.ofRows
private theorem box12112_4_gram81_left_eq : splitChild? row12112Orientation.signs box12112_4_gram81_run0 0 0 2 3 (31168712773726) false = box12112_4_gram81_left := by decide +kernel

private def box12112_4_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram81_run0 0 0 2 3 (31168712773726) true).map Grid.toRows)
private def box12112_4_gram81_right : Option (Grid 12) := box12112_4_gram81_rightRows.map Grid.ofRows
private theorem box12112_4_gram81_right_eq : splitChild? row12112Orientation.signs box12112_4_gram81_run0 0 0 2 3 (31168712773726) true = box12112_4_gram81_right := by decide +kernel

private def box12112_4_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram81_left.bind (run row12112Orientation.signs 9 0x829692859563958293628652653292712130))).map Grid.toRows)
private def box12112_4_gram82_run0 : Option (Grid 12) := box12112_4_gram82_run0Rows.map Grid.ofRows
private theorem box12112_4_gram82_run0_eq : (box12112_4_gram81_left.bind (run row12112Orientation.signs 9 0x829692859563958293628652653292712130)) = box12112_4_gram82_run0 := by decide +kernel

private theorem box12112_4_gram82_run : box12112_4_gram81_left.bind (run row12112Orientation.signs 9 0x829692859563958293628652653292712130) = box12112_4_gram82_run0 :=
  box12112_4_gram82_run0_eq

def box12112_4_gram82 : Tree 12 := .close 9 0x829692859563958293628652653292712130
private theorem box12112_4_gram82_checked : box12112_4_gram82.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram81_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram82_run (by decide +kernel)

private def box12112_4_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram81_right.bind (run row12112Orientation.signs 10 0x9286869592859563958295628632653292712130))).map Grid.toRows)
private def box12112_4_gram83_run0 : Option (Grid 12) := box12112_4_gram83_run0Rows.map Grid.ofRows
private theorem box12112_4_gram83_run0_eq : (box12112_4_gram81_right.bind (run row12112Orientation.signs 10 0x9286869592859563958295628632653292712130)) = box12112_4_gram83_run0 := by decide +kernel

private theorem box12112_4_gram83_run : box12112_4_gram81_right.bind (run row12112Orientation.signs 10 0x9286869592859563958295628632653292712130) = box12112_4_gram83_run0 :=
  box12112_4_gram83_run0_eq

def box12112_4_gram83 : Tree 12 := .close 10 0x9286869592859563958295628632653292712130
private theorem box12112_4_gram83_checked : box12112_4_gram83.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram81_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram83_run (by decide +kernel)

def box12112_4_gram81 : Tree 12 := .split 1 0x7283 2 3 (31168712773726) box12112_4_gram82 box12112_4_gram83
private theorem box12112_4_gram81_checked : box12112_4_gram81.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram80_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram81_run box12112_4_gram81_left_eq box12112_4_gram81_right_eq box12112_4_gram82_checked box12112_4_gram83_checked

private def box12112_4_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram80_right.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_4_gram84_run0 : Option (Grid 12) := box12112_4_gram84_run0Rows.map Grid.ofRows
private theorem box12112_4_gram84_run0_eq : (box12112_4_gram80_right.bind (run row12112Orientation.signs 1 0x7283)) = box12112_4_gram84_run0 := by decide +kernel

private theorem box12112_4_gram84_run : box12112_4_gram80_right.bind (run row12112Orientation.signs 1 0x7283) = box12112_4_gram84_run0 :=
  box12112_4_gram84_run0_eq

private def box12112_4_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram84_run0 0 0 2 3 (31168712773726) false).map Grid.toRows)
private def box12112_4_gram84_left : Option (Grid 12) := box12112_4_gram84_leftRows.map Grid.ofRows
private theorem box12112_4_gram84_left_eq : splitChild? row12112Orientation.signs box12112_4_gram84_run0 0 0 2 3 (31168712773726) false = box12112_4_gram84_left := by decide +kernel

private def box12112_4_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram84_run0 0 0 2 3 (31168712773726) true).map Grid.toRows)
private def box12112_4_gram84_right : Option (Grid 12) := box12112_4_gram84_rightRows.map Grid.ofRows
private theorem box12112_4_gram84_right_eq : splitChild? row12112Orientation.signs box12112_4_gram84_run0 0 0 2 3 (31168712773726) true = box12112_4_gram84_right := by decide +kernel

private def box12112_4_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram84_left.bind (run row12112Orientation.signs 22 0x9862865265988296928692859563869286526532659853989285956395829362653292859563538286326532))).map Grid.toRows)
private def box12112_4_gram85_run0 : Option (Grid 12) := box12112_4_gram85_run0Rows.map Grid.ofRows
private theorem box12112_4_gram85_run0_eq : (box12112_4_gram84_left.bind (run row12112Orientation.signs 22 0x9862865265988296928692859563869286526532659853989285956395829362653292859563538286326532)) = box12112_4_gram85_run0 := by decide +kernel

private theorem box12112_4_gram85_run : box12112_4_gram84_left.bind (run row12112Orientation.signs 22 0x9862865265988296928692859563869286526532659853989285956395829362653292859563538286326532) = box12112_4_gram85_run0 :=
  box12112_4_gram85_run0_eq

def box12112_4_gram85 : Tree 12 := .close 22 0x9862865265988296928692859563869286526532659853989285956395829362653292859563538286326532
private theorem box12112_4_gram85_checked : box12112_4_gram85.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram84_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram85_run (by decide +kernel)

private def box12112_4_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram84_right.bind (run row12112Orientation.signs 11 0x82969285956395829562936265325382863292712130))).map Grid.toRows)
private def box12112_4_gram86_run0 : Option (Grid 12) := box12112_4_gram86_run0Rows.map Grid.ofRows
private theorem box12112_4_gram86_run0_eq : (box12112_4_gram84_right.bind (run row12112Orientation.signs 11 0x82969285956395829562936265325382863292712130)) = box12112_4_gram86_run0 := by decide +kernel

private theorem box12112_4_gram86_run : box12112_4_gram84_right.bind (run row12112Orientation.signs 11 0x82969285956395829562936265325382863292712130) = box12112_4_gram86_run0 :=
  box12112_4_gram86_run0_eq

def box12112_4_gram86 : Tree 12 := .close 11 0x82969285956395829562936265325382863292712130
private theorem box12112_4_gram86_checked : box12112_4_gram86.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram84_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram86_run (by decide +kernel)

def box12112_4_gram84 : Tree 12 := .split 1 0x7283 2 3 (31168712773726) box12112_4_gram85 box12112_4_gram86
private theorem box12112_4_gram84_checked : box12112_4_gram84.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram80_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram84_run box12112_4_gram84_left_eq box12112_4_gram84_right_eq box12112_4_gram85_checked box12112_4_gram86_checked

def box12112_4_gram80 : Tree 12 := .split 1 0x7263 2 8 (-133852244287611) box12112_4_gram81 box12112_4_gram84
private theorem box12112_4_gram80_checked : box12112_4_gram80.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram79_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram80_run box12112_4_gram80_left_eq box12112_4_gram80_right_eq box12112_4_gram81_checked box12112_4_gram84_checked

private def box12112_4_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram79_right.bind (run row12112Orientation.signs 3 0x726365326130))).map Grid.toRows)
private def box12112_4_gram87_run0 : Option (Grid 12) := box12112_4_gram87_run0Rows.map Grid.ofRows
private theorem box12112_4_gram87_run0_eq : (box12112_4_gram79_right.bind (run row12112Orientation.signs 3 0x726365326130)) = box12112_4_gram87_run0 := by decide +kernel

private theorem box12112_4_gram87_run : box12112_4_gram79_right.bind (run row12112Orientation.signs 3 0x726365326130) = box12112_4_gram87_run0 :=
  box12112_4_gram87_run0_eq

private def box12112_4_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram87_run0 0 0 2 8 (-133852244287611) false).map Grid.toRows)
private def box12112_4_gram87_left : Option (Grid 12) := box12112_4_gram87_leftRows.map Grid.ofRows
private theorem box12112_4_gram87_left_eq : splitChild? row12112Orientation.signs box12112_4_gram87_run0 0 0 2 8 (-133852244287611) false = box12112_4_gram87_left := by decide +kernel

private def box12112_4_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram87_run0 0 0 2 8 (-133852244287611) true).map Grid.toRows)
private def box12112_4_gram87_right : Option (Grid 12) := box12112_4_gram87_rightRows.map Grid.ofRows
private theorem box12112_4_gram87_right_eq : splitChild? row12112Orientation.signs box12112_4_gram87_run0 0 0 2 8 (-133852244287611) true = box12112_4_gram87_right := by decide +kernel

private def box12112_4_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram87_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_4_gram88_run0 : Option (Grid 12) := box12112_4_gram88_run0Rows.map Grid.ofRows
private theorem box12112_4_gram88_run0_eq : (box12112_4_gram87_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_4_gram88_run0 := by decide +kernel

private theorem box12112_4_gram88_run : box12112_4_gram87_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_4_gram88_run0 :=
  box12112_4_gram88_run0_eq

private def box12112_4_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram88_run0 0 0 2 3 (31168712773726) false).map Grid.toRows)
private def box12112_4_gram88_left : Option (Grid 12) := box12112_4_gram88_leftRows.map Grid.ofRows
private theorem box12112_4_gram88_left_eq : splitChild? row12112Orientation.signs box12112_4_gram88_run0 0 0 2 3 (31168712773726) false = box12112_4_gram88_left := by decide +kernel

private def box12112_4_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram88_run0 0 0 2 3 (31168712773726) true).map Grid.toRows)
private def box12112_4_gram88_right : Option (Grid 12) := box12112_4_gram88_rightRows.map Grid.ofRows
private theorem box12112_4_gram88_right_eq : splitChild? row12112Orientation.signs box12112_4_gram88_run0 0 0 2 3 (31168712773726) true = box12112_4_gram88_right := by decide +kernel

private def box12112_4_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram88_left.bind (run row12112Orientation.signs 4 0x9271728395822130))).map Grid.toRows)
private def box12112_4_gram89_run0 : Option (Grid 12) := box12112_4_gram89_run0Rows.map Grid.ofRows
private theorem box12112_4_gram89_run0_eq : (box12112_4_gram88_left.bind (run row12112Orientation.signs 4 0x9271728395822130)) = box12112_4_gram89_run0 := by decide +kernel

private theorem box12112_4_gram89_run : box12112_4_gram88_left.bind (run row12112Orientation.signs 4 0x9271728395822130) = box12112_4_gram89_run0 :=
  box12112_4_gram89_run0_eq

private def box12112_4_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram89_run0 0 0 3 6 (-49462050020836) false).map Grid.toRows)
private def box12112_4_gram89_left : Option (Grid 12) := box12112_4_gram89_leftRows.map Grid.ofRows
private theorem box12112_4_gram89_left_eq : splitChild? row12112Orientation.signs box12112_4_gram89_run0 0 0 3 6 (-49462050020836) false = box12112_4_gram89_left := by decide +kernel

private def box12112_4_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram89_run0 0 0 3 6 (-49462050020836) true).map Grid.toRows)
private def box12112_4_gram89_right : Option (Grid 12) := box12112_4_gram89_rightRows.map Grid.ofRows
private theorem box12112_4_gram89_right_eq : splitChild? row12112Orientation.signs box12112_4_gram89_run0 0 0 3 6 (-49462050020836) true = box12112_4_gram89_right := by decide +kernel

private def box12112_4_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram89_left.bind (run row12112Orientation.signs 5 0x65989563936286326532))).map Grid.toRows)
private def box12112_4_gram90_run0 : Option (Grid 12) := box12112_4_gram90_run0Rows.map Grid.ofRows
private theorem box12112_4_gram90_run0_eq : (box12112_4_gram89_left.bind (run row12112Orientation.signs 5 0x65989563936286326532)) = box12112_4_gram90_run0 := by decide +kernel

private theorem box12112_4_gram90_run : box12112_4_gram89_left.bind (run row12112Orientation.signs 5 0x65989563936286326532) = box12112_4_gram90_run0 :=
  box12112_4_gram90_run0_eq

def box12112_4_gram90 : Tree 12 := .close 5 0x65989563936286326532
private theorem box12112_4_gram90_checked : box12112_4_gram90.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram89_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram90_run (by decide +kernel)

private def box12112_4_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram89_right.bind (run row12112Orientation.signs 10 0x8673b263b372b263b372b2767683863276326532))).map Grid.toRows)
private def box12112_4_gram91_run0 : Option (Grid 12) := box12112_4_gram91_run0Rows.map Grid.ofRows
private theorem box12112_4_gram91_run0_eq : (box12112_4_gram89_right.bind (run row12112Orientation.signs 10 0x8673b263b372b263b372b2767683863276326532)) = box12112_4_gram91_run0 := by decide +kernel

private theorem box12112_4_gram91_run : box12112_4_gram89_right.bind (run row12112Orientation.signs 10 0x8673b263b372b263b372b2767683863276326532) = box12112_4_gram91_run0 :=
  box12112_4_gram91_run0_eq

private def box12112_4_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram91_run0 0 0 2 8 (-145662115723984) false).map Grid.toRows)
private def box12112_4_gram91_left : Option (Grid 12) := box12112_4_gram91_leftRows.map Grid.ofRows
private theorem box12112_4_gram91_left_eq : splitChild? row12112Orientation.signs box12112_4_gram91_run0 0 0 2 8 (-145662115723984) false = box12112_4_gram91_left := by decide +kernel

private def box12112_4_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram91_run0 0 0 2 8 (-145662115723984) true).map Grid.toRows)
private def box12112_4_gram91_right : Option (Grid 12) := box12112_4_gram91_rightRows.map Grid.ofRows
private theorem box12112_4_gram91_right_eq : splitChild? row12112Orientation.signs box12112_4_gram91_run0 0 0 2 8 (-145662115723984) true = box12112_4_gram91_right := by decide +kernel

private def box12112_4_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram91_left.bind (run row12112Orientation.signs 10 0x92869276928576b3728395635382b37293628632))).map Grid.toRows)
private def box12112_4_gram92_run0 : Option (Grid 12) := box12112_4_gram92_run0Rows.map Grid.ofRows
private theorem box12112_4_gram92_run0_eq : (box12112_4_gram91_left.bind (run row12112Orientation.signs 10 0x92869276928576b3728395635382b37293628632)) = box12112_4_gram92_run0 := by decide +kernel

private theorem box12112_4_gram92_run : box12112_4_gram91_left.bind (run row12112Orientation.signs 10 0x92869276928576b3728395635382b37293628632) = box12112_4_gram92_run0 :=
  box12112_4_gram92_run0_eq

def box12112_4_gram92 : Tree 12 := .close 10 0x92869276928576b3728395635382b37293628632
private theorem box12112_4_gram92_checked : box12112_4_gram92.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram91_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram92_run (by decide +kernel)

private def box12112_4_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram91_right.bind (run row12112Orientation.signs 10 0x92869276928576b37683728395635382b3728632))).map Grid.toRows)
private def box12112_4_gram93_run0 : Option (Grid 12) := box12112_4_gram93_run0Rows.map Grid.ofRows
private theorem box12112_4_gram93_run0_eq : (box12112_4_gram91_right.bind (run row12112Orientation.signs 10 0x92869276928576b37683728395635382b3728632)) = box12112_4_gram93_run0 := by decide +kernel

private theorem box12112_4_gram93_run : box12112_4_gram91_right.bind (run row12112Orientation.signs 10 0x92869276928576b37683728395635382b3728632) = box12112_4_gram93_run0 :=
  box12112_4_gram93_run0_eq

def box12112_4_gram93 : Tree 12 := .close 10 0x92869276928576b37683728395635382b3728632
private theorem box12112_4_gram93_checked : box12112_4_gram93.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram91_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram93_run (by decide +kernel)

def box12112_4_gram91 : Tree 12 := .split 10 0x8673b263b372b263b372b2767683863276326532 2 8 (-145662115723984) box12112_4_gram92 box12112_4_gram93
private theorem box12112_4_gram91_checked : box12112_4_gram91.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram89_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram91_run box12112_4_gram91_left_eq box12112_4_gram91_right_eq box12112_4_gram92_checked box12112_4_gram93_checked

def box12112_4_gram89 : Tree 12 := .split 4 0x9271728395822130 3 6 (-49462050020836) box12112_4_gram90 box12112_4_gram91
private theorem box12112_4_gram89_checked : box12112_4_gram89.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram88_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram89_run box12112_4_gram89_left_eq box12112_4_gram89_right_eq box12112_4_gram90_checked box12112_4_gram91_checked

private def box12112_4_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram88_right.bind (run row12112Orientation.signs 13 0x9862865265988296928595639562926393628632653292712130))).map Grid.toRows)
private def box12112_4_gram94_run0 : Option (Grid 12) := box12112_4_gram94_run0Rows.map Grid.ofRows
private theorem box12112_4_gram94_run0_eq : (box12112_4_gram88_right.bind (run row12112Orientation.signs 13 0x9862865265988296928595639562926393628632653292712130)) = box12112_4_gram94_run0 := by decide +kernel

private theorem box12112_4_gram94_run : box12112_4_gram88_right.bind (run row12112Orientation.signs 13 0x9862865265988296928595639562926393628632653292712130) = box12112_4_gram94_run0 :=
  box12112_4_gram94_run0_eq

def box12112_4_gram94 : Tree 12 := .close 13 0x9862865265988296928595639562926393628632653292712130
private theorem box12112_4_gram94_checked : box12112_4_gram94.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram88_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram94_run (by decide +kernel)

def box12112_4_gram88 : Tree 12 := .split 1 0x7283 2 3 (31168712773726) box12112_4_gram89 box12112_4_gram94
private theorem box12112_4_gram88_checked : box12112_4_gram88.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram87_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram88_run box12112_4_gram88_left_eq box12112_4_gram88_right_eq box12112_4_gram89_checked box12112_4_gram94_checked

private def box12112_4_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram87_right.bind (run row12112Orientation.signs 2 0x72838652))).map Grid.toRows)
private def box12112_4_gram95_run0 : Option (Grid 12) := box12112_4_gram95_run0Rows.map Grid.ofRows
private theorem box12112_4_gram95_run0_eq : (box12112_4_gram87_right.bind (run row12112Orientation.signs 2 0x72838652)) = box12112_4_gram95_run0 := by decide +kernel

private theorem box12112_4_gram95_run : box12112_4_gram87_right.bind (run row12112Orientation.signs 2 0x72838652) = box12112_4_gram95_run0 :=
  box12112_4_gram95_run0_eq

private def box12112_4_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram95_run0 0 0 2 3 (31168712773726) false).map Grid.toRows)
private def box12112_4_gram95_left : Option (Grid 12) := box12112_4_gram95_leftRows.map Grid.ofRows
private theorem box12112_4_gram95_left_eq : splitChild? row12112Orientation.signs box12112_4_gram95_run0 0 0 2 3 (31168712773726) false = box12112_4_gram95_left := by decide +kernel

private def box12112_4_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram95_run0 0 0 2 3 (31168712773726) true).map Grid.toRows)
private def box12112_4_gram95_right : Option (Grid 12) := box12112_4_gram95_rightRows.map Grid.ofRows
private theorem box12112_4_gram95_right_eq : splitChild? row12112Orientation.signs box12112_4_gram95_run0 0 0 2 3 (31168712773726) true = box12112_4_gram95_right := by decide +kernel

private def box12112_4_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram95_left.bind (run row12112Orientation.signs 32 0xb194b983b8739182b432b1322130431032b7b3877296429676b3b873b263b962b8324031b387b873b263b372b8324381b387b873b173b863b2639263b372936281324210b276768392837283816393628632613292712130))).map Grid.toRows)
private def box12112_4_gram96_run0 : Option (Grid 12) := box12112_4_gram96_run0Rows.map Grid.ofRows
private theorem box12112_4_gram96_run0_eq : (box12112_4_gram95_left.bind (run row12112Orientation.signs 32 0xb194b983b8739182b432b1322130431032b7b3877296429676b3b873b263b962b8324031b387b873b263b372b8324381b387b873b173b863b2639263b372936281324210b276768392837283816393628632613292712130)) = box12112_4_gram96_run0 := by decide +kernel

private def box12112_4_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram96_run0.bind (run row12112Orientation.signs 12 0xb194b983b8739182b432b1322130431032b7b38772964296))).map Grid.toRows)
private def box12112_4_gram96_run32 : Option (Grid 12) := box12112_4_gram96_run32Rows.map Grid.ofRows
private theorem box12112_4_gram96_run32_eq : (box12112_4_gram96_run0.bind (run row12112Orientation.signs 12 0xb194b983b8739182b432b1322130431032b7b38772964296)) = box12112_4_gram96_run32 := by decide +kernel

private theorem box12112_4_gram96_run : box12112_4_gram95_left.bind (run row12112Orientation.signs 44 0xb194b983b8739182b432b1322130431032b7b3877296429676b3b873b263b962b8324031b387b873b263b372b8324381b387b873b173b863b2639263b372936281324210b276768392837283816393628632613292712130) = box12112_4_gram96_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xb194b983b8739182b432b1322130431032b7b3877296429676b3b873b263b962b8324031b387b873b263b372b8324381b387b873b173b863b2639263b372936281324210b276768392837283816393628632613292712130 box12112_4_gram96_run0_eq (box12112_4_gram96_run32_eq)

def box12112_4_gram96 : Tree 12 := .close 44 0xb194b983b8739182b432b1322130431032b7b3877296429676b3b873b263b962b8324031b387b873b263b372b8324381b387b873b173b863b2639263b372936281324210b276768392837283816393628632613292712130
private theorem box12112_4_gram96_checked : box12112_4_gram96.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram95_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram96_run (by decide +kernel)

private def box12112_4_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram95_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b372b27676837283863292712130))).map Grid.toRows)
private def box12112_4_gram97_run0 : Option (Grid 12) := box12112_4_gram97_run0Rows.map Grid.ofRows
private theorem box12112_4_gram97_run0_eq : (box12112_4_gram95_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b372b27676837283863292712130)) = box12112_4_gram97_run0 := by decide +kernel

private theorem box12112_4_gram97_run : box12112_4_gram95_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b372b27676837283863292712130) = box12112_4_gram97_run0 :=
  box12112_4_gram97_run0_eq

private def box12112_4_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram97_run0 0 0 3 6 (-49462050020836) false).map Grid.toRows)
private def box12112_4_gram97_left : Option (Grid 12) := box12112_4_gram97_leftRows.map Grid.ofRows
private theorem box12112_4_gram97_left_eq : splitChild? row12112Orientation.signs box12112_4_gram97_run0 0 0 3 6 (-49462050020836) false = box12112_4_gram97_left := by decide +kernel

private def box12112_4_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram97_run0 0 0 3 6 (-49462050020836) true).map Grid.toRows)
private def box12112_4_gram97_right : Option (Grid 12) := box12112_4_gram97_rightRows.map Grid.ofRows
private theorem box12112_4_gram97_right_eq : splitChild? row12112Orientation.signs box12112_4_gram97_run0 0 0 3 6 (-49462050020836) true = box12112_4_gram97_right := by decide +kernel

private def box12112_4_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram97_left.bind (run row12112Orientation.signs 12 0x87323287829672969286927676b376839263b37293628632))).map Grid.toRows)
private def box12112_4_gram98_run0 : Option (Grid 12) := box12112_4_gram98_run0Rows.map Grid.ofRows
private theorem box12112_4_gram98_run0_eq : (box12112_4_gram97_left.bind (run row12112Orientation.signs 12 0x87323287829672969286927676b376839263b37293628632)) = box12112_4_gram98_run0 := by decide +kernel

private theorem box12112_4_gram98_run : box12112_4_gram97_left.bind (run row12112Orientation.signs 12 0x87323287829672969286927676b376839263b37293628632) = box12112_4_gram98_run0 :=
  box12112_4_gram98_run0_eq

def box12112_4_gram98 : Tree 12 := .close 12 0x87323287829672969286927676b376839263b37293628632
private theorem box12112_4_gram98_checked : box12112_4_gram98.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram97_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram98_run (by decide +kernel)

private def box12112_4_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram97_right.bind (run row12112Orientation.signs 14 0x82969286927676b386737263b37276b3b263b372b263926393628632))).map Grid.toRows)
private def box12112_4_gram99_run0 : Option (Grid 12) := box12112_4_gram99_run0Rows.map Grid.ofRows
private theorem box12112_4_gram99_run0_eq : (box12112_4_gram97_right.bind (run row12112Orientation.signs 14 0x82969286927676b386737263b37276b3b263b372b263926393628632)) = box12112_4_gram99_run0 := by decide +kernel

private theorem box12112_4_gram99_run : box12112_4_gram97_right.bind (run row12112Orientation.signs 14 0x82969286927676b386737263b37276b3b263b372b263926393628632) = box12112_4_gram99_run0 :=
  box12112_4_gram99_run0_eq

def box12112_4_gram99 : Tree 12 := .close 14 0x82969286927676b386737263b37276b3b263b372b263926393628632
private theorem box12112_4_gram99_checked : box12112_4_gram99.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram97_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram99_run (by decide +kernel)

def box12112_4_gram97 : Tree 12 := .split 16 0xb263b372b263b372b263b372b263b372b263b372b27676837283863292712130 3 6 (-49462050020836) box12112_4_gram98 box12112_4_gram99
private theorem box12112_4_gram97_checked : box12112_4_gram97.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram95_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram97_run box12112_4_gram97_left_eq box12112_4_gram97_right_eq box12112_4_gram98_checked box12112_4_gram99_checked

def box12112_4_gram95 : Tree 12 := .split 2 0x72838652 2 3 (31168712773726) box12112_4_gram96 box12112_4_gram97
private theorem box12112_4_gram95_checked : box12112_4_gram95.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram87_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram95_run box12112_4_gram95_left_eq box12112_4_gram95_right_eq box12112_4_gram96_checked box12112_4_gram97_checked

def box12112_4_gram87 : Tree 12 := .split 3 0x726365326130 2 8 (-133852244287611) box12112_4_gram88 box12112_4_gram95
private theorem box12112_4_gram87_checked : box12112_4_gram87.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram79_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram87_run box12112_4_gram87_left_eq box12112_4_gram87_right_eq box12112_4_gram88_checked box12112_4_gram95_checked

def box12112_4_gram79 : Tree 12 := .split 1 0x6032 3 6 (-61565551112582) box12112_4_gram80 box12112_4_gram87
private theorem box12112_4_gram79_checked : box12112_4_gram79.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram78_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram79_run box12112_4_gram79_left_eq box12112_4_gram79_right_eq box12112_4_gram80_checked box12112_4_gram87_checked

private def box12112_4_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram78_right.bind (run row12112Orientation.signs 5 0x92719172728372632130))).map Grid.toRows)
private def box12112_4_gram100_run0 : Option (Grid 12) := box12112_4_gram100_run0Rows.map Grid.ofRows
private theorem box12112_4_gram100_run0_eq : (box12112_4_gram78_right.bind (run row12112Orientation.signs 5 0x92719172728372632130)) = box12112_4_gram100_run0 := by decide +kernel

private theorem box12112_4_gram100_run : box12112_4_gram78_right.bind (run row12112Orientation.signs 5 0x92719172728372632130) = box12112_4_gram100_run0 :=
  box12112_4_gram100_run0_eq

private def box12112_4_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram100_run0 0 0 3 6 (-61565551112582) false).map Grid.toRows)
private def box12112_4_gram100_left : Option (Grid 12) := box12112_4_gram100_leftRows.map Grid.ofRows
private theorem box12112_4_gram100_left_eq : splitChild? row12112Orientation.signs box12112_4_gram100_run0 0 0 3 6 (-61565551112582) false = box12112_4_gram100_left := by decide +kernel

private def box12112_4_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram100_run0 0 0 3 6 (-61565551112582) true).map Grid.toRows)
private def box12112_4_gram100_right : Option (Grid 12) := box12112_4_gram100_rightRows.map Grid.ofRows
private theorem box12112_4_gram100_right_eq : splitChild? row12112Orientation.signs box12112_4_gram100_run0 0 0 3 6 (-61565551112582) true = box12112_4_gram100_right := by decide +kernel

private def box12112_4_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram100_left.bind (run row12112Orientation.signs 14 0x82969285956286329271659882967283863282968673956286326532))).map Grid.toRows)
private def box12112_4_gram101_run0 : Option (Grid 12) := box12112_4_gram101_run0Rows.map Grid.ofRows
private theorem box12112_4_gram101_run0_eq : (box12112_4_gram100_left.bind (run row12112Orientation.signs 14 0x82969285956286329271659882967283863282968673956286326532)) = box12112_4_gram101_run0 := by decide +kernel

private theorem box12112_4_gram101_run : box12112_4_gram100_left.bind (run row12112Orientation.signs 14 0x82969285956286329271659882967283863282968673956286326532) = box12112_4_gram101_run0 :=
  box12112_4_gram101_run0_eq

def box12112_4_gram101 : Tree 12 := .close 14 0x82969285956286329271659882967283863282968673956286326532
private theorem box12112_4_gram101_checked : box12112_4_gram101.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram100_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram101_run (by decide +kernel)

private def box12112_4_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram100_right.bind (run row12112Orientation.signs 3 0x506365326032))).map Grid.toRows)
private def box12112_4_gram102_run0 : Option (Grid 12) := box12112_4_gram102_run0Rows.map Grid.ofRows
private theorem box12112_4_gram102_run0_eq : (box12112_4_gram100_right.bind (run row12112Orientation.signs 3 0x506365326032)) = box12112_4_gram102_run0 := by decide +kernel

private theorem box12112_4_gram102_run : box12112_4_gram100_right.bind (run row12112Orientation.signs 3 0x506365326032) = box12112_4_gram102_run0 :=
  box12112_4_gram102_run0_eq

private def box12112_4_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram102_run0 0 0 2 8 (-133852244287611) false).map Grid.toRows)
private def box12112_4_gram102_left : Option (Grid 12) := box12112_4_gram102_leftRows.map Grid.ofRows
private theorem box12112_4_gram102_left_eq : splitChild? row12112Orientation.signs box12112_4_gram102_run0 0 0 2 8 (-133852244287611) false = box12112_4_gram102_left := by decide +kernel

private def box12112_4_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram102_run0 0 0 2 8 (-133852244287611) true).map Grid.toRows)
private def box12112_4_gram102_right : Option (Grid 12) := box12112_4_gram102_rightRows.map Grid.ofRows
private theorem box12112_4_gram102_right_eq : splitChild? row12112Orientation.signs box12112_4_gram102_run0 0 0 2 8 (-133852244287611) true = box12112_4_gram102_right := by decide +kernel

private def box12112_4_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram102_left.bind (run row12112Orientation.signs 6 0x829692868692863292717283))).map Grid.toRows)
private def box12112_4_gram103_run0 : Option (Grid 12) := box12112_4_gram103_run0Rows.map Grid.ofRows
private theorem box12112_4_gram103_run0_eq : (box12112_4_gram102_left.bind (run row12112Orientation.signs 6 0x829692868692863292717283)) = box12112_4_gram103_run0 := by decide +kernel

private theorem box12112_4_gram103_run : box12112_4_gram102_left.bind (run row12112Orientation.signs 6 0x829692868692863292717283) = box12112_4_gram103_run0 :=
  box12112_4_gram103_run0_eq

def box12112_4_gram103 : Tree 12 := .close 6 0x829692868692863292717283
private theorem box12112_4_gram103_checked : box12112_4_gram103.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram102_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram103_run (by decide +kernel)

private theorem box12112_4_gram104_run : box12112_4_gram102_right.bind (run row12112Orientation.signs 0 0x0) = box12112_4_gram102_right :=
  run_from_zero row12112Orientation.signs 0 box12112_4_gram102_right

private def box12112_4_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram102_right 0 0 2 3 (61999078473407) false).map Grid.toRows)
private def box12112_4_gram104_left : Option (Grid 12) := box12112_4_gram104_leftRows.map Grid.ofRows
private theorem box12112_4_gram104_left_eq : splitChild? row12112Orientation.signs box12112_4_gram102_right 0 0 2 3 (61999078473407) false = box12112_4_gram104_left := by decide +kernel

private def box12112_4_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram102_right 0 0 2 3 (61999078473407) true).map Grid.toRows)
private def box12112_4_gram104_right : Option (Grid 12) := box12112_4_gram104_rightRows.map Grid.ofRows
private theorem box12112_4_gram104_right_eq : splitChild? row12112Orientation.signs box12112_4_gram102_right 0 0 2 3 (61999078473407) true = box12112_4_gram104_right := by decide +kernel

private def box12112_4_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram104_left.bind (run row12112Orientation.signs 32 0x98628652659882969286928595636582869065985398906595638063958265829362869053989286806386908692928595635398956395829562927190719073713270327283918393629052863265328132603250322130))).map Grid.toRows)
private def box12112_4_gram105_run0 : Option (Grid 12) := box12112_4_gram105_run0Rows.map Grid.ofRows
private theorem box12112_4_gram105_run0_eq : (box12112_4_gram104_left.bind (run row12112Orientation.signs 32 0x98628652659882969286928595636582869065985398906595638063958265829362869053989286806386908692928595635398956395829562927190719073713270327283918393629052863265328132603250322130)) = box12112_4_gram105_run0 := by decide +kernel

private def box12112_4_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram105_run0.bind (run row12112Orientation.signs 12 0x986286526598829692869285956365828690659853989065))).map Grid.toRows)
private def box12112_4_gram105_run32 : Option (Grid 12) := box12112_4_gram105_run32Rows.map Grid.ofRows
private theorem box12112_4_gram105_run32_eq : (box12112_4_gram105_run0.bind (run row12112Orientation.signs 12 0x986286526598829692869285956365828690659853989065)) = box12112_4_gram105_run32 := by decide +kernel

private theorem box12112_4_gram105_run : box12112_4_gram104_left.bind (run row12112Orientation.signs 44 0x98628652659882969286928595636582869065985398906595638063958265829362869053989286806386908692928595635398956395829562927190719073713270327283918393629052863265328132603250322130) = box12112_4_gram105_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0x98628652659882969286928595636582869065985398906595638063958265829362869053989286806386908692928595635398956395829562927190719073713270327283918393629052863265328132603250322130 box12112_4_gram105_run0_eq (box12112_4_gram105_run32_eq)

def box12112_4_gram105 : Tree 12 := .close 44 0x98628652659882969286928595636582869065985398906595638063958265829362869053989286806386908692928595635398956395829562927190719073713270327283918393629052863265328132603250322130
private theorem box12112_4_gram105_checked : box12112_4_gram105.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram104_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram105_run (by decide +kernel)

private def box12112_4_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram104_right.bind (run row12112Orientation.signs 19 0x9865659395829382956286529271659882969285728391839562936286326532813292712130))).map Grid.toRows)
private def box12112_4_gram106_run0 : Option (Grid 12) := box12112_4_gram106_run0Rows.map Grid.ofRows
private theorem box12112_4_gram106_run0_eq : (box12112_4_gram104_right.bind (run row12112Orientation.signs 19 0x9865659395829382956286529271659882969285728391839562936286326532813292712130)) = box12112_4_gram106_run0 := by decide +kernel

private theorem box12112_4_gram106_run : box12112_4_gram104_right.bind (run row12112Orientation.signs 19 0x9865659395829382956286529271659882969285728391839562936286326532813292712130) = box12112_4_gram106_run0 :=
  box12112_4_gram106_run0_eq

def box12112_4_gram106 : Tree 12 := .close 19 0x9865659395829382956286529271659882969285728391839562936286326532813292712130
private theorem box12112_4_gram106_checked : box12112_4_gram106.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram104_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram106_run (by decide +kernel)

def box12112_4_gram104 : Tree 12 := .split 0 0x0 2 3 (61999078473407) box12112_4_gram105 box12112_4_gram106
private theorem box12112_4_gram104_checked : box12112_4_gram104.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram102_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram104_run box12112_4_gram104_left_eq box12112_4_gram104_right_eq box12112_4_gram105_checked box12112_4_gram106_checked

def box12112_4_gram102 : Tree 12 := .split 3 0x506365326032 2 8 (-133852244287611) box12112_4_gram103 box12112_4_gram104
private theorem box12112_4_gram102_checked : box12112_4_gram102.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram100_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram102_run box12112_4_gram102_left_eq box12112_4_gram102_right_eq box12112_4_gram103_checked box12112_4_gram104_checked

def box12112_4_gram100 : Tree 12 := .split 5 0x92719172728372632130 3 6 (-61565551112582) box12112_4_gram101 box12112_4_gram102
private theorem box12112_4_gram100_checked : box12112_4_gram100.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram78_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram100_run box12112_4_gram100_left_eq box12112_4_gram100_right_eq box12112_4_gram101_checked box12112_4_gram102_checked

def box12112_4_gram78 : Tree 12 := .split 0 0x0 2 3 (46583895623567) box12112_4_gram79 box12112_4_gram100
private theorem box12112_4_gram78_checked : box12112_4_gram78.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram58_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram78_run box12112_4_gram78_left_eq box12112_4_gram78_right_eq box12112_4_gram79_checked box12112_4_gram100_checked

def box12112_4_gram58 : Tree 12 := .split 0 0x0 2 8 (-157471987160356) box12112_4_gram59 box12112_4_gram78
theorem box12112_4_gram58_checked : box12112_4_gram58.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram57_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram58_run box12112_4_gram58_left_eq box12112_4_gram58_right_eq box12112_4_gram59_checked box12112_4_gram78_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
