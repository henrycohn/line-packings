module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box09.Bounds

/-! # Gram checks for row 12112 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_9_gram60_run : box12112_9_gram59_left.bind (run row12112Orientation.signs 0 0x0) = box12112_9_gram59_left :=
  run_from_zero row12112Orientation.signs 0 box12112_9_gram59_left

private def box12112_9_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram59_left 0 0 2 8 (-158837298165004) false).map Grid.toRows)
private def box12112_9_gram60_left : Option (Grid 12) := box12112_9_gram60_leftRows.map Grid.ofRows
private theorem box12112_9_gram60_left_eq : splitChild? row12112Orientation.signs box12112_9_gram59_left 0 0 2 8 (-158837298165004) false = box12112_9_gram60_left := by decide +kernel

private def box12112_9_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram59_left 0 0 2 8 (-158837298165004) true).map Grid.toRows)
private def box12112_9_gram60_right : Option (Grid 12) := box12112_9_gram60_rightRows.map Grid.ofRows
private theorem box12112_9_gram60_right_eq : splitChild? row12112Orientation.signs box12112_9_gram59_left 0 0 2 8 (-158837298165004) true = box12112_9_gram60_right := by decide +kernel

private theorem box12112_9_gram61_run : box12112_9_gram60_left.bind (run row12112Orientation.signs 0 0x0) = box12112_9_gram60_left :=
  run_from_zero row12112Orientation.signs 0 box12112_9_gram60_left

private def box12112_9_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram60_left 0 0 2 3 (47839715449381) false).map Grid.toRows)
private def box12112_9_gram61_left : Option (Grid 12) := box12112_9_gram61_leftRows.map Grid.ofRows
private theorem box12112_9_gram61_left_eq : splitChild? row12112Orientation.signs box12112_9_gram60_left 0 0 2 3 (47839715449381) false = box12112_9_gram61_left := by decide +kernel

private def box12112_9_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram60_left 0 0 2 3 (47839715449381) true).map Grid.toRows)
private def box12112_9_gram61_right : Option (Grid 12) := box12112_9_gram61_rightRows.map Grid.ofRows
private theorem box12112_9_gram61_right_eq : splitChild? row12112Orientation.signs box12112_9_gram60_left 0 0 2 3 (47839715449381) true = box12112_9_gram61_right := by decide +kernel

private def box12112_9_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram61_left.bind (run row12112Orientation.signs 4 0x6120728386322130))).map Grid.toRows)
private def box12112_9_gram62_run0 : Option (Grid 12) := box12112_9_gram62_run0Rows.map Grid.ofRows
private theorem box12112_9_gram62_run0_eq : (box12112_9_gram61_left.bind (run row12112Orientation.signs 4 0x6120728386322130)) = box12112_9_gram62_run0 := by decide +kernel

private theorem box12112_9_gram62_run : box12112_9_gram61_left.bind (run row12112Orientation.signs 4 0x6120728386322130) = box12112_9_gram62_run0 :=
  box12112_9_gram62_run0_eq

private def box12112_9_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram62_run0 0 0 3 6 (-59145494875108) false).map Grid.toRows)
private def box12112_9_gram62_left : Option (Grid 12) := box12112_9_gram62_leftRows.map Grid.ofRows
private theorem box12112_9_gram62_left_eq : splitChild? row12112Orientation.signs box12112_9_gram62_run0 0 0 3 6 (-59145494875108) false = box12112_9_gram62_left := by decide +kernel

private def box12112_9_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram62_run0 0 0 3 6 (-59145494875108) true).map Grid.toRows)
private def box12112_9_gram62_right : Option (Grid 12) := box12112_9_gram62_rightRows.map Grid.ofRows
private theorem box12112_9_gram62_right_eq : splitChild? row12112Orientation.signs box12112_9_gram62_run0 0 0 3 6 (-59145494875108) true = box12112_9_gram62_right := by decide +kernel

private def box12112_9_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram62_left.bind (run row12112Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12112_9_gram63_run0 : Option (Grid 12) := box12112_9_gram63_run0Rows.map Grid.ofRows
private theorem box12112_9_gram63_run0_eq : (box12112_9_gram62_left.bind (run row12112Orientation.signs 1 0x8632)) = box12112_9_gram63_run0 := by decide +kernel

private theorem box12112_9_gram63_run : box12112_9_gram62_left.bind (run row12112Orientation.signs 1 0x8632) = box12112_9_gram63_run0 :=
  box12112_9_gram63_run0_eq

private def box12112_9_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram63_run0 0 0 2 8 (-179977057157187) false).map Grid.toRows)
private def box12112_9_gram63_left : Option (Grid 12) := box12112_9_gram63_leftRows.map Grid.ofRows
private theorem box12112_9_gram63_left_eq : splitChild? row12112Orientation.signs box12112_9_gram63_run0 0 0 2 8 (-179977057157187) false = box12112_9_gram63_left := by decide +kernel

private def box12112_9_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram63_run0 0 0 2 8 (-179977057157187) true).map Grid.toRows)
private def box12112_9_gram63_right : Option (Grid 12) := box12112_9_gram63_rightRows.map Grid.ofRows
private theorem box12112_9_gram63_right_eq : splitChild? row12112Orientation.signs box12112_9_gram63_run0 0 0 2 8 (-179977057157187) true = box12112_9_gram63_right := by decide +kernel

private def box12112_9_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram63_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_9_gram64_run0 : Option (Grid 12) := box12112_9_gram64_run0Rows.map Grid.ofRows
private theorem box12112_9_gram64_run0_eq : (box12112_9_gram63_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_9_gram64_run0 := by decide +kernel

private theorem box12112_9_gram64_run : box12112_9_gram63_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_9_gram64_run0 :=
  box12112_9_gram64_run0_eq

def box12112_9_gram64 : Tree 12 := .close 1 0x8120
private theorem box12112_9_gram64_checked : box12112_9_gram64.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram63_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram64_run (by decide +kernel)

private def box12112_9_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram63_right.bind (run row12112Orientation.signs 17 0x63959563539693656593958292719276936576839582917265329271928686737263))).map Grid.toRows)
private def box12112_9_gram65_run0 : Option (Grid 12) := box12112_9_gram65_run0Rows.map Grid.ofRows
private theorem box12112_9_gram65_run0_eq : (box12112_9_gram63_right.bind (run row12112Orientation.signs 17 0x63959563539693656593958292719276936576839582917265329271928686737263)) = box12112_9_gram65_run0 := by decide +kernel

private theorem box12112_9_gram65_run : box12112_9_gram63_right.bind (run row12112Orientation.signs 17 0x63959563539693656593958292719276936576839582917265329271928686737263) = box12112_9_gram65_run0 :=
  box12112_9_gram65_run0_eq

def box12112_9_gram65 : Tree 12 := .close 17 0x63959563539693656593958292719276936576839582917265329271928686737263
private theorem box12112_9_gram65_checked : box12112_9_gram65.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram63_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram65_run (by decide +kernel)

def box12112_9_gram63 : Tree 12 := .split 1 0x8632 2 8 (-179977057157187) box12112_9_gram64 box12112_9_gram65
private theorem box12112_9_gram63_checked : box12112_9_gram63.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram62_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram63_run box12112_9_gram63_left_eq box12112_9_gram63_right_eq box12112_9_gram64_checked box12112_9_gram65_checked

private def box12112_9_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram62_right.bind (run row12112Orientation.signs 4 0x7563768372636532))).map Grid.toRows)
private def box12112_9_gram66_run0 : Option (Grid 12) := box12112_9_gram66_run0Rows.map Grid.ofRows
private theorem box12112_9_gram66_run0_eq : (box12112_9_gram62_right.bind (run row12112Orientation.signs 4 0x7563768372636532)) = box12112_9_gram66_run0 := by decide +kernel

private theorem box12112_9_gram66_run : box12112_9_gram62_right.bind (run row12112Orientation.signs 4 0x7563768372636532) = box12112_9_gram66_run0 :=
  box12112_9_gram66_run0_eq

private def box12112_9_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram66_run0 0 0 2 8 (-182236180419091) false).map Grid.toRows)
private def box12112_9_gram66_left : Option (Grid 12) := box12112_9_gram66_leftRows.map Grid.ofRows
private theorem box12112_9_gram66_left_eq : splitChild? row12112Orientation.signs box12112_9_gram66_run0 0 0 2 8 (-182236180419091) false = box12112_9_gram66_left := by decide +kernel

private def box12112_9_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram66_run0 0 0 2 8 (-182236180419091) true).map Grid.toRows)
private def box12112_9_gram66_right : Option (Grid 12) := box12112_9_gram66_rightRows.map Grid.ofRows
private theorem box12112_9_gram66_right_eq : splitChild? row12112Orientation.signs box12112_9_gram66_run0 0 0 2 8 (-182236180419091) true = box12112_9_gram66_right := by decide +kernel

private def box12112_9_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram66_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_9_gram67_run0 : Option (Grid 12) := box12112_9_gram67_run0Rows.map Grid.ofRows
private theorem box12112_9_gram67_run0_eq : (box12112_9_gram66_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_9_gram67_run0 := by decide +kernel

private theorem box12112_9_gram67_run : box12112_9_gram66_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_9_gram67_run0 :=
  box12112_9_gram67_run0_eq

def box12112_9_gram67 : Tree 12 := .close 1 0x8120
private theorem box12112_9_gram67_checked : box12112_9_gram67.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram66_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram67_run (by decide +kernel)

private theorem box12112_9_gram68_run : box12112_9_gram66_right.bind (run row12112Orientation.signs 0 0x0) = box12112_9_gram66_right :=
  run_from_zero row12112Orientation.signs 0 box12112_9_gram66_right

private def box12112_9_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram66_right 0 0 2 3 (33141860044932) false).map Grid.toRows)
private def box12112_9_gram68_left : Option (Grid 12) := box12112_9_gram68_leftRows.map Grid.ofRows
private theorem box12112_9_gram68_left_eq : splitChild? row12112Orientation.signs box12112_9_gram66_right 0 0 2 3 (33141860044932) false = box12112_9_gram68_left := by decide +kernel

private def box12112_9_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram66_right 0 0 2 3 (33141860044932) true).map Grid.toRows)
private def box12112_9_gram68_right : Option (Grid 12) := box12112_9_gram68_rightRows.map Grid.ofRows
private theorem box12112_9_gram68_right_eq : splitChild? row12112Orientation.signs box12112_9_gram66_right 0 0 2 3 (33141860044932) true = box12112_9_gram68_right := by decide +kernel

private def box12112_9_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram68_left.bind (run row12112Orientation.signs 4 0x7283958292712130))).map Grid.toRows)
private def box12112_9_gram69_run0 : Option (Grid 12) := box12112_9_gram69_run0Rows.map Grid.ofRows
private theorem box12112_9_gram69_run0_eq : (box12112_9_gram68_left.bind (run row12112Orientation.signs 4 0x7283958292712130)) = box12112_9_gram69_run0 := by decide +kernel

private theorem box12112_9_gram69_run : box12112_9_gram68_left.bind (run row12112Orientation.signs 4 0x7283958292712130) = box12112_9_gram69_run0 :=
  box12112_9_gram69_run0_eq

private def box12112_9_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram69_run0 0 0 3 6 (-47110014986550) false).map Grid.toRows)
private def box12112_9_gram69_left : Option (Grid 12) := box12112_9_gram69_leftRows.map Grid.ofRows
private theorem box12112_9_gram69_left_eq : splitChild? row12112Orientation.signs box12112_9_gram69_run0 0 0 3 6 (-47110014986550) false = box12112_9_gram69_left := by decide +kernel

private def box12112_9_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram69_run0 0 0 3 6 (-47110014986550) true).map Grid.toRows)
private def box12112_9_gram69_right : Option (Grid 12) := box12112_9_gram69_rightRows.map Grid.ofRows
private theorem box12112_9_gram69_right_eq : splitChild? row12112Orientation.signs box12112_9_gram69_run0 0 0 3 6 (-47110014986550) true = box12112_9_gram69_right := by decide +kernel

private def box12112_9_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram69_left.bind (run row12112Orientation.signs 6 0x928686959285956393626532))).map Grid.toRows)
private def box12112_9_gram70_run0 : Option (Grid 12) := box12112_9_gram70_run0Rows.map Grid.ofRows
private theorem box12112_9_gram70_run0_eq : (box12112_9_gram69_left.bind (run row12112Orientation.signs 6 0x928686959285956393626532)) = box12112_9_gram70_run0 := by decide +kernel

private theorem box12112_9_gram70_run : box12112_9_gram69_left.bind (run row12112Orientation.signs 6 0x928686959285956393626532) = box12112_9_gram70_run0 :=
  box12112_9_gram70_run0_eq

def box12112_9_gram70 : Tree 12 := .close 6 0x928686959285956393626532
private theorem box12112_9_gram70_checked : box12112_9_gram70.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram69_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram70_run (by decide +kernel)

private def box12112_9_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram69_right.bind (run row12112Orientation.signs 4 0x9362865265326132))).map Grid.toRows)
private def box12112_9_gram71_run0 : Option (Grid 12) := box12112_9_gram71_run0Rows.map Grid.ofRows
private theorem box12112_9_gram71_run0_eq : (box12112_9_gram69_right.bind (run row12112Orientation.signs 4 0x9362865265326132)) = box12112_9_gram71_run0 := by decide +kernel

private theorem box12112_9_gram71_run : box12112_9_gram69_right.bind (run row12112Orientation.signs 4 0x9362865265326132) = box12112_9_gram71_run0 :=
  box12112_9_gram71_run0_eq

private def box12112_9_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram71_run0 0 0 2 8 (-170536739292048) false).map Grid.toRows)
private def box12112_9_gram71_left : Option (Grid 12) := box12112_9_gram71_leftRows.map Grid.ofRows
private theorem box12112_9_gram71_left_eq : splitChild? row12112Orientation.signs box12112_9_gram71_run0 0 0 2 8 (-170536739292048) false = box12112_9_gram71_left := by decide +kernel

private def box12112_9_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram71_run0 0 0 2 8 (-170536739292048) true).map Grid.toRows)
private def box12112_9_gram71_right : Option (Grid 12) := box12112_9_gram71_rightRows.map Grid.ofRows
private theorem box12112_9_gram71_right_eq : splitChild? row12112Orientation.signs box12112_9_gram71_run0 0 0 2 8 (-170536739292048) true = box12112_9_gram71_right := by decide +kernel

private def box12112_9_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram71_left.bind (run row12112Orientation.signs 32 0x31969365956391639582538265329271976121303210619792769176728593657163216395827532653276919761619792869176768372839183538286328132))).map Grid.toRows)
private def box12112_9_gram72_run0 : Option (Grid 12) := box12112_9_gram72_run0Rows.map Grid.ofRows
private theorem box12112_9_gram72_run0_eq : (box12112_9_gram71_left.bind (run row12112Orientation.signs 32 0x31969365956391639582538265329271976121303210619792769176728593657163216395827532653276919761619792869176768372839183538286328132)) = box12112_9_gram72_run0 := by decide +kernel

private theorem box12112_9_gram72_run : box12112_9_gram71_left.bind (run row12112Orientation.signs 32 0x31969365956391639582538265329271976121303210619792769176728593657163216395827532653276919761619792869176768372839183538286328132) = box12112_9_gram72_run0 :=
  box12112_9_gram72_run0_eq

def box12112_9_gram72 : Tree 12 := .close 32 0x31969365956391639582538265329271976121303210619792769176728593657163216395827532653276919761619792869176768372839183538286328132
private theorem box12112_9_gram72_checked : box12112_9_gram72.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram71_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram72_run (by decide +kernel)

private def box12112_9_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram71_right.bind (run row12112Orientation.signs 6 0x917271327285753292868652))).map Grid.toRows)
private def box12112_9_gram73_run0 : Option (Grid 12) := box12112_9_gram73_run0Rows.map Grid.ofRows
private theorem box12112_9_gram73_run0_eq : (box12112_9_gram71_right.bind (run row12112Orientation.signs 6 0x917271327285753292868652)) = box12112_9_gram73_run0 := by decide +kernel

private theorem box12112_9_gram73_run : box12112_9_gram71_right.bind (run row12112Orientation.signs 6 0x917271327285753292868652) = box12112_9_gram73_run0 :=
  box12112_9_gram73_run0_eq

private def box12112_9_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram73_run0 0 0 2 3 (25792932342708) false).map Grid.toRows)
private def box12112_9_gram73_left : Option (Grid 12) := box12112_9_gram73_leftRows.map Grid.ofRows
private theorem box12112_9_gram73_left_eq : splitChild? row12112Orientation.signs box12112_9_gram73_run0 0 0 2 3 (25792932342708) false = box12112_9_gram73_left := by decide +kernel

private def box12112_9_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram73_run0 0 0 2 3 (25792932342708) true).map Grid.toRows)
private def box12112_9_gram73_right : Option (Grid 12) := box12112_9_gram73_rightRows.map Grid.ofRows
private theorem box12112_9_gram73_right_eq : splitChild? row12112Orientation.signs box12112_9_gram73_run0 0 0 2 3 (25792932342708) true = box12112_9_gram73_right := by decide +kernel

private def box12112_9_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram73_left.bind (run row12112Orientation.signs 14 0x32969286869392719365978395829362927192867283865286326532))).map Grid.toRows)
private def box12112_9_gram74_run0 : Option (Grid 12) := box12112_9_gram74_run0Rows.map Grid.ofRows
private theorem box12112_9_gram74_run0_eq : (box12112_9_gram73_left.bind (run row12112Orientation.signs 14 0x32969286869392719365978395829362927192867283865286326532)) = box12112_9_gram74_run0 := by decide +kernel

private theorem box12112_9_gram74_run : box12112_9_gram73_left.bind (run row12112Orientation.signs 14 0x32969286869392719365978395829362927192867283865286326532) = box12112_9_gram74_run0 :=
  box12112_9_gram74_run0_eq

def box12112_9_gram74 : Tree 12 := .close 14 0x32969286869392719365978395829362927192867283865286326532
private theorem box12112_9_gram74_checked : box12112_9_gram74.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram73_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram74_run (by decide +kernel)

private def box12112_9_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram73_right.bind (run row12112Orientation.signs 6 0x928686939263936292712130))).map Grid.toRows)
private def box12112_9_gram75_run0 : Option (Grid 12) := box12112_9_gram75_run0Rows.map Grid.ofRows
private theorem box12112_9_gram75_run0_eq : (box12112_9_gram73_right.bind (run row12112Orientation.signs 6 0x928686939263936292712130)) = box12112_9_gram75_run0 := by decide +kernel

private theorem box12112_9_gram75_run : box12112_9_gram73_right.bind (run row12112Orientation.signs 6 0x928686939263936292712130) = box12112_9_gram75_run0 :=
  box12112_9_gram75_run0_eq

def box12112_9_gram75 : Tree 12 := .close 6 0x928686939263936292712130
private theorem box12112_9_gram75_checked : box12112_9_gram75.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram73_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram75_run (by decide +kernel)

def box12112_9_gram73 : Tree 12 := .split 6 0x917271327285753292868652 2 3 (25792932342708) box12112_9_gram74 box12112_9_gram75
private theorem box12112_9_gram73_checked : box12112_9_gram73.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram71_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram73_run box12112_9_gram73_left_eq box12112_9_gram73_right_eq box12112_9_gram74_checked box12112_9_gram75_checked

def box12112_9_gram71 : Tree 12 := .split 4 0x9362865265326132 2 8 (-170536739292048) box12112_9_gram72 box12112_9_gram73
private theorem box12112_9_gram71_checked : box12112_9_gram71.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram69_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram71_run box12112_9_gram71_left_eq box12112_9_gram71_right_eq box12112_9_gram72_checked box12112_9_gram73_checked

def box12112_9_gram69 : Tree 12 := .split 4 0x7283958292712130 3 6 (-47110014986550) box12112_9_gram70 box12112_9_gram71
private theorem box12112_9_gram69_checked : box12112_9_gram69.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram68_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram69_run box12112_9_gram69_left_eq box12112_9_gram69_right_eq box12112_9_gram70_checked box12112_9_gram71_checked

private def box12112_9_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram68_right.bind (run row12112Orientation.signs 7 0x8296928692639362863292712130))).map Grid.toRows)
private def box12112_9_gram76_run0 : Option (Grid 12) := box12112_9_gram76_run0Rows.map Grid.ofRows
private theorem box12112_9_gram76_run0_eq : (box12112_9_gram68_right.bind (run row12112Orientation.signs 7 0x8296928692639362863292712130)) = box12112_9_gram76_run0 := by decide +kernel

private theorem box12112_9_gram76_run : box12112_9_gram68_right.bind (run row12112Orientation.signs 7 0x8296928692639362863292712130) = box12112_9_gram76_run0 :=
  box12112_9_gram76_run0_eq

def box12112_9_gram76 : Tree 12 := .close 7 0x8296928692639362863292712130
private theorem box12112_9_gram76_checked : box12112_9_gram76.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram68_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram76_run (by decide +kernel)

def box12112_9_gram68 : Tree 12 := .split 0 0x0 2 3 (33141860044932) box12112_9_gram69 box12112_9_gram76
private theorem box12112_9_gram68_checked : box12112_9_gram68.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram66_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram68_run box12112_9_gram68_left_eq box12112_9_gram68_right_eq box12112_9_gram69_checked box12112_9_gram76_checked

def box12112_9_gram66 : Tree 12 := .split 4 0x7563768372636532 2 8 (-182236180419091) box12112_9_gram67 box12112_9_gram68
private theorem box12112_9_gram66_checked : box12112_9_gram66.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram62_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram66_run box12112_9_gram66_left_eq box12112_9_gram66_right_eq box12112_9_gram67_checked box12112_9_gram68_checked

def box12112_9_gram62 : Tree 12 := .split 4 0x6120728386322130 3 6 (-59145494875108) box12112_9_gram63 box12112_9_gram66
private theorem box12112_9_gram62_checked : box12112_9_gram62.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram61_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram62_run box12112_9_gram62_left_eq box12112_9_gram62_right_eq box12112_9_gram63_checked box12112_9_gram66_checked

private def box12112_9_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram61_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_9_gram77_run0 : Option (Grid 12) := box12112_9_gram77_run0Rows.map Grid.ofRows
private theorem box12112_9_gram77_run0_eq : (box12112_9_gram61_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_9_gram77_run0 := by decide +kernel

private theorem box12112_9_gram77_run : box12112_9_gram61_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_9_gram77_run0 :=
  box12112_9_gram77_run0_eq

def box12112_9_gram77 : Tree 12 := .close 1 0x8032
private theorem box12112_9_gram77_checked : box12112_9_gram77.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram61_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram77_run (by decide +kernel)

def box12112_9_gram61 : Tree 12 := .split 0 0x0 2 3 (47839715449381) box12112_9_gram62 box12112_9_gram77
private theorem box12112_9_gram61_checked : box12112_9_gram61.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram60_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram61_run box12112_9_gram61_left_eq box12112_9_gram61_right_eq box12112_9_gram62_checked box12112_9_gram77_checked

private theorem box12112_9_gram78_run : box12112_9_gram60_right.bind (run row12112Orientation.signs 0 0x0) = box12112_9_gram60_right :=
  run_from_zero row12112Orientation.signs 0 box12112_9_gram60_right

private def box12112_9_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram60_right 0 0 2 3 (48014432735374) false).map Grid.toRows)
private def box12112_9_gram78_left : Option (Grid 12) := box12112_9_gram78_leftRows.map Grid.ofRows
private theorem box12112_9_gram78_left_eq : splitChild? row12112Orientation.signs box12112_9_gram60_right 0 0 2 3 (48014432735374) false = box12112_9_gram78_left := by decide +kernel

private def box12112_9_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram60_right 0 0 2 3 (48014432735374) true).map Grid.toRows)
private def box12112_9_gram78_right : Option (Grid 12) := box12112_9_gram78_rightRows.map Grid.ofRows
private theorem box12112_9_gram78_right_eq : splitChild? row12112Orientation.signs box12112_9_gram60_right 0 0 2 3 (48014432735374) true = box12112_9_gram78_right := by decide +kernel

private def box12112_9_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram78_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_9_gram79_run0 : Option (Grid 12) := box12112_9_gram79_run0Rows.map Grid.ofRows
private theorem box12112_9_gram79_run0_eq : (box12112_9_gram78_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_9_gram79_run0 := by decide +kernel

private theorem box12112_9_gram79_run : box12112_9_gram78_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_9_gram79_run0 :=
  box12112_9_gram79_run0_eq

private def box12112_9_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram79_run0 0 0 3 6 (-59145494875108) false).map Grid.toRows)
private def box12112_9_gram79_left : Option (Grid 12) := box12112_9_gram79_leftRows.map Grid.ofRows
private theorem box12112_9_gram79_left_eq : splitChild? row12112Orientation.signs box12112_9_gram79_run0 0 0 3 6 (-59145494875108) false = box12112_9_gram79_left := by decide +kernel

private def box12112_9_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram79_run0 0 0 3 6 (-59145494875108) true).map Grid.toRows)
private def box12112_9_gram79_right : Option (Grid 12) := box12112_9_gram79_rightRows.map Grid.ofRows
private theorem box12112_9_gram79_right_eq : splitChild? row12112Orientation.signs box12112_9_gram79_run0 0 0 3 6 (-59145494875108) true = box12112_9_gram79_right := by decide +kernel

private def box12112_9_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram79_left.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_9_gram80_run0 : Option (Grid 12) := box12112_9_gram80_run0Rows.map Grid.ofRows
private theorem box12112_9_gram80_run0_eq : (box12112_9_gram79_left.bind (run row12112Orientation.signs 1 0x7263)) = box12112_9_gram80_run0 := by decide +kernel

private theorem box12112_9_gram80_run : box12112_9_gram79_left.bind (run row12112Orientation.signs 1 0x7263) = box12112_9_gram80_run0 :=
  box12112_9_gram80_run0_eq

private def box12112_9_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram80_run0 0 0 2 8 (-135438415910918) false).map Grid.toRows)
private def box12112_9_gram80_left : Option (Grid 12) := box12112_9_gram80_leftRows.map Grid.ofRows
private theorem box12112_9_gram80_left_eq : splitChild? row12112Orientation.signs box12112_9_gram80_run0 0 0 2 8 (-135438415910918) false = box12112_9_gram80_left := by decide +kernel

private def box12112_9_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram80_run0 0 0 2 8 (-135438415910918) true).map Grid.toRows)
private def box12112_9_gram80_right : Option (Grid 12) := box12112_9_gram80_rightRows.map Grid.ofRows
private theorem box12112_9_gram80_right_eq : splitChild? row12112Orientation.signs box12112_9_gram80_run0 0 0 2 8 (-135438415910918) true = box12112_9_gram80_right := by decide +kernel

private def box12112_9_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram80_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_9_gram81_run0 : Option (Grid 12) := box12112_9_gram81_run0Rows.map Grid.ofRows
private theorem box12112_9_gram81_run0_eq : (box12112_9_gram80_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_9_gram81_run0 := by decide +kernel

private theorem box12112_9_gram81_run : box12112_9_gram80_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_9_gram81_run0 :=
  box12112_9_gram81_run0_eq

private def box12112_9_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram81_run0 0 0 2 3 (33229218687929) false).map Grid.toRows)
private def box12112_9_gram81_left : Option (Grid 12) := box12112_9_gram81_leftRows.map Grid.ofRows
private theorem box12112_9_gram81_left_eq : splitChild? row12112Orientation.signs box12112_9_gram81_run0 0 0 2 3 (33229218687929) false = box12112_9_gram81_left := by decide +kernel

private def box12112_9_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram81_run0 0 0 2 3 (33229218687929) true).map Grid.toRows)
private def box12112_9_gram81_right : Option (Grid 12) := box12112_9_gram81_rightRows.map Grid.ofRows
private theorem box12112_9_gram81_right_eq : splitChild? row12112Orientation.signs box12112_9_gram81_run0 0 0 2 3 (33229218687929) true = box12112_9_gram81_right := by decide +kernel

private def box12112_9_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram81_left.bind (run row12112Orientation.signs 5 0x95829271728386322130))).map Grid.toRows)
private def box12112_9_gram82_run0 : Option (Grid 12) := box12112_9_gram82_run0Rows.map Grid.ofRows
private theorem box12112_9_gram82_run0_eq : (box12112_9_gram81_left.bind (run row12112Orientation.signs 5 0x95829271728386322130)) = box12112_9_gram82_run0 := by decide +kernel

private theorem box12112_9_gram82_run : box12112_9_gram81_left.bind (run row12112Orientation.signs 5 0x95829271728386322130) = box12112_9_gram82_run0 :=
  box12112_9_gram82_run0_eq

private def box12112_9_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram82_run0 0 0 3 6 (-71180974763666) false).map Grid.toRows)
private def box12112_9_gram82_left : Option (Grid 12) := box12112_9_gram82_leftRows.map Grid.ofRows
private theorem box12112_9_gram82_left_eq : splitChild? row12112Orientation.signs box12112_9_gram82_run0 0 0 3 6 (-71180974763666) false = box12112_9_gram82_left := by decide +kernel

private def box12112_9_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram82_run0 0 0 3 6 (-71180974763666) true).map Grid.toRows)
private def box12112_9_gram82_right : Option (Grid 12) := box12112_9_gram82_rightRows.map Grid.ofRows
private theorem box12112_9_gram82_right_eq : splitChild? row12112Orientation.signs box12112_9_gram82_run0 0 0 3 6 (-71180974763666) true = box12112_9_gram82_right := by decide +kernel

private def box12112_9_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram82_left.bind (run row12112Orientation.signs 5 0x92868695928595636532))).map Grid.toRows)
private def box12112_9_gram83_run0 : Option (Grid 12) := box12112_9_gram83_run0Rows.map Grid.ofRows
private theorem box12112_9_gram83_run0_eq : (box12112_9_gram82_left.bind (run row12112Orientation.signs 5 0x92868695928595636532)) = box12112_9_gram83_run0 := by decide +kernel

private theorem box12112_9_gram83_run : box12112_9_gram82_left.bind (run row12112Orientation.signs 5 0x92868695928595636532) = box12112_9_gram83_run0 :=
  box12112_9_gram83_run0_eq

def box12112_9_gram83 : Tree 12 := .close 5 0x92868695928595636532
private theorem box12112_9_gram83_checked : box12112_9_gram83.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram82_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram83_run (by decide +kernel)

private def box12112_9_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram82_right.bind (run row12112Orientation.signs 6 0x928686959285956393626532))).map Grid.toRows)
private def box12112_9_gram84_run0 : Option (Grid 12) := box12112_9_gram84_run0Rows.map Grid.ofRows
private theorem box12112_9_gram84_run0_eq : (box12112_9_gram82_right.bind (run row12112Orientation.signs 6 0x928686959285956393626532)) = box12112_9_gram84_run0 := by decide +kernel

private theorem box12112_9_gram84_run : box12112_9_gram82_right.bind (run row12112Orientation.signs 6 0x928686959285956393626532) = box12112_9_gram84_run0 :=
  box12112_9_gram84_run0_eq

def box12112_9_gram84 : Tree 12 := .close 6 0x928686959285956393626532
private theorem box12112_9_gram84_checked : box12112_9_gram84.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram82_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram84_run (by decide +kernel)

def box12112_9_gram82 : Tree 12 := .split 5 0x95829271728386322130 3 6 (-71180974763666) box12112_9_gram83 box12112_9_gram84
private theorem box12112_9_gram82_checked : box12112_9_gram82.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram81_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram82_run box12112_9_gram82_left_eq box12112_9_gram82_right_eq box12112_9_gram83_checked box12112_9_gram84_checked

private def box12112_9_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram81_right.bind (run row12112Orientation.signs 11 0x92868695928595639582956293628632653292712130))).map Grid.toRows)
private def box12112_9_gram85_run0 : Option (Grid 12) := box12112_9_gram85_run0Rows.map Grid.ofRows
private theorem box12112_9_gram85_run0_eq : (box12112_9_gram81_right.bind (run row12112Orientation.signs 11 0x92868695928595639582956293628632653292712130)) = box12112_9_gram85_run0 := by decide +kernel

private theorem box12112_9_gram85_run : box12112_9_gram81_right.bind (run row12112Orientation.signs 11 0x92868695928595639582956293628632653292712130) = box12112_9_gram85_run0 :=
  box12112_9_gram85_run0_eq

def box12112_9_gram85 : Tree 12 := .close 11 0x92868695928595639582956293628632653292712130
private theorem box12112_9_gram85_checked : box12112_9_gram85.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram81_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram85_run (by decide +kernel)

def box12112_9_gram81 : Tree 12 := .split 1 0x7283 2 3 (33229218687929) box12112_9_gram82 box12112_9_gram85
private theorem box12112_9_gram81_checked : box12112_9_gram81.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram80_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram81_run box12112_9_gram81_left_eq box12112_9_gram81_right_eq box12112_9_gram82_checked box12112_9_gram85_checked

private def box12112_9_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram80_right.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_9_gram86_run0 : Option (Grid 12) := box12112_9_gram86_run0Rows.map Grid.ofRows
private theorem box12112_9_gram86_run0_eq : (box12112_9_gram80_right.bind (run row12112Orientation.signs 1 0x7283)) = box12112_9_gram86_run0 := by decide +kernel

private theorem box12112_9_gram86_run : box12112_9_gram80_right.bind (run row12112Orientation.signs 1 0x7283) = box12112_9_gram86_run0 :=
  box12112_9_gram86_run0_eq

private def box12112_9_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram86_run0 0 0 2 3 (33229218687929) false).map Grid.toRows)
private def box12112_9_gram86_left : Option (Grid 12) := box12112_9_gram86_leftRows.map Grid.ofRows
private theorem box12112_9_gram86_left_eq : splitChild? row12112Orientation.signs box12112_9_gram86_run0 0 0 2 3 (33229218687929) false = box12112_9_gram86_left := by decide +kernel

private def box12112_9_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram86_run0 0 0 2 3 (33229218687929) true).map Grid.toRows)
private def box12112_9_gram86_right : Option (Grid 12) := box12112_9_gram86_rightRows.map Grid.ofRows
private theorem box12112_9_gram86_right_eq : splitChild? row12112Orientation.signs box12112_9_gram86_run0 0 0 2 3 (33229218687929) true = box12112_9_gram86_right := by decide +kernel

private def box12112_9_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram86_left.bind (run row12112Orientation.signs 26 0x86526598829692869285956386928652659892859563653265985398956395829362653292859563538293628632653292712130))).map Grid.toRows)
private def box12112_9_gram87_run0 : Option (Grid 12) := box12112_9_gram87_run0Rows.map Grid.ofRows
private theorem box12112_9_gram87_run0_eq : (box12112_9_gram86_left.bind (run row12112Orientation.signs 26 0x86526598829692869285956386928652659892859563653265985398956395829362653292859563538293628632653292712130)) = box12112_9_gram87_run0 := by decide +kernel

private theorem box12112_9_gram87_run : box12112_9_gram86_left.bind (run row12112Orientation.signs 26 0x86526598829692869285956386928652659892859563653265985398956395829362653292859563538293628632653292712130) = box12112_9_gram87_run0 :=
  box12112_9_gram87_run0_eq

def box12112_9_gram87 : Tree 12 := .close 26 0x86526598829692869285956386928652659892859563653265985398956395829362653292859563538293628632653292712130
private theorem box12112_9_gram87_checked : box12112_9_gram87.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram86_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram87_run (by decide +kernel)

private def box12112_9_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram86_right.bind (run row12112Orientation.signs 14 0x82969285956395829562936265329271728353829172863271322130))).map Grid.toRows)
private def box12112_9_gram88_run0 : Option (Grid 12) := box12112_9_gram88_run0Rows.map Grid.ofRows
private theorem box12112_9_gram88_run0_eq : (box12112_9_gram86_right.bind (run row12112Orientation.signs 14 0x82969285956395829562936265329271728353829172863271322130)) = box12112_9_gram88_run0 := by decide +kernel

private theorem box12112_9_gram88_run : box12112_9_gram86_right.bind (run row12112Orientation.signs 14 0x82969285956395829562936265329271728353829172863271322130) = box12112_9_gram88_run0 :=
  box12112_9_gram88_run0_eq

def box12112_9_gram88 : Tree 12 := .close 14 0x82969285956395829562936265329271728353829172863271322130
private theorem box12112_9_gram88_checked : box12112_9_gram88.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram86_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram88_run (by decide +kernel)

def box12112_9_gram86 : Tree 12 := .split 1 0x7283 2 3 (33229218687929) box12112_9_gram87 box12112_9_gram88
private theorem box12112_9_gram86_checked : box12112_9_gram86.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram80_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram86_run box12112_9_gram86_left_eq box12112_9_gram86_right_eq box12112_9_gram87_checked box12112_9_gram88_checked

def box12112_9_gram80 : Tree 12 := .split 1 0x7263 2 8 (-135438415910918) box12112_9_gram81 box12112_9_gram86
private theorem box12112_9_gram80_checked : box12112_9_gram80.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram79_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram80_run box12112_9_gram80_left_eq box12112_9_gram80_right_eq box12112_9_gram81_checked box12112_9_gram86_checked

private def box12112_9_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram79_right.bind (run row12112Orientation.signs 3 0x726365326130))).map Grid.toRows)
private def box12112_9_gram89_run0 : Option (Grid 12) := box12112_9_gram89_run0Rows.map Grid.ofRows
private theorem box12112_9_gram89_run0_eq : (box12112_9_gram79_right.bind (run row12112Orientation.signs 3 0x726365326130)) = box12112_9_gram89_run0 := by decide +kernel

private theorem box12112_9_gram89_run : box12112_9_gram79_right.bind (run row12112Orientation.signs 3 0x726365326130) = box12112_9_gram89_run0 :=
  box12112_9_gram89_run0_eq

private def box12112_9_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram89_run0 0 0 2 8 (-135438415910918) false).map Grid.toRows)
private def box12112_9_gram89_left : Option (Grid 12) := box12112_9_gram89_leftRows.map Grid.ofRows
private theorem box12112_9_gram89_left_eq : splitChild? row12112Orientation.signs box12112_9_gram89_run0 0 0 2 8 (-135438415910918) false = box12112_9_gram89_left := by decide +kernel

private def box12112_9_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram89_run0 0 0 2 8 (-135438415910918) true).map Grid.toRows)
private def box12112_9_gram89_right : Option (Grid 12) := box12112_9_gram89_rightRows.map Grid.ofRows
private theorem box12112_9_gram89_right_eq : splitChild? row12112Orientation.signs box12112_9_gram89_run0 0 0 2 8 (-135438415910918) true = box12112_9_gram89_right := by decide +kernel

private theorem box12112_9_gram90_run : box12112_9_gram89_left.bind (run row12112Orientation.signs 0 0x0) = box12112_9_gram89_left :=
  run_from_zero row12112Orientation.signs 0 box12112_9_gram89_left

private def box12112_9_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram89_left 0 0 2 3 (33229218687929) false).map Grid.toRows)
private def box12112_9_gram90_left : Option (Grid 12) := box12112_9_gram90_leftRows.map Grid.ofRows
private theorem box12112_9_gram90_left_eq : splitChild? row12112Orientation.signs box12112_9_gram89_left 0 0 2 3 (33229218687929) false = box12112_9_gram90_left := by decide +kernel

private def box12112_9_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram89_left 0 0 2 3 (33229218687929) true).map Grid.toRows)
private def box12112_9_gram90_right : Option (Grid 12) := box12112_9_gram90_rightRows.map Grid.ofRows
private theorem box12112_9_gram90_right_eq : splitChild? row12112Orientation.signs box12112_9_gram89_left 0 0 2 3 (33229218687929) true = box12112_9_gram90_right := by decide +kernel

private def box12112_9_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram90_left.bind (run row12112Orientation.signs 5 0x95829271728351622130))).map Grid.toRows)
private def box12112_9_gram91_run0 : Option (Grid 12) := box12112_9_gram91_run0Rows.map Grid.ofRows
private theorem box12112_9_gram91_run0_eq : (box12112_9_gram90_left.bind (run row12112Orientation.signs 5 0x95829271728351622130)) = box12112_9_gram91_run0 := by decide +kernel

private theorem box12112_9_gram91_run : box12112_9_gram90_left.bind (run row12112Orientation.signs 5 0x95829271728351622130) = box12112_9_gram91_run0 :=
  box12112_9_gram91_run0_eq

private def box12112_9_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram91_run0 0 0 3 6 (-47110014986550) false).map Grid.toRows)
private def box12112_9_gram91_left : Option (Grid 12) := box12112_9_gram91_leftRows.map Grid.ofRows
private theorem box12112_9_gram91_left_eq : splitChild? row12112Orientation.signs box12112_9_gram91_run0 0 0 3 6 (-47110014986550) false = box12112_9_gram91_left := by decide +kernel

private def box12112_9_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram91_run0 0 0 3 6 (-47110014986550) true).map Grid.toRows)
private def box12112_9_gram91_right : Option (Grid 12) := box12112_9_gram91_rightRows.map Grid.ofRows
private theorem box12112_9_gram91_right_eq : splitChild? row12112Orientation.signs box12112_9_gram91_run0 0 0 3 6 (-47110014986550) true = box12112_9_gram91_right := by decide +kernel

private def box12112_9_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram91_left.bind (run row12112Orientation.signs 7 0x6532659853989563936286326532))).map Grid.toRows)
private def box12112_9_gram92_run0 : Option (Grid 12) := box12112_9_gram92_run0Rows.map Grid.ofRows
private theorem box12112_9_gram92_run0_eq : (box12112_9_gram91_left.bind (run row12112Orientation.signs 7 0x6532659853989563936286326532)) = box12112_9_gram92_run0 := by decide +kernel

private theorem box12112_9_gram92_run : box12112_9_gram91_left.bind (run row12112Orientation.signs 7 0x6532659853989563936286326532) = box12112_9_gram92_run0 :=
  box12112_9_gram92_run0_eq

def box12112_9_gram92 : Tree 12 := .close 7 0x6532659853989563936286326532
private theorem box12112_9_gram92_checked : box12112_9_gram92.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram91_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram92_run (by decide +kernel)

private def box12112_9_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram91_right.bind (run row12112Orientation.signs 13 0xb263b163b372b263b372b263b376768386325163865265326132))).map Grid.toRows)
private def box12112_9_gram93_run0 : Option (Grid 12) := box12112_9_gram93_run0Rows.map Grid.ofRows
private theorem box12112_9_gram93_run0_eq : (box12112_9_gram91_right.bind (run row12112Orientation.signs 13 0xb263b163b372b263b372b263b376768386325163865265326132)) = box12112_9_gram93_run0 := by decide +kernel

private theorem box12112_9_gram93_run : box12112_9_gram91_right.bind (run row12112Orientation.signs 13 0xb263b163b372b263b372b263b376768386325163865265326132) = box12112_9_gram93_run0 :=
  box12112_9_gram93_run0_eq

private def box12112_9_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram93_run0 0 0 2 8 (-147137857037961) false).map Grid.toRows)
private def box12112_9_gram93_left : Option (Grid 12) := box12112_9_gram93_leftRows.map Grid.ofRows
private theorem box12112_9_gram93_left_eq : splitChild? row12112Orientation.signs box12112_9_gram93_run0 0 0 2 8 (-147137857037961) false = box12112_9_gram93_left := by decide +kernel

private def box12112_9_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram93_run0 0 0 2 8 (-147137857037961) true).map Grid.toRows)
private def box12112_9_gram93_right : Option (Grid 12) := box12112_9_gram93_rightRows.map Grid.ofRows
private theorem box12112_9_gram93_right_eq : splitChild? row12112Orientation.signs box12112_9_gram93_run0 0 0 2 8 (-147137857037961) true = box12112_9_gram93_right := by decide +kernel

private def box12112_9_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram93_left.bind (run row12112Orientation.signs 8 0xb263b372927192867283b263b3728632))).map Grid.toRows)
private def box12112_9_gram94_run0 : Option (Grid 12) := box12112_9_gram94_run0Rows.map Grid.ofRows
private theorem box12112_9_gram94_run0_eq : (box12112_9_gram93_left.bind (run row12112Orientation.signs 8 0xb263b372927192867283b263b3728632)) = box12112_9_gram94_run0 := by decide +kernel

private theorem box12112_9_gram94_run : box12112_9_gram93_left.bind (run row12112Orientation.signs 8 0xb263b372927192867283b263b3728632) = box12112_9_gram94_run0 :=
  box12112_9_gram94_run0_eq

private def box12112_9_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram94_run0 0 0 2 3 (25836611664206) false).map Grid.toRows)
private def box12112_9_gram94_left : Option (Grid 12) := box12112_9_gram94_leftRows.map Grid.ofRows
private theorem box12112_9_gram94_left_eq : splitChild? row12112Orientation.signs box12112_9_gram94_run0 0 0 2 3 (25836611664206) false = box12112_9_gram94_left := by decide +kernel

private def box12112_9_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram94_run0 0 0 2 3 (25836611664206) true).map Grid.toRows)
private def box12112_9_gram94_right : Option (Grid 12) := box12112_9_gram94_rightRows.map Grid.ofRows
private theorem box12112_9_gram94_right_eq : splitChild? row12112Orientation.signs box12112_9_gram94_run0 0 0 2 3 (25836611664206) true = box12112_9_gram94_right := by decide +kernel

private def box12112_9_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram94_left.bind (run row12112Orientation.signs 9 0x9276928576b3728395635382b37293626532))).map Grid.toRows)
private def box12112_9_gram95_run0 : Option (Grid 12) := box12112_9_gram95_run0Rows.map Grid.ofRows
private theorem box12112_9_gram95_run0_eq : (box12112_9_gram94_left.bind (run row12112Orientation.signs 9 0x9276928576b3728395635382b37293626532)) = box12112_9_gram95_run0 := by decide +kernel

private theorem box12112_9_gram95_run : box12112_9_gram94_left.bind (run row12112Orientation.signs 9 0x9276928576b3728395635382b37293626532) = box12112_9_gram95_run0 :=
  box12112_9_gram95_run0_eq

def box12112_9_gram95 : Tree 12 := .close 9 0x9276928576b3728395635382b37293626532
private theorem box12112_9_gram95_checked : box12112_9_gram95.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram94_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram95_run (by decide +kernel)

private def box12112_9_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram94_right.bind (run row12112Orientation.signs 7 0xb1a5a1949172b532b13251322130))).map Grid.toRows)
private def box12112_9_gram96_run0 : Option (Grid 12) := box12112_9_gram96_run0Rows.map Grid.ofRows
private theorem box12112_9_gram96_run0_eq : (box12112_9_gram94_right.bind (run row12112Orientation.signs 7 0xb1a5a1949172b532b13251322130)) = box12112_9_gram96_run0 := by decide +kernel

private theorem box12112_9_gram96_run : box12112_9_gram94_right.bind (run row12112Orientation.signs 7 0xb1a5a1949172b532b13251322130) = box12112_9_gram96_run0 :=
  box12112_9_gram96_run0_eq

def box12112_9_gram96 : Tree 12 := .close 7 0xb1a5a1949172b532b13251322130
private theorem box12112_9_gram96_checked : box12112_9_gram96.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram94_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram96_run (by decide +kernel)

def box12112_9_gram94 : Tree 12 := .split 8 0xb263b372927192867283b263b3728632 2 3 (25836611664206) box12112_9_gram95 box12112_9_gram96
private theorem box12112_9_gram94_checked : box12112_9_gram94.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram93_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram94_run box12112_9_gram94_left_eq box12112_9_gram94_right_eq box12112_9_gram95_checked box12112_9_gram96_checked

private def box12112_9_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram93_right.bind (run row12112Orientation.signs 14 0x9276928576b39563b37293626532928676837283b2635382b3728632))).map Grid.toRows)
private def box12112_9_gram97_run0 : Option (Grid 12) := box12112_9_gram97_run0Rows.map Grid.ofRows
private theorem box12112_9_gram97_run0_eq : (box12112_9_gram93_right.bind (run row12112Orientation.signs 14 0x9276928576b39563b37293626532928676837283b2635382b3728632)) = box12112_9_gram97_run0 := by decide +kernel

private theorem box12112_9_gram97_run : box12112_9_gram93_right.bind (run row12112Orientation.signs 14 0x9276928576b39563b37293626532928676837283b2635382b3728632) = box12112_9_gram97_run0 :=
  box12112_9_gram97_run0_eq

def box12112_9_gram97 : Tree 12 := .close 14 0x9276928576b39563b37293626532928676837283b2635382b3728632
private theorem box12112_9_gram97_checked : box12112_9_gram97.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram93_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram97_run (by decide +kernel)

def box12112_9_gram93 : Tree 12 := .split 13 0xb263b163b372b263b372b263b376768386325163865265326132 2 8 (-147137857037961) box12112_9_gram94 box12112_9_gram97
private theorem box12112_9_gram93_checked : box12112_9_gram93.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram91_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram93_run box12112_9_gram93_left_eq box12112_9_gram93_right_eq box12112_9_gram94_checked box12112_9_gram97_checked

def box12112_9_gram91 : Tree 12 := .split 5 0x95829271728351622130 3 6 (-47110014986550) box12112_9_gram92 box12112_9_gram93
private theorem box12112_9_gram91_checked : box12112_9_gram91.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram90_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram91_run box12112_9_gram91_left_eq box12112_9_gram91_right_eq box12112_9_gram92_checked box12112_9_gram93_checked

private def box12112_9_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram90_right.bind (run row12112Orientation.signs 5 0x95829271728372632130))).map Grid.toRows)
private def box12112_9_gram98_run0 : Option (Grid 12) := box12112_9_gram98_run0Rows.map Grid.ofRows
private theorem box12112_9_gram98_run0_eq : (box12112_9_gram90_right.bind (run row12112Orientation.signs 5 0x95829271728372632130)) = box12112_9_gram98_run0 := by decide +kernel

private theorem box12112_9_gram98_run : box12112_9_gram90_right.bind (run row12112Orientation.signs 5 0x95829271728372632130) = box12112_9_gram98_run0 :=
  box12112_9_gram98_run0_eq

private def box12112_9_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram98_run0 0 0 3 6 (-47110014986550) false).map Grid.toRows)
private def box12112_9_gram98_left : Option (Grid 12) := box12112_9_gram98_leftRows.map Grid.ofRows
private theorem box12112_9_gram98_left_eq : splitChild? row12112Orientation.signs box12112_9_gram98_run0 0 0 3 6 (-47110014986550) false = box12112_9_gram98_left := by decide +kernel

private def box12112_9_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram98_run0 0 0 3 6 (-47110014986550) true).map Grid.toRows)
private def box12112_9_gram98_right : Option (Grid 12) := box12112_9_gram98_rightRows.map Grid.ofRows
private theorem box12112_9_gram98_right_eq : splitChild? row12112Orientation.signs box12112_9_gram98_run0 0 0 3 6 (-47110014986550) true = box12112_9_gram98_right := by decide +kernel

private def box12112_9_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram98_left.bind (run row12112Orientation.signs 8 0x92868695928595639562936286326532))).map Grid.toRows)
private def box12112_9_gram99_run0 : Option (Grid 12) := box12112_9_gram99_run0Rows.map Grid.ofRows
private theorem box12112_9_gram99_run0_eq : (box12112_9_gram98_left.bind (run row12112Orientation.signs 8 0x92868695928595639562936286326532)) = box12112_9_gram99_run0 := by decide +kernel

private theorem box12112_9_gram99_run : box12112_9_gram98_left.bind (run row12112Orientation.signs 8 0x92868695928595639562936286326532) = box12112_9_gram99_run0 :=
  box12112_9_gram99_run0_eq

def box12112_9_gram99 : Tree 12 := .close 8 0x92868695928595639562936286326532
private theorem box12112_9_gram99_checked : box12112_9_gram99.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram98_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram99_run (by decide +kernel)

private def box12112_9_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram98_right.bind (run row12112Orientation.signs 13 0x9862865265326598539882969285956395629263936286526532))).map Grid.toRows)
private def box12112_9_gram100_run0 : Option (Grid 12) := box12112_9_gram100_run0Rows.map Grid.ofRows
private theorem box12112_9_gram100_run0_eq : (box12112_9_gram98_right.bind (run row12112Orientation.signs 13 0x9862865265326598539882969285956395629263936286526532)) = box12112_9_gram100_run0 := by decide +kernel

private theorem box12112_9_gram100_run : box12112_9_gram98_right.bind (run row12112Orientation.signs 13 0x9862865265326598539882969285956395629263936286526532) = box12112_9_gram100_run0 :=
  box12112_9_gram100_run0_eq

def box12112_9_gram100 : Tree 12 := .close 13 0x9862865265326598539882969285956395629263936286526532
private theorem box12112_9_gram100_checked : box12112_9_gram100.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram98_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram100_run (by decide +kernel)

def box12112_9_gram98 : Tree 12 := .split 5 0x95829271728372632130 3 6 (-47110014986550) box12112_9_gram99 box12112_9_gram100
private theorem box12112_9_gram98_checked : box12112_9_gram98.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram90_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram98_run box12112_9_gram98_left_eq box12112_9_gram98_right_eq box12112_9_gram99_checked box12112_9_gram100_checked

def box12112_9_gram90 : Tree 12 := .split 0 0x0 2 3 (33229218687929) box12112_9_gram91 box12112_9_gram98
private theorem box12112_9_gram90_checked : box12112_9_gram90.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram89_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram90_run box12112_9_gram90_left_eq box12112_9_gram90_right_eq box12112_9_gram91_checked box12112_9_gram98_checked

private def box12112_9_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram89_right.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_9_gram101_run0 : Option (Grid 12) := box12112_9_gram101_run0Rows.map Grid.ofRows
private theorem box12112_9_gram101_run0_eq : (box12112_9_gram89_right.bind (run row12112Orientation.signs 1 0x8652)) = box12112_9_gram101_run0 := by decide +kernel

private theorem box12112_9_gram101_run : box12112_9_gram89_right.bind (run row12112Orientation.signs 1 0x8652) = box12112_9_gram101_run0 :=
  box12112_9_gram101_run0_eq

private def box12112_9_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram101_run0 0 0 2 3 (33229218687929) false).map Grid.toRows)
private def box12112_9_gram101_left : Option (Grid 12) := box12112_9_gram101_leftRows.map Grid.ofRows
private theorem box12112_9_gram101_left_eq : splitChild? row12112Orientation.signs box12112_9_gram101_run0 0 0 2 3 (33229218687929) false = box12112_9_gram101_left := by decide +kernel

private def box12112_9_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram101_run0 0 0 2 3 (33229218687929) true).map Grid.toRows)
private def box12112_9_gram101_right : Option (Grid 12) := box12112_9_gram101_rightRows.map Grid.ofRows
private theorem box12112_9_gram101_right_eq : splitChild? row12112Orientation.signs box12112_9_gram101_run0 0 0 2 3 (33229218687929) true = box12112_9_gram101_right := by decide +kernel

private def box12112_9_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram101_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4b873b453a182b5325132431054bab387a8b5a285b873b263b832b532b432b13240314310b387b873b263b372b83240314296b2639263b3724381b1309283b2635163b063b3729362813242109286b27676837283816353825162863261322130))).map Grid.toRows)
private def box12112_9_gram102_run0 : Option (Grid 12) := box12112_9_gram102_run0Rows.map Grid.ofRows
private theorem box12112_9_gram102_run0_eq : (box12112_9_gram101_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4b873b453a182b5325132431054bab387a8b5a285b873b263b832b532b432b13240314310b387b873b263b372b83240314296b2639263b3724381b1309283b2635163b063b3729362813242109286b27676837283816353825162863261322130)) = box12112_9_gram102_run0 := by decide +kernel

private def box12112_9_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram102_run0.bind (run row12112Orientation.signs 20 0x51baa1b8a8b5b1a4b873b453a182b5325132431054bab387a8b5a285b873b263b832b532b432b132))).map Grid.toRows)
private def box12112_9_gram102_run32 : Option (Grid 12) := box12112_9_gram102_run32Rows.map Grid.ofRows
private theorem box12112_9_gram102_run32_eq : (box12112_9_gram102_run0.bind (run row12112Orientation.signs 20 0x51baa1b8a8b5b1a4b873b453a182b5325132431054bab387a8b5a285b873b263b832b532b432b132)) = box12112_9_gram102_run32 := by decide +kernel

private theorem box12112_9_gram102_run : box12112_9_gram101_left.bind (run row12112Orientation.signs 52 0x51baa1b8a8b5b1a4b873b453a182b5325132431054bab387a8b5a285b873b263b832b532b432b13240314310b387b873b263b372b83240314296b2639263b3724381b1309283b2635163b063b3729362813242109286b27676837283816353825162863261322130) = box12112_9_gram102_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0x51baa1b8a8b5b1a4b873b453a182b5325132431054bab387a8b5a285b873b263b832b532b432b13240314310b387b873b263b372b83240314296b2639263b3724381b1309283b2635163b063b3729362813242109286b27676837283816353825162863261322130 box12112_9_gram102_run0_eq (box12112_9_gram102_run32_eq)

def box12112_9_gram102 : Tree 12 := .close 52 0x51baa1b8a8b5b1a4b873b453a182b5325132431054bab387a8b5a285b873b263b832b532b432b13240314310b387b873b263b372b83240314296b2639263b3724381b1309283b2635163b063b3729362813242109286b27676837283816353825162863261322130
private theorem box12112_9_gram102_checked : box12112_9_gram102.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram101_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram102_run (by decide +kernel)

private def box12112_9_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram101_right.bind (run row12112Orientation.signs 14 0x9263958292719182936281327132927172838163b162863261322130))).map Grid.toRows)
private def box12112_9_gram103_run0 : Option (Grid 12) := box12112_9_gram103_run0Rows.map Grid.ofRows
private theorem box12112_9_gram103_run0_eq : (box12112_9_gram101_right.bind (run row12112Orientation.signs 14 0x9263958292719182936281327132927172838163b162863261322130)) = box12112_9_gram103_run0 := by decide +kernel

private theorem box12112_9_gram103_run : box12112_9_gram101_right.bind (run row12112Orientation.signs 14 0x9263958292719182936281327132927172838163b162863261322130) = box12112_9_gram103_run0 :=
  box12112_9_gram103_run0_eq

private def box12112_9_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram103_run0 0 0 3 6 (-47110014986550) false).map Grid.toRows)
private def box12112_9_gram103_left : Option (Grid 12) := box12112_9_gram103_leftRows.map Grid.ofRows
private theorem box12112_9_gram103_left_eq : splitChild? row12112Orientation.signs box12112_9_gram103_run0 0 0 3 6 (-47110014986550) false = box12112_9_gram103_left := by decide +kernel

private def box12112_9_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram103_run0 0 0 3 6 (-47110014986550) true).map Grid.toRows)
private def box12112_9_gram103_right : Option (Grid 12) := box12112_9_gram103_rightRows.map Grid.ofRows
private theorem box12112_9_gram103_right_eq : splitChild? row12112Orientation.signs box12112_9_gram103_run0 0 0 3 6 (-47110014986550) true = box12112_9_gram103_right := by decide +kernel

private def box12112_9_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram103_left.bind (run row12112Orientation.signs 14 0x92869276928576838692956286526598928692859563956286326532))).map Grid.toRows)
private def box12112_9_gram104_run0 : Option (Grid 12) := box12112_9_gram104_run0Rows.map Grid.ofRows
private theorem box12112_9_gram104_run0_eq : (box12112_9_gram103_left.bind (run row12112Orientation.signs 14 0x92869276928576838692956286526598928692859563956286326532)) = box12112_9_gram104_run0 := by decide +kernel

private theorem box12112_9_gram104_run : box12112_9_gram103_left.bind (run row12112Orientation.signs 14 0x92869276928576838692956286526598928692859563956286326532) = box12112_9_gram104_run0 :=
  box12112_9_gram104_run0_eq

def box12112_9_gram104 : Tree 12 := .close 14 0x92869276928576838692956286526598928692859563956286326532
private theorem box12112_9_gram104_checked : box12112_9_gram104.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram103_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram104_run (by decide +kernel)

private def box12112_9_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram103_right.bind (run row12112Orientation.signs 13 0x76b3b372b263b372b263b372b263b372b263b372b27676839263))).map Grid.toRows)
private def box12112_9_gram105_run0 : Option (Grid 12) := box12112_9_gram105_run0Rows.map Grid.ofRows
private theorem box12112_9_gram105_run0_eq : (box12112_9_gram103_right.bind (run row12112Orientation.signs 13 0x76b3b372b263b372b263b372b263b372b263b372b27676839263)) = box12112_9_gram105_run0 := by decide +kernel

private theorem box12112_9_gram105_run : box12112_9_gram103_right.bind (run row12112Orientation.signs 13 0x76b3b372b263b372b263b372b263b372b263b372b27676839263) = box12112_9_gram105_run0 :=
  box12112_9_gram105_run0_eq

private def box12112_9_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram105_run0 0 0 2 8 (-123738974783875) false).map Grid.toRows)
private def box12112_9_gram105_left : Option (Grid 12) := box12112_9_gram105_leftRows.map Grid.ofRows
private theorem box12112_9_gram105_left_eq : splitChild? row12112Orientation.signs box12112_9_gram105_run0 0 0 2 8 (-123738974783875) false = box12112_9_gram105_left := by decide +kernel

private def box12112_9_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram105_run0 0 0 2 8 (-123738974783875) true).map Grid.toRows)
private def box12112_9_gram105_right : Option (Grid 12) := box12112_9_gram105_rightRows.map Grid.ofRows
private theorem box12112_9_gram105_right_eq : splitChild? row12112Orientation.signs box12112_9_gram105_run0 0 0 2 8 (-123738974783875) true = box12112_9_gram105_right := by decide +kernel

private def box12112_9_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram105_left.bind (run row12112Orientation.signs 16 0xb194b963b972b3729172b9629286928572839563b2639582658253828632b132))).map Grid.toRows)
private def box12112_9_gram106_run0 : Option (Grid 12) := box12112_9_gram106_run0Rows.map Grid.ofRows
private theorem box12112_9_gram106_run0_eq : (box12112_9_gram105_left.bind (run row12112Orientation.signs 16 0xb194b963b972b3729172b9629286928572839563b2639582658253828632b132)) = box12112_9_gram106_run0 := by decide +kernel

private theorem box12112_9_gram106_run : box12112_9_gram105_left.bind (run row12112Orientation.signs 16 0xb194b963b972b3729172b9629286928572839563b2639582658253828632b132) = box12112_9_gram106_run0 :=
  box12112_9_gram106_run0_eq

def box12112_9_gram106 : Tree 12 := .close 16 0xb194b963b972b3729172b9629286928572839563b2639582658253828632b132
private theorem box12112_9_gram106_checked : box12112_9_gram106.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram105_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram106_run (by decide +kernel)

private def box12112_9_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram105_right.bind (run row12112Orientation.signs 7 0x3287729692867683728386738632))).map Grid.toRows)
private def box12112_9_gram107_run0 : Option (Grid 12) := box12112_9_gram107_run0Rows.map Grid.ofRows
private theorem box12112_9_gram107_run0_eq : (box12112_9_gram105_right.bind (run row12112Orientation.signs 7 0x3287729692867683728386738632)) = box12112_9_gram107_run0 := by decide +kernel

private theorem box12112_9_gram107_run : box12112_9_gram105_right.bind (run row12112Orientation.signs 7 0x3287729692867683728386738632) = box12112_9_gram107_run0 :=
  box12112_9_gram107_run0_eq

def box12112_9_gram107 : Tree 12 := .close 7 0x3287729692867683728386738632
private theorem box12112_9_gram107_checked : box12112_9_gram107.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram105_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram107_run (by decide +kernel)

def box12112_9_gram105 : Tree 12 := .split 13 0x76b3b372b263b372b263b372b263b372b263b372b27676839263 2 8 (-123738974783875) box12112_9_gram106 box12112_9_gram107
private theorem box12112_9_gram105_checked : box12112_9_gram105.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram103_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram105_run box12112_9_gram105_left_eq box12112_9_gram105_right_eq box12112_9_gram106_checked box12112_9_gram107_checked

def box12112_9_gram103 : Tree 12 := .split 14 0x9263958292719182936281327132927172838163b162863261322130 3 6 (-47110014986550) box12112_9_gram104 box12112_9_gram105
private theorem box12112_9_gram103_checked : box12112_9_gram103.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram101_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram103_run box12112_9_gram103_left_eq box12112_9_gram103_right_eq box12112_9_gram104_checked box12112_9_gram105_checked

def box12112_9_gram101 : Tree 12 := .split 1 0x8652 2 3 (33229218687929) box12112_9_gram102 box12112_9_gram103
private theorem box12112_9_gram101_checked : box12112_9_gram101.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram89_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram101_run box12112_9_gram101_left_eq box12112_9_gram101_right_eq box12112_9_gram102_checked box12112_9_gram103_checked

def box12112_9_gram89 : Tree 12 := .split 3 0x726365326130 2 8 (-135438415910918) box12112_9_gram90 box12112_9_gram101
private theorem box12112_9_gram89_checked : box12112_9_gram89.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram79_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram89_run box12112_9_gram89_left_eq box12112_9_gram89_right_eq box12112_9_gram90_checked box12112_9_gram101_checked

def box12112_9_gram79 : Tree 12 := .split 1 0x6032 3 6 (-59145494875108) box12112_9_gram80 box12112_9_gram89
private theorem box12112_9_gram79_checked : box12112_9_gram79.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram78_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram79_run box12112_9_gram79_left_eq box12112_9_gram79_right_eq box12112_9_gram80_checked box12112_9_gram89_checked

private def box12112_9_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram78_right.bind (run row12112Orientation.signs 5 0x92719172728372632130))).map Grid.toRows)
private def box12112_9_gram108_run0 : Option (Grid 12) := box12112_9_gram108_run0Rows.map Grid.ofRows
private theorem box12112_9_gram108_run0_eq : (box12112_9_gram78_right.bind (run row12112Orientation.signs 5 0x92719172728372632130)) = box12112_9_gram108_run0 := by decide +kernel

private theorem box12112_9_gram108_run : box12112_9_gram78_right.bind (run row12112Orientation.signs 5 0x92719172728372632130) = box12112_9_gram108_run0 :=
  box12112_9_gram108_run0_eq

private def box12112_9_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram108_run0 0 0 3 6 (-59145494875108) false).map Grid.toRows)
private def box12112_9_gram108_left : Option (Grid 12) := box12112_9_gram108_leftRows.map Grid.ofRows
private theorem box12112_9_gram108_left_eq : splitChild? row12112Orientation.signs box12112_9_gram108_run0 0 0 3 6 (-59145494875108) false = box12112_9_gram108_left := by decide +kernel

private def box12112_9_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram108_run0 0 0 3 6 (-59145494875108) true).map Grid.toRows)
private def box12112_9_gram108_right : Option (Grid 12) := box12112_9_gram108_rightRows.map Grid.ofRows
private theorem box12112_9_gram108_right_eq : splitChild? row12112Orientation.signs box12112_9_gram108_run0 0 0 3 6 (-59145494875108) true = box12112_9_gram108_right := by decide +kernel

private def box12112_9_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram108_left.bind (run row12112Orientation.signs 17 0x92859265956395826582659882969286863282968632829686739562936286326532))).map Grid.toRows)
private def box12112_9_gram109_run0 : Option (Grid 12) := box12112_9_gram109_run0Rows.map Grid.ofRows
private theorem box12112_9_gram109_run0_eq : (box12112_9_gram108_left.bind (run row12112Orientation.signs 17 0x92859265956395826582659882969286863282968632829686739562936286326532)) = box12112_9_gram109_run0 := by decide +kernel

private theorem box12112_9_gram109_run : box12112_9_gram108_left.bind (run row12112Orientation.signs 17 0x92859265956395826582659882969286863282968632829686739562936286326532) = box12112_9_gram109_run0 :=
  box12112_9_gram109_run0_eq

def box12112_9_gram109 : Tree 12 := .close 17 0x92859265956395826582659882969286863282968632829686739562936286326532
private theorem box12112_9_gram109_checked : box12112_9_gram109.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram108_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram109_run (by decide +kernel)

private def box12112_9_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram108_right.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12112_9_gram110_run0 : Option (Grid 12) := box12112_9_gram110_run0Rows.map Grid.ofRows
private theorem box12112_9_gram110_run0_eq : (box12112_9_gram108_right.bind (run row12112Orientation.signs 1 0x8673)) = box12112_9_gram110_run0 := by decide +kernel

private theorem box12112_9_gram110_run : box12112_9_gram108_right.bind (run row12112Orientation.signs 1 0x8673) = box12112_9_gram110_run0 :=
  box12112_9_gram110_run0_eq

private def box12112_9_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram110_run0 0 0 2 8 (-135438415910918) false).map Grid.toRows)
private def box12112_9_gram110_left : Option (Grid 12) := box12112_9_gram110_leftRows.map Grid.ofRows
private theorem box12112_9_gram110_left_eq : splitChild? row12112Orientation.signs box12112_9_gram110_run0 0 0 2 8 (-135438415910918) false = box12112_9_gram110_left := by decide +kernel

private def box12112_9_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram110_run0 0 0 2 8 (-135438415910918) true).map Grid.toRows)
private def box12112_9_gram110_right : Option (Grid 12) := box12112_9_gram110_rightRows.map Grid.ofRows
private theorem box12112_9_gram110_right_eq : splitChild? row12112Orientation.signs box12112_9_gram110_run0 0 0 2 8 (-135438415910918) true = box12112_9_gram110_right := by decide +kernel

private def box12112_9_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram110_left.bind (run row12112Orientation.signs 10 0x9286869286329271829672969286768372838632))).map Grid.toRows)
private def box12112_9_gram111_run0 : Option (Grid 12) := box12112_9_gram111_run0Rows.map Grid.ofRows
private theorem box12112_9_gram111_run0_eq : (box12112_9_gram110_left.bind (run row12112Orientation.signs 10 0x9286869286329271829672969286768372838632)) = box12112_9_gram111_run0 := by decide +kernel

private theorem box12112_9_gram111_run : box12112_9_gram110_left.bind (run row12112Orientation.signs 10 0x9286869286329271829672969286768372838632) = box12112_9_gram111_run0 :=
  box12112_9_gram111_run0_eq

def box12112_9_gram111 : Tree 12 := .close 10 0x9286869286329271829672969286768372838632
private theorem box12112_9_gram111_checked : box12112_9_gram111.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram110_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram111_run (by decide +kernel)

private theorem box12112_9_gram112_run : box12112_9_gram110_right.bind (run row12112Orientation.signs 0 0x0) = box12112_9_gram110_right :=
  run_from_zero row12112Orientation.signs 0 box12112_9_gram110_right

private def box12112_9_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram110_right 0 0 2 3 (62799646782819) false).map Grid.toRows)
private def box12112_9_gram112_left : Option (Grid 12) := box12112_9_gram112_leftRows.map Grid.ofRows
private theorem box12112_9_gram112_left_eq : splitChild? row12112Orientation.signs box12112_9_gram110_right 0 0 2 3 (62799646782819) false = box12112_9_gram112_left := by decide +kernel

private def box12112_9_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram110_right 0 0 2 3 (62799646782819) true).map Grid.toRows)
private def box12112_9_gram112_right : Option (Grid 12) := box12112_9_gram112_rightRows.map Grid.ofRows
private theorem box12112_9_gram112_right_eq : splitChild? row12112Orientation.signs box12112_9_gram110_right 0 0 2 3 (62799646782819) true = box12112_9_gram112_right := by decide +kernel

private def box12112_9_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram112_left.bind (run row12112Orientation.signs 13 0x9582956292717132703272839183936286326532813290212130))).map Grid.toRows)
private def box12112_9_gram113_run0 : Option (Grid 12) := box12112_9_gram113_run0Rows.map Grid.ofRows
private theorem box12112_9_gram113_run0_eq : (box12112_9_gram112_left.bind (run row12112Orientation.signs 13 0x9582956292717132703272839183936286326532813290212130)) = box12112_9_gram113_run0 := by decide +kernel

private theorem box12112_9_gram113_run : box12112_9_gram112_left.bind (run row12112Orientation.signs 13 0x9582956292717132703272839183936286326532813290212130) = box12112_9_gram113_run0 :=
  box12112_9_gram113_run0_eq

private def box12112_9_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram113_run0 0 0 3 6 (-47110014986550) false).map Grid.toRows)
private def box12112_9_gram113_left : Option (Grid 12) := box12112_9_gram113_leftRows.map Grid.ofRows
private theorem box12112_9_gram113_left_eq : splitChild? row12112Orientation.signs box12112_9_gram113_run0 0 0 3 6 (-47110014986550) false = box12112_9_gram113_left := by decide +kernel

private def box12112_9_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram113_run0 0 0 3 6 (-47110014986550) true).map Grid.toRows)
private def box12112_9_gram113_right : Option (Grid 12) := box12112_9_gram113_rightRows.map Grid.ofRows
private theorem box12112_9_gram113_right_eq : splitChild? row12112Orientation.signs box12112_9_gram113_run0 0 0 3 6 (-47110014986550) true = box12112_9_gram113_right := by decide +kernel

private def box12112_9_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram113_left.bind (run row12112Orientation.signs 4 0x8296928595638632))).map Grid.toRows)
private def box12112_9_gram114_run0 : Option (Grid 12) := box12112_9_gram114_run0Rows.map Grid.ofRows
private theorem box12112_9_gram114_run0_eq : (box12112_9_gram113_left.bind (run row12112Orientation.signs 4 0x8296928595638632)) = box12112_9_gram114_run0 := by decide +kernel

private theorem box12112_9_gram114_run : box12112_9_gram113_left.bind (run row12112Orientation.signs 4 0x8296928595638632) = box12112_9_gram114_run0 :=
  box12112_9_gram114_run0_eq

def box12112_9_gram114 : Tree 12 := .close 4 0x8296928595638632
private theorem box12112_9_gram114_checked : box12112_9_gram114.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram113_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram114_run (by decide +kernel)

private def box12112_9_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram113_right.bind (run row12112Orientation.signs 22 0x9862865286906598829692859563869286526532659892859563907165985398918390739563936265326032))).map Grid.toRows)
private def box12112_9_gram115_run0 : Option (Grid 12) := box12112_9_gram115_run0Rows.map Grid.ofRows
private theorem box12112_9_gram115_run0_eq : (box12112_9_gram113_right.bind (run row12112Orientation.signs 22 0x9862865286906598829692859563869286526532659892859563907165985398918390739563936265326032)) = box12112_9_gram115_run0 := by decide +kernel

private theorem box12112_9_gram115_run : box12112_9_gram113_right.bind (run row12112Orientation.signs 22 0x9862865286906598829692859563869286526532659892859563907165985398918390739563936265326032) = box12112_9_gram115_run0 :=
  box12112_9_gram115_run0_eq

def box12112_9_gram115 : Tree 12 := .close 22 0x9862865286906598829692859563869286526532659892859563907165985398918390739563936265326032
private theorem box12112_9_gram115_checked : box12112_9_gram115.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram113_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram115_run (by decide +kernel)

def box12112_9_gram113 : Tree 12 := .split 13 0x9582956292717132703272839183936286326532813290212130 3 6 (-47110014986550) box12112_9_gram114 box12112_9_gram115
private theorem box12112_9_gram113_checked : box12112_9_gram113.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram112_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram113_run box12112_9_gram113_left_eq box12112_9_gram113_right_eq box12112_9_gram114_checked box12112_9_gram115_checked

private def box12112_9_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram112_right.bind (run row12112Orientation.signs 11 0x92859265958295626598829695628632653292712130))).map Grid.toRows)
private def box12112_9_gram116_run0 : Option (Grid 12) := box12112_9_gram116_run0Rows.map Grid.ofRows
private theorem box12112_9_gram116_run0_eq : (box12112_9_gram112_right.bind (run row12112Orientation.signs 11 0x92859265958295626598829695628632653292712130)) = box12112_9_gram116_run0 := by decide +kernel

private theorem box12112_9_gram116_run : box12112_9_gram112_right.bind (run row12112Orientation.signs 11 0x92859265958295626598829695628632653292712130) = box12112_9_gram116_run0 :=
  box12112_9_gram116_run0_eq

def box12112_9_gram116 : Tree 12 := .close 11 0x92859265958295626598829695628632653292712130
private theorem box12112_9_gram116_checked : box12112_9_gram116.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram112_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram116_run (by decide +kernel)

def box12112_9_gram112 : Tree 12 := .split 0 0x0 2 3 (62799646782819) box12112_9_gram113 box12112_9_gram116
private theorem box12112_9_gram112_checked : box12112_9_gram112.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram110_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram112_run box12112_9_gram112_left_eq box12112_9_gram112_right_eq box12112_9_gram113_checked box12112_9_gram116_checked

def box12112_9_gram110 : Tree 12 := .split 1 0x8673 2 8 (-135438415910918) box12112_9_gram111 box12112_9_gram112
private theorem box12112_9_gram110_checked : box12112_9_gram110.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram108_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram110_run box12112_9_gram110_left_eq box12112_9_gram110_right_eq box12112_9_gram111_checked box12112_9_gram112_checked

def box12112_9_gram108 : Tree 12 := .split 5 0x92719172728372632130 3 6 (-59145494875108) box12112_9_gram109 box12112_9_gram110
private theorem box12112_9_gram108_checked : box12112_9_gram108.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram78_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram108_run box12112_9_gram108_left_eq box12112_9_gram108_right_eq box12112_9_gram109_checked box12112_9_gram110_checked

def box12112_9_gram78 : Tree 12 := .split 0 0x0 2 3 (48014432735374) box12112_9_gram79 box12112_9_gram108
private theorem box12112_9_gram78_checked : box12112_9_gram78.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram60_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram78_run box12112_9_gram78_left_eq box12112_9_gram78_right_eq box12112_9_gram79_checked box12112_9_gram108_checked

def box12112_9_gram60 : Tree 12 := .split 0 0x0 2 8 (-158837298165004) box12112_9_gram61 box12112_9_gram78
theorem box12112_9_gram60_checked : box12112_9_gram60.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram59_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram60_run box12112_9_gram60_left_eq box12112_9_gram60_right_eq box12112_9_gram61_checked box12112_9_gram78_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
