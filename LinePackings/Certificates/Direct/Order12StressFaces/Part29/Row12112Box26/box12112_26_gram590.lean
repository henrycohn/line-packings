module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

/-! # Gram checks for row 12112 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_26_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram478_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_26_gram590_run0 : Option (Grid 12) := box12112_26_gram590_run0Rows.map Grid.ofRows
private theorem box12112_26_gram590_run0_eq : (box12112_26_gram478_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_26_gram590_run0 := by decide +kernel

private theorem box12112_26_gram590_run : box12112_26_gram478_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_26_gram590_run0 :=
  box12112_26_gram590_run0_eq

private def box12112_26_gram590_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram590_run0 0 0 2 3 (59440581089563) false).map Grid.toRows)
private def box12112_26_gram590_left : Option (Grid 12) := box12112_26_gram590_leftRows.map Grid.ofRows
private theorem box12112_26_gram590_left_eq : splitChild? row12112Orientation.signs box12112_26_gram590_run0 0 0 2 3 (59440581089563) false = box12112_26_gram590_left := by decide +kernel

private def box12112_26_gram590_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram590_run0 0 0 2 3 (59440581089563) true).map Grid.toRows)
private def box12112_26_gram590_right : Option (Grid 12) := box12112_26_gram590_rightRows.map Grid.ofRows
private theorem box12112_26_gram590_right_eq : splitChild? row12112Orientation.signs box12112_26_gram590_run0 0 0 2 3 (59440581089563) true = box12112_26_gram590_right := by decide +kernel

private def box12112_26_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram590_left.bind (run row12112Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12112_26_gram591_run0 : Option (Grid 12) := box12112_26_gram591_run0Rows.map Grid.ofRows
private theorem box12112_26_gram591_run0_eq : (box12112_26_gram590_left.bind (run row12112Orientation.signs 3 0x865286326532)) = box12112_26_gram591_run0 := by decide +kernel

private theorem box12112_26_gram591_run : box12112_26_gram590_left.bind (run row12112Orientation.signs 3 0x865286326532) = box12112_26_gram591_run0 :=
  box12112_26_gram591_run0_eq

def box12112_26_gram591 : Tree 12 := .close 3 0x865286326532
private theorem box12112_26_gram591_checked : box12112_26_gram591.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram590_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram591_run (by decide +kernel)

private def box12112_26_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram590_right.bind (run row12112Orientation.signs 9 0x204142314031428543818421421081322130))).map Grid.toRows)
private def box12112_26_gram592_run0 : Option (Grid 12) := box12112_26_gram592_run0Rows.map Grid.ofRows
private theorem box12112_26_gram592_run0_eq : (box12112_26_gram590_right.bind (run row12112Orientation.signs 9 0x204142314031428543818421421081322130)) = box12112_26_gram592_run0 := by decide +kernel

private theorem box12112_26_gram592_run : box12112_26_gram590_right.bind (run row12112Orientation.signs 9 0x204142314031428543818421421081322130) = box12112_26_gram592_run0 :=
  box12112_26_gram592_run0_eq

def box12112_26_gram592 : Tree 12 := .close 9 0x204142314031428543818421421081322130
private theorem box12112_26_gram592_checked : box12112_26_gram592.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram590_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram592_run (by decide +kernel)

def box12112_26_gram590 : Tree 12 := .split 1 0x4285 2 3 (59440581089563) box12112_26_gram591 box12112_26_gram592
theorem box12112_26_gram590_checked : box12112_26_gram590.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram478_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram590_run box12112_26_gram590_left_eq box12112_26_gram590_right_eq box12112_26_gram591_checked box12112_26_gram592_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
