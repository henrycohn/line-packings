module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

/-! # Gram checks for row 12112 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_27_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram474_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_27_gram588_run0 : Option (Grid 12) := box12112_27_gram588_run0Rows.map Grid.ofRows
private theorem box12112_27_gram588_run0_eq : (box12112_27_gram474_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_27_gram588_run0 := by decide +kernel

private theorem box12112_27_gram588_run : box12112_27_gram474_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_27_gram588_run0 :=
  box12112_27_gram588_run0_eq

private def box12112_27_gram588_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram588_run0 0 0 2 3 (59919929878511) false).map Grid.toRows)
private def box12112_27_gram588_left : Option (Grid 12) := box12112_27_gram588_leftRows.map Grid.ofRows
private theorem box12112_27_gram588_left_eq : splitChild? row12112Orientation.signs box12112_27_gram588_run0 0 0 2 3 (59919929878511) false = box12112_27_gram588_left := by decide +kernel

private def box12112_27_gram588_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram588_run0 0 0 2 3 (59919929878511) true).map Grid.toRows)
private def box12112_27_gram588_right : Option (Grid 12) := box12112_27_gram588_rightRows.map Grid.ofRows
private theorem box12112_27_gram588_right_eq : splitChild? row12112Orientation.signs box12112_27_gram588_run0 0 0 2 3 (59919929878511) true = box12112_27_gram588_right := by decide +kernel

private def box12112_27_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram588_left.bind (run row12112Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12112_27_gram589_run0 : Option (Grid 12) := box12112_27_gram589_run0Rows.map Grid.ofRows
private theorem box12112_27_gram589_run0_eq : (box12112_27_gram588_left.bind (run row12112Orientation.signs 3 0x865286326532)) = box12112_27_gram589_run0 := by decide +kernel

private theorem box12112_27_gram589_run : box12112_27_gram588_left.bind (run row12112Orientation.signs 3 0x865286326532) = box12112_27_gram589_run0 :=
  box12112_27_gram589_run0_eq

def box12112_27_gram589 : Tree 12 := .close 3 0x865286326532
private theorem box12112_27_gram589_checked : box12112_27_gram589.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram588_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram589_run (by decide +kernel)

private def box12112_27_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram588_right.bind (run row12112Orientation.signs 9 0x204142314031428543818421421081322130))).map Grid.toRows)
private def box12112_27_gram590_run0 : Option (Grid 12) := box12112_27_gram590_run0Rows.map Grid.ofRows
private theorem box12112_27_gram590_run0_eq : (box12112_27_gram588_right.bind (run row12112Orientation.signs 9 0x204142314031428543818421421081322130)) = box12112_27_gram590_run0 := by decide +kernel

private theorem box12112_27_gram590_run : box12112_27_gram588_right.bind (run row12112Orientation.signs 9 0x204142314031428543818421421081322130) = box12112_27_gram590_run0 :=
  box12112_27_gram590_run0_eq

def box12112_27_gram590 : Tree 12 := .close 9 0x204142314031428543818421421081322130
private theorem box12112_27_gram590_checked : box12112_27_gram590.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram588_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram590_run (by decide +kernel)

def box12112_27_gram588 : Tree 12 := .split 1 0x4285 2 3 (59919929878511) box12112_27_gram589 box12112_27_gram590
theorem box12112_27_gram588_checked : box12112_27_gram588.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram474_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram588_run box12112_27_gram588_left_eq box12112_27_gram588_right_eq box12112_27_gram589_checked box12112_27_gram590_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
