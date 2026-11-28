module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.Bounds

/-! # Gram checks for row 12112 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_19_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram392_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_19_gram468_run0 : Option (Grid 12) := box12112_19_gram468_run0Rows.map Grid.ofRows
private theorem box12112_19_gram468_run0_eq : (box12112_19_gram392_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_19_gram468_run0 := by decide +kernel

private theorem box12112_19_gram468_run : box12112_19_gram392_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_19_gram468_run0 :=
  box12112_19_gram468_run0_eq

private def box12112_19_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram468_run0 0 0 2 3 (56097019229900) false).map Grid.toRows)
private def box12112_19_gram468_left : Option (Grid 12) := box12112_19_gram468_leftRows.map Grid.ofRows
private theorem box12112_19_gram468_left_eq : splitChild? row12112Orientation.signs box12112_19_gram468_run0 0 0 2 3 (56097019229900) false = box12112_19_gram468_left := by decide +kernel

private def box12112_19_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram468_run0 0 0 2 3 (56097019229900) true).map Grid.toRows)
private def box12112_19_gram468_right : Option (Grid 12) := box12112_19_gram468_rightRows.map Grid.ofRows
private theorem box12112_19_gram468_right_eq : splitChild? row12112Orientation.signs box12112_19_gram468_run0 0 0 2 3 (56097019229900) true = box12112_19_gram468_right := by decide +kernel

private def box12112_19_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram468_left.bind (run row12112Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12112_19_gram469_run0 : Option (Grid 12) := box12112_19_gram469_run0Rows.map Grid.ofRows
private theorem box12112_19_gram469_run0_eq : (box12112_19_gram468_left.bind (run row12112Orientation.signs 3 0x865286326532)) = box12112_19_gram469_run0 := by decide +kernel

private theorem box12112_19_gram469_run : box12112_19_gram468_left.bind (run row12112Orientation.signs 3 0x865286326532) = box12112_19_gram469_run0 :=
  box12112_19_gram469_run0_eq

def box12112_19_gram469 : Tree 12 := .close 3 0x865286326532
private theorem box12112_19_gram469_checked : box12112_19_gram469.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram468_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram469_run (by decide +kernel)

private def box12112_19_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram468_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130))).map Grid.toRows)
private def box12112_19_gram470_run0 : Option (Grid 12) := box12112_19_gram470_run0Rows.map Grid.ofRows
private theorem box12112_19_gram470_run0_eq : (box12112_19_gram468_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130)) = box12112_19_gram470_run0 := by decide +kernel

private theorem box12112_19_gram470_run : box12112_19_gram468_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130) = box12112_19_gram470_run0 :=
  box12112_19_gram470_run0_eq

def box12112_19_gram470 : Tree 12 := .close 9 0x403143214021428543818421421081322130
private theorem box12112_19_gram470_checked : box12112_19_gram470.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram468_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram470_run (by decide +kernel)

def box12112_19_gram468 : Tree 12 := .split 1 0x4285 2 3 (56097019229900) box12112_19_gram469 box12112_19_gram470
theorem box12112_19_gram468_checked : box12112_19_gram468.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram392_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram468_run box12112_19_gram468_left_eq box12112_19_gram468_right_eq box12112_19_gram469_checked box12112_19_gram470_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
