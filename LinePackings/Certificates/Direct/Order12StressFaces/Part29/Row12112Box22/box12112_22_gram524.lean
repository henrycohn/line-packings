module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

/-! # Gram checks for row 12112 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_22_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram430_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_22_gram524_run0 : Option (Grid 12) := box12112_22_gram524_run0Rows.map Grid.ofRows
private theorem box12112_22_gram524_run0_eq : (box12112_22_gram430_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_22_gram524_run0 := by decide +kernel

private theorem box12112_22_gram524_run : box12112_22_gram430_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_22_gram524_run0 :=
  box12112_22_gram524_run0_eq

private def box12112_22_gram524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram524_run0 0 0 2 3 (57527428670519) false).map Grid.toRows)
private def box12112_22_gram524_left : Option (Grid 12) := box12112_22_gram524_leftRows.map Grid.ofRows
private theorem box12112_22_gram524_left_eq : splitChild? row12112Orientation.signs box12112_22_gram524_run0 0 0 2 3 (57527428670519) false = box12112_22_gram524_left := by decide +kernel

private def box12112_22_gram524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram524_run0 0 0 2 3 (57527428670519) true).map Grid.toRows)
private def box12112_22_gram524_right : Option (Grid 12) := box12112_22_gram524_rightRows.map Grid.ofRows
private theorem box12112_22_gram524_right_eq : splitChild? row12112Orientation.signs box12112_22_gram524_run0 0 0 2 3 (57527428670519) true = box12112_22_gram524_right := by decide +kernel

private def box12112_22_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram524_left.bind (run row12112Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12112_22_gram525_run0 : Option (Grid 12) := box12112_22_gram525_run0Rows.map Grid.ofRows
private theorem box12112_22_gram525_run0_eq : (box12112_22_gram524_left.bind (run row12112Orientation.signs 3 0x865286326532)) = box12112_22_gram525_run0 := by decide +kernel

private theorem box12112_22_gram525_run : box12112_22_gram524_left.bind (run row12112Orientation.signs 3 0x865286326532) = box12112_22_gram525_run0 :=
  box12112_22_gram525_run0_eq

def box12112_22_gram525 : Tree 12 := .close 3 0x865286326532
private theorem box12112_22_gram525_checked : box12112_22_gram525.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram524_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram525_run (by decide +kernel)

private def box12112_22_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram524_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130))).map Grid.toRows)
private def box12112_22_gram526_run0 : Option (Grid 12) := box12112_22_gram526_run0Rows.map Grid.ofRows
private theorem box12112_22_gram526_run0_eq : (box12112_22_gram524_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130)) = box12112_22_gram526_run0 := by decide +kernel

private theorem box12112_22_gram526_run : box12112_22_gram524_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130) = box12112_22_gram526_run0 :=
  box12112_22_gram526_run0_eq

def box12112_22_gram526 : Tree 12 := .close 9 0x403143214021428543818421421081322130
private theorem box12112_22_gram526_checked : box12112_22_gram526.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram524_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram526_run (by decide +kernel)

def box12112_22_gram524 : Tree 12 := .split 1 0x4285 2 3 (57527428670519) box12112_22_gram525 box12112_22_gram526
theorem box12112_22_gram524_checked : box12112_22_gram524.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram430_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram524_run box12112_22_gram524_left_eq box12112_22_gram524_right_eq box12112_22_gram525_checked box12112_22_gram526_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
