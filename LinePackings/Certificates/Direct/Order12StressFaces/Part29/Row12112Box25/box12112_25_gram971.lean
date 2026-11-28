module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.Bounds

/-! # Gram checks for row 12112 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_25_gram971_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram903_right.bind (run row12112Orientation.signs 2 0x65828632))).map Grid.toRows)
private def box12112_25_gram971_run0 : Option (Grid 12) := box12112_25_gram971_run0Rows.map Grid.ofRows
private theorem box12112_25_gram971_run0_eq : (box12112_25_gram903_right.bind (run row12112Orientation.signs 2 0x65828632)) = box12112_25_gram971_run0 := by decide +kernel

private theorem box12112_25_gram971_run : box12112_25_gram903_right.bind (run row12112Orientation.signs 2 0x65828632) = box12112_25_gram971_run0 :=
  box12112_25_gram971_run0_eq

private def box12112_25_gram971_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram971_run0 0 0 2 3 (59047044670884) false).map Grid.toRows)
private def box12112_25_gram971_left : Option (Grid 12) := box12112_25_gram971_leftRows.map Grid.ofRows
private theorem box12112_25_gram971_left_eq : splitChild? row12112Orientation.signs box12112_25_gram971_run0 0 0 2 3 (59047044670884) false = box12112_25_gram971_left := by decide +kernel

private def box12112_25_gram971_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram971_run0 0 0 2 3 (59047044670884) true).map Grid.toRows)
private def box12112_25_gram971_right : Option (Grid 12) := box12112_25_gram971_rightRows.map Grid.ofRows
private theorem box12112_25_gram971_right_eq : splitChild? row12112Orientation.signs box12112_25_gram971_run0 0 0 2 3 (59047044670884) true = box12112_25_gram971_right := by decide +kernel

private def box12112_25_gram972_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram971_left.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_25_gram972_run0 : Option (Grid 12) := box12112_25_gram972_run0Rows.map Grid.ofRows
private theorem box12112_25_gram972_run0_eq : (box12112_25_gram971_left.bind (run row12112Orientation.signs 1 0x6532)) = box12112_25_gram972_run0 := by decide +kernel

private theorem box12112_25_gram972_run : box12112_25_gram971_left.bind (run row12112Orientation.signs 1 0x6532) = box12112_25_gram972_run0 :=
  box12112_25_gram972_run0_eq

def box12112_25_gram972 : Tree 12 := .close 1 0x6532
private theorem box12112_25_gram972_checked : box12112_25_gram972.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram971_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram972_run (by decide +kernel)

private def box12112_25_gram973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram971_right.bind (run row12112Orientation.signs 7 0x8163638261828652653281322130))).map Grid.toRows)
private def box12112_25_gram973_run0 : Option (Grid 12) := box12112_25_gram973_run0Rows.map Grid.ofRows
private theorem box12112_25_gram973_run0_eq : (box12112_25_gram971_right.bind (run row12112Orientation.signs 7 0x8163638261828652653281322130)) = box12112_25_gram973_run0 := by decide +kernel

private theorem box12112_25_gram973_run : box12112_25_gram971_right.bind (run row12112Orientation.signs 7 0x8163638261828652653281322130) = box12112_25_gram973_run0 :=
  box12112_25_gram973_run0_eq

def box12112_25_gram973 : Tree 12 := .close 7 0x8163638261828652653281322130
private theorem box12112_25_gram973_checked : box12112_25_gram973.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram971_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram973_run (by decide +kernel)

def box12112_25_gram971 : Tree 12 := .split 2 0x65828632 2 3 (59047044670884) box12112_25_gram972 box12112_25_gram973
theorem box12112_25_gram971_checked : box12112_25_gram971.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram903_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram971_run box12112_25_gram971_left_eq box12112_25_gram971_right_eq box12112_25_gram972_checked box12112_25_gram973_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
