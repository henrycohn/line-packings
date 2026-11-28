module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.Bounds

/-! # Gram checks for row 12112 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_15_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram326_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_15_gram380_run0 : Option (Grid 12) := box12112_15_gram380_run0Rows.map Grid.ofRows
private theorem box12112_15_gram380_run0_eq : (box12112_15_gram326_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_15_gram380_run0 := by decide +kernel

private theorem box12112_15_gram380_run : box12112_15_gram326_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_15_gram380_run0 :=
  box12112_15_gram380_run0_eq

private def box12112_15_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram380_run0 0 0 2 3 (54195746474102) false).map Grid.toRows)
private def box12112_15_gram380_left : Option (Grid 12) := box12112_15_gram380_leftRows.map Grid.ofRows
private theorem box12112_15_gram380_left_eq : splitChild? row12112Orientation.signs box12112_15_gram380_run0 0 0 2 3 (54195746474102) false = box12112_15_gram380_left := by decide +kernel

private def box12112_15_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram380_run0 0 0 2 3 (54195746474102) true).map Grid.toRows)
private def box12112_15_gram380_right : Option (Grid 12) := box12112_15_gram380_rightRows.map Grid.ofRows
private theorem box12112_15_gram380_right_eq : splitChild? row12112Orientation.signs box12112_15_gram380_run0 0 0 2 3 (54195746474102) true = box12112_15_gram380_right := by decide +kernel

private def box12112_15_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram380_left.bind (run row12112Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12112_15_gram381_run0 : Option (Grid 12) := box12112_15_gram381_run0Rows.map Grid.ofRows
private theorem box12112_15_gram381_run0_eq : (box12112_15_gram380_left.bind (run row12112Orientation.signs 3 0x865286326532)) = box12112_15_gram381_run0 := by decide +kernel

private theorem box12112_15_gram381_run : box12112_15_gram380_left.bind (run row12112Orientation.signs 3 0x865286326532) = box12112_15_gram381_run0 :=
  box12112_15_gram381_run0_eq

def box12112_15_gram381 : Tree 12 := .close 3 0x865286326532
private theorem box12112_15_gram381_checked : box12112_15_gram381.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram380_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram381_run (by decide +kernel)

private def box12112_15_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram380_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130))).map Grid.toRows)
private def box12112_15_gram382_run0 : Option (Grid 12) := box12112_15_gram382_run0Rows.map Grid.ofRows
private theorem box12112_15_gram382_run0_eq : (box12112_15_gram380_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130)) = box12112_15_gram382_run0 := by decide +kernel

private theorem box12112_15_gram382_run : box12112_15_gram380_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130) = box12112_15_gram382_run0 :=
  box12112_15_gram382_run0_eq

def box12112_15_gram382 : Tree 12 := .close 9 0x403143214021428543818421421081322130
private theorem box12112_15_gram382_checked : box12112_15_gram382.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram380_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram382_run (by decide +kernel)

def box12112_15_gram380 : Tree 12 := .split 1 0x4285 2 3 (54195746474102) box12112_15_gram381 box12112_15_gram382
theorem box12112_15_gram380_checked : box12112_15_gram380.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram326_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram380_run box12112_15_gram380_left_eq box12112_15_gram380_right_eq box12112_15_gram381_checked box12112_15_gram382_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
