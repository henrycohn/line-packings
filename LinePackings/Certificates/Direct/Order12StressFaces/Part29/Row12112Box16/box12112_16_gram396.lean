module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.Bounds

/-! # Gram checks for row 12112 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_16_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram340_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_16_gram396_run0 : Option (Grid 12) := box12112_16_gram396_run0Rows.map Grid.ofRows
private theorem box12112_16_gram396_run0_eq : (box12112_16_gram340_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_16_gram396_run0 := by decide +kernel

private theorem box12112_16_gram396_run : box12112_16_gram340_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_16_gram396_run0 :=
  box12112_16_gram396_run0_eq

private def box12112_16_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram396_run0 0 0 2 3 (54670428252506) false).map Grid.toRows)
private def box12112_16_gram396_left : Option (Grid 12) := box12112_16_gram396_leftRows.map Grid.ofRows
private theorem box12112_16_gram396_left_eq : splitChild? row12112Orientation.signs box12112_16_gram396_run0 0 0 2 3 (54670428252506) false = box12112_16_gram396_left := by decide +kernel

private def box12112_16_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram396_run0 0 0 2 3 (54670428252506) true).map Grid.toRows)
private def box12112_16_gram396_right : Option (Grid 12) := box12112_16_gram396_rightRows.map Grid.ofRows
private theorem box12112_16_gram396_right_eq : splitChild? row12112Orientation.signs box12112_16_gram396_run0 0 0 2 3 (54670428252506) true = box12112_16_gram396_right := by decide +kernel

private def box12112_16_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram396_left.bind (run row12112Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12112_16_gram397_run0 : Option (Grid 12) := box12112_16_gram397_run0Rows.map Grid.ofRows
private theorem box12112_16_gram397_run0_eq : (box12112_16_gram396_left.bind (run row12112Orientation.signs 3 0x865286326532)) = box12112_16_gram397_run0 := by decide +kernel

private theorem box12112_16_gram397_run : box12112_16_gram396_left.bind (run row12112Orientation.signs 3 0x865286326532) = box12112_16_gram397_run0 :=
  box12112_16_gram397_run0_eq

def box12112_16_gram397 : Tree 12 := .close 3 0x865286326532
private theorem box12112_16_gram397_checked : box12112_16_gram397.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram396_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram397_run (by decide +kernel)

private def box12112_16_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram396_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130))).map Grid.toRows)
private def box12112_16_gram398_run0 : Option (Grid 12) := box12112_16_gram398_run0Rows.map Grid.ofRows
private theorem box12112_16_gram398_run0_eq : (box12112_16_gram396_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130)) = box12112_16_gram398_run0 := by decide +kernel

private theorem box12112_16_gram398_run : box12112_16_gram396_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130) = box12112_16_gram398_run0 :=
  box12112_16_gram398_run0_eq

def box12112_16_gram398 : Tree 12 := .close 9 0x403143214021428543818421421081322130
private theorem box12112_16_gram398_checked : box12112_16_gram398.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram396_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram398_run (by decide +kernel)

def box12112_16_gram396 : Tree 12 := .split 1 0x4285 2 3 (54670428252506) box12112_16_gram397 box12112_16_gram398
theorem box12112_16_gram396_checked : box12112_16_gram396.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram340_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram396_run box12112_16_gram396_left_eq box12112_16_gram396_right_eq box12112_16_gram397_checked box12112_16_gram398_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
