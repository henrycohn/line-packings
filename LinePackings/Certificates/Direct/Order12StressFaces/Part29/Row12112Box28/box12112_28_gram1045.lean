module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

/-! # Gram checks for row 12112 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_28_gram1045_run : box12112_28_gram951_right.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram951_right :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram951_right

private def box12112_28_gram1045_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram951_right 0 0 2 3 (60485458353265) false).map Grid.toRows)
private def box12112_28_gram1045_left : Option (Grid 12) := box12112_28_gram1045_leftRows.map Grid.ofRows
private theorem box12112_28_gram1045_left_eq : splitChild? row12112Orientation.signs box12112_28_gram951_right 0 0 2 3 (60485458353265) false = box12112_28_gram1045_left := by decide +kernel

private def box12112_28_gram1045_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram951_right 0 0 2 3 (60485458353265) true).map Grid.toRows)
private def box12112_28_gram1045_right : Option (Grid 12) := box12112_28_gram1045_rightRows.map Grid.ofRows
private theorem box12112_28_gram1045_right_eq : splitChild? row12112Orientation.signs box12112_28_gram951_right 0 0 2 3 (60485458353265) true = box12112_28_gram1045_right := by decide +kernel

private def box12112_28_gram1046_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1045_left.bind (run row12112Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12112_28_gram1046_run0 : Option (Grid 12) := box12112_28_gram1046_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1046_run0_eq : (box12112_28_gram1045_left.bind (run row12112Orientation.signs 3 0x865286326532)) = box12112_28_gram1046_run0 := by decide +kernel

private theorem box12112_28_gram1046_run : box12112_28_gram1045_left.bind (run row12112Orientation.signs 3 0x865286326532) = box12112_28_gram1046_run0 :=
  box12112_28_gram1046_run0_eq

def box12112_28_gram1046 : Tree 12 := .close 3 0x865286326532
private theorem box12112_28_gram1046_checked : box12112_28_gram1046.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1045_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1046_run (by decide +kernel)

private def box12112_28_gram1047_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1045_right.bind (run row12112Orientation.signs 6 0x863282636382865286326532))).map Grid.toRows)
private def box12112_28_gram1047_run0 : Option (Grid 12) := box12112_28_gram1047_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1047_run0_eq : (box12112_28_gram1045_right.bind (run row12112Orientation.signs 6 0x863282636382865286326532)) = box12112_28_gram1047_run0 := by decide +kernel

private theorem box12112_28_gram1047_run : box12112_28_gram1045_right.bind (run row12112Orientation.signs 6 0x863282636382865286326532) = box12112_28_gram1047_run0 :=
  box12112_28_gram1047_run0_eq

def box12112_28_gram1047 : Tree 12 := .close 6 0x863282636382865286326532
private theorem box12112_28_gram1047_checked : box12112_28_gram1047.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1045_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1047_run (by decide +kernel)

def box12112_28_gram1045 : Tree 12 := .split 0 0x0 2 3 (60485458353265) box12112_28_gram1046 box12112_28_gram1047
theorem box12112_28_gram1045_checked : box12112_28_gram1045.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram951_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1045_run box12112_28_gram1045_left_eq box12112_28_gram1045_right_eq box12112_28_gram1046_checked box12112_28_gram1047_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
