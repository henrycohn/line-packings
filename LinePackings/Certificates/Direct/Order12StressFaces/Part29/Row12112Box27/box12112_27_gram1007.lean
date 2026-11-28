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
private def box12112_27_gram1007_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram923_right.bind (run row12112Orientation.signs 2 0x65828632))).map Grid.toRows)
private def box12112_27_gram1007_run0 : Option (Grid 12) := box12112_27_gram1007_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1007_run0_eq : (box12112_27_gram923_right.bind (run row12112Orientation.signs 2 0x65828632)) = box12112_27_gram1007_run0 := by decide +kernel

private theorem box12112_27_gram1007_run : box12112_27_gram923_right.bind (run row12112Orientation.signs 2 0x65828632) = box12112_27_gram1007_run0 :=
  box12112_27_gram1007_run0_eq

private def box12112_27_gram1007_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1007_run0 0 0 2 3 (60005562759987) false).map Grid.toRows)
private def box12112_27_gram1007_left : Option (Grid 12) := box12112_27_gram1007_leftRows.map Grid.ofRows
private theorem box12112_27_gram1007_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1007_run0 0 0 2 3 (60005562759987) false = box12112_27_gram1007_left := by decide +kernel

private def box12112_27_gram1007_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1007_run0 0 0 2 3 (60005562759987) true).map Grid.toRows)
private def box12112_27_gram1007_right : Option (Grid 12) := box12112_27_gram1007_rightRows.map Grid.ofRows
private theorem box12112_27_gram1007_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1007_run0 0 0 2 3 (60005562759987) true = box12112_27_gram1007_right := by decide +kernel

private def box12112_27_gram1008_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1007_left.bind (run row12112Orientation.signs 1 0x6352))).map Grid.toRows)
private def box12112_27_gram1008_run0 : Option (Grid 12) := box12112_27_gram1008_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1008_run0_eq : (box12112_27_gram1007_left.bind (run row12112Orientation.signs 1 0x6352)) = box12112_27_gram1008_run0 := by decide +kernel

private theorem box12112_27_gram1008_run : box12112_27_gram1007_left.bind (run row12112Orientation.signs 1 0x6352) = box12112_27_gram1008_run0 :=
  box12112_27_gram1008_run0_eq

def box12112_27_gram1008 : Tree 12 := .close 1 0x6352
private theorem box12112_27_gram1008_checked : box12112_27_gram1008.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1007_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1008_run (by decide +kernel)

private def box12112_27_gram1009_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1007_right.bind (run row12112Orientation.signs 7 0x8163638261828652653281322130))).map Grid.toRows)
private def box12112_27_gram1009_run0 : Option (Grid 12) := box12112_27_gram1009_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1009_run0_eq : (box12112_27_gram1007_right.bind (run row12112Orientation.signs 7 0x8163638261828652653281322130)) = box12112_27_gram1009_run0 := by decide +kernel

private theorem box12112_27_gram1009_run : box12112_27_gram1007_right.bind (run row12112Orientation.signs 7 0x8163638261828652653281322130) = box12112_27_gram1009_run0 :=
  box12112_27_gram1009_run0_eq

def box12112_27_gram1009 : Tree 12 := .close 7 0x8163638261828652653281322130
private theorem box12112_27_gram1009_checked : box12112_27_gram1009.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1007_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1009_run (by decide +kernel)

def box12112_27_gram1007 : Tree 12 := .split 2 0x65828632 2 3 (60005562759987) box12112_27_gram1008 box12112_27_gram1009
theorem box12112_27_gram1007_checked : box12112_27_gram1007.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram923_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1007_run box12112_27_gram1007_left_eq box12112_27_gram1007_right_eq box12112_27_gram1008_checked box12112_27_gram1009_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
