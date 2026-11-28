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
private def box12112_26_gram1001_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram923_right.bind (run row12112Orientation.signs 2 0x65828632))).map Grid.toRows)
private def box12112_26_gram1001_run0 : Option (Grid 12) := box12112_26_gram1001_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1001_run0_eq : (box12112_26_gram923_right.bind (run row12112Orientation.signs 2 0x65828632)) = box12112_26_gram1001_run0 := by decide +kernel

private theorem box12112_26_gram1001_run : box12112_26_gram923_right.bind (run row12112Orientation.signs 2 0x65828632) = box12112_26_gram1001_run0 :=
  box12112_26_gram1001_run0_eq

private def box12112_26_gram1001_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1001_run0 0 0 2 3 (59526091532558) false).map Grid.toRows)
private def box12112_26_gram1001_left : Option (Grid 12) := box12112_26_gram1001_leftRows.map Grid.ofRows
private theorem box12112_26_gram1001_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1001_run0 0 0 2 3 (59526091532558) false = box12112_26_gram1001_left := by decide +kernel

private def box12112_26_gram1001_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1001_run0 0 0 2 3 (59526091532558) true).map Grid.toRows)
private def box12112_26_gram1001_right : Option (Grid 12) := box12112_26_gram1001_rightRows.map Grid.ofRows
private theorem box12112_26_gram1001_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1001_run0 0 0 2 3 (59526091532558) true = box12112_26_gram1001_right := by decide +kernel

private def box12112_26_gram1002_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1001_left.bind (run row12112Orientation.signs 1 0x6352))).map Grid.toRows)
private def box12112_26_gram1002_run0 : Option (Grid 12) := box12112_26_gram1002_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1002_run0_eq : (box12112_26_gram1001_left.bind (run row12112Orientation.signs 1 0x6352)) = box12112_26_gram1002_run0 := by decide +kernel

private theorem box12112_26_gram1002_run : box12112_26_gram1001_left.bind (run row12112Orientation.signs 1 0x6352) = box12112_26_gram1002_run0 :=
  box12112_26_gram1002_run0_eq

def box12112_26_gram1002 : Tree 12 := .close 1 0x6352
private theorem box12112_26_gram1002_checked : box12112_26_gram1002.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1001_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1002_run (by decide +kernel)

private def box12112_26_gram1003_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1001_right.bind (run row12112Orientation.signs 7 0x8163638261828652653281322130))).map Grid.toRows)
private def box12112_26_gram1003_run0 : Option (Grid 12) := box12112_26_gram1003_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1003_run0_eq : (box12112_26_gram1001_right.bind (run row12112Orientation.signs 7 0x8163638261828652653281322130)) = box12112_26_gram1003_run0 := by decide +kernel

private theorem box12112_26_gram1003_run : box12112_26_gram1001_right.bind (run row12112Orientation.signs 7 0x8163638261828652653281322130) = box12112_26_gram1003_run0 :=
  box12112_26_gram1003_run0_eq

def box12112_26_gram1003 : Tree 12 := .close 7 0x8163638261828652653281322130
private theorem box12112_26_gram1003_checked : box12112_26_gram1003.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1001_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1003_run (by decide +kernel)

def box12112_26_gram1001 : Tree 12 := .split 2 0x65828632 2 3 (59526091532558) box12112_26_gram1002 box12112_26_gram1003
theorem box12112_26_gram1001_checked : box12112_26_gram1001.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram923_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1001_run box12112_26_gram1001_left_eq box12112_26_gram1001_right_eq box12112_26_gram1002_checked box12112_26_gram1003_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
