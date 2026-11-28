module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

/-! # Gram checks for row 12112 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_24_gram947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram881_right.bind (run row12112Orientation.signs 2 0x65828632))).map Grid.toRows)
private def box12112_24_gram947_run0 : Option (Grid 12) := box12112_24_gram947_run0Rows.map Grid.ofRows
private theorem box12112_24_gram947_run0_eq : (box12112_24_gram881_right.bind (run row12112Orientation.signs 2 0x65828632)) = box12112_24_gram947_run0 := by decide +kernel

private theorem box12112_24_gram947_run : box12112_24_gram881_right.bind (run row12112Orientation.signs 2 0x65828632) = box12112_24_gram947_run0 :=
  box12112_24_gram947_run0_eq

private def box12112_24_gram947_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram947_run0 0 0 2 3 (58568422174871) false).map Grid.toRows)
private def box12112_24_gram947_left : Option (Grid 12) := box12112_24_gram947_leftRows.map Grid.ofRows
private theorem box12112_24_gram947_left_eq : splitChild? row12112Orientation.signs box12112_24_gram947_run0 0 0 2 3 (58568422174871) false = box12112_24_gram947_left := by decide +kernel

private def box12112_24_gram947_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram947_run0 0 0 2 3 (58568422174871) true).map Grid.toRows)
private def box12112_24_gram947_right : Option (Grid 12) := box12112_24_gram947_rightRows.map Grid.ofRows
private theorem box12112_24_gram947_right_eq : splitChild? row12112Orientation.signs box12112_24_gram947_run0 0 0 2 3 (58568422174871) true = box12112_24_gram947_right := by decide +kernel

private def box12112_24_gram948_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram947_left.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_24_gram948_run0 : Option (Grid 12) := box12112_24_gram948_run0Rows.map Grid.ofRows
private theorem box12112_24_gram948_run0_eq : (box12112_24_gram947_left.bind (run row12112Orientation.signs 1 0x6532)) = box12112_24_gram948_run0 := by decide +kernel

private theorem box12112_24_gram948_run : box12112_24_gram947_left.bind (run row12112Orientation.signs 1 0x6532) = box12112_24_gram948_run0 :=
  box12112_24_gram948_run0_eq

def box12112_24_gram948 : Tree 12 := .close 1 0x6532
private theorem box12112_24_gram948_checked : box12112_24_gram948.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram947_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram948_run (by decide +kernel)

private def box12112_24_gram949_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram947_right.bind (run row12112Orientation.signs 7 0x8163638261828652653281322130))).map Grid.toRows)
private def box12112_24_gram949_run0 : Option (Grid 12) := box12112_24_gram949_run0Rows.map Grid.ofRows
private theorem box12112_24_gram949_run0_eq : (box12112_24_gram947_right.bind (run row12112Orientation.signs 7 0x8163638261828652653281322130)) = box12112_24_gram949_run0 := by decide +kernel

private theorem box12112_24_gram949_run : box12112_24_gram947_right.bind (run row12112Orientation.signs 7 0x8163638261828652653281322130) = box12112_24_gram949_run0 :=
  box12112_24_gram949_run0_eq

def box12112_24_gram949 : Tree 12 := .close 7 0x8163638261828652653281322130
private theorem box12112_24_gram949_checked : box12112_24_gram949.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram947_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram949_run (by decide +kernel)

def box12112_24_gram947 : Tree 12 := .split 2 0x65828632 2 3 (58568422174871) box12112_24_gram948 box12112_24_gram949
theorem box12112_24_gram947_checked : box12112_24_gram947.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram881_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram947_run box12112_24_gram947_left_eq box12112_24_gram947_right_eq box12112_24_gram948_checked box12112_24_gram949_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
