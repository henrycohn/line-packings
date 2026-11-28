module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

/-! # Gram checks for row 12112 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_29_gram1070_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1069_left.bind (run row12112Orientation.signs 1 0xb263))).map Grid.toRows)
private def box12112_29_gram1070_run0 : Option (Grid 12) := box12112_29_gram1070_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1070_run0_eq : (box12112_29_gram1069_left.bind (run row12112Orientation.signs 1 0xb263)) = box12112_29_gram1070_run0 := by decide +kernel

private theorem box12112_29_gram1070_run : box12112_29_gram1069_left.bind (run row12112Orientation.signs 1 0xb263) = box12112_29_gram1070_run0 :=
  box12112_29_gram1070_run0_eq

private def box12112_29_gram1070_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1070_run0 0 0 3 6 (91862013179071) false).map Grid.toRows)
private def box12112_29_gram1070_left : Option (Grid 12) := box12112_29_gram1070_leftRows.map Grid.ofRows
private theorem box12112_29_gram1070_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1070_run0 0 0 3 6 (91862013179071) false = box12112_29_gram1070_left := by decide +kernel

private def box12112_29_gram1070_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1070_run0 0 0 3 6 (91862013179071) true).map Grid.toRows)
private def box12112_29_gram1070_right : Option (Grid 12) := box12112_29_gram1070_rightRows.map Grid.ofRows
private theorem box12112_29_gram1070_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1070_run0 0 0 3 6 (91862013179071) true = box12112_29_gram1070_right := by decide +kernel

private def box12112_29_gram1071_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1070_left.bind (run row12112Orientation.signs 20 0x86528632653282303276768372838632763272858265756380628632826576838652863265326032))).map Grid.toRows)
private def box12112_29_gram1071_run0 : Option (Grid 12) := box12112_29_gram1071_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1071_run0_eq : (box12112_29_gram1070_left.bind (run row12112Orientation.signs 20 0x86528632653282303276768372838632763272858265756380628632826576838652863265326032)) = box12112_29_gram1071_run0 := by decide +kernel

private theorem box12112_29_gram1071_run : box12112_29_gram1070_left.bind (run row12112Orientation.signs 20 0x86528632653282303276768372838632763272858265756380628632826576838652863265326032) = box12112_29_gram1071_run0 :=
  box12112_29_gram1071_run0_eq

def box12112_29_gram1071 : Tree 12 := .close 20 0x86528632653282303276768372838632763272858265756380628632826576838652863265326032
private theorem box12112_29_gram1071_checked : box12112_29_gram1071.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1070_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1071_run (by decide +kernel)

private def box12112_29_gram1072_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1070_right.bind (run row12112Orientation.signs 14 0x32b77283b263b372b36272857563b2637263b3877683b873b3626532))).map Grid.toRows)
private def box12112_29_gram1072_run0 : Option (Grid 12) := box12112_29_gram1072_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1072_run0_eq : (box12112_29_gram1070_right.bind (run row12112Orientation.signs 14 0x32b77283b263b372b36272857563b2637263b3877683b873b3626532)) = box12112_29_gram1072_run0 := by decide +kernel

private theorem box12112_29_gram1072_run : box12112_29_gram1070_right.bind (run row12112Orientation.signs 14 0x32b77283b263b372b36272857563b2637263b3877683b873b3626532) = box12112_29_gram1072_run0 :=
  box12112_29_gram1072_run0_eq

def box12112_29_gram1072 : Tree 12 := .close 14 0x32b77283b263b372b36272857563b2637263b3877683b873b3626532
private theorem box12112_29_gram1072_checked : box12112_29_gram1072.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1070_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1072_run (by decide +kernel)

def box12112_29_gram1070 : Tree 12 := .split 1 0xb263 3 6 (91862013179071) box12112_29_gram1071 box12112_29_gram1072
theorem box12112_29_gram1070_checked : box12112_29_gram1070.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1069_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1070_run box12112_29_gram1070_left_eq box12112_29_gram1070_right_eq box12112_29_gram1071_checked box12112_29_gram1072_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
