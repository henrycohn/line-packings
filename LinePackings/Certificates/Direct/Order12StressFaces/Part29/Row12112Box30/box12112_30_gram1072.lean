module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

/-! # Gram checks for row 12112 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_30_gram1072_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1071_left.bind (run row12112Orientation.signs 1 0xb263))).map Grid.toRows)
private def box12112_30_gram1072_run0 : Option (Grid 12) := box12112_30_gram1072_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1072_run0_eq : (box12112_30_gram1071_left.bind (run row12112Orientation.signs 1 0xb263)) = box12112_30_gram1072_run0 := by decide +kernel

private theorem box12112_30_gram1072_run : box12112_30_gram1071_left.bind (run row12112Orientation.signs 1 0xb263) = box12112_30_gram1072_run0 :=
  box12112_30_gram1072_run0_eq

private def box12112_30_gram1072_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1072_run0 0 0 3 6 (92198149702507) false).map Grid.toRows)
private def box12112_30_gram1072_left : Option (Grid 12) := box12112_30_gram1072_leftRows.map Grid.ofRows
private theorem box12112_30_gram1072_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1072_run0 0 0 3 6 (92198149702507) false = box12112_30_gram1072_left := by decide +kernel

private def box12112_30_gram1072_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1072_run0 0 0 3 6 (92198149702507) true).map Grid.toRows)
private def box12112_30_gram1072_right : Option (Grid 12) := box12112_30_gram1072_rightRows.map Grid.ofRows
private theorem box12112_30_gram1072_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1072_run0 0 0 3 6 (92198149702507) true = box12112_30_gram1072_right := by decide +kernel

private def box12112_30_gram1073_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1072_left.bind (run row12112Orientation.signs 22 0x6382867263727632823032877683728372638062863272858265768375638632826576838652863265326032))).map Grid.toRows)
private def box12112_30_gram1073_run0 : Option (Grid 12) := box12112_30_gram1073_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1073_run0_eq : (box12112_30_gram1072_left.bind (run row12112Orientation.signs 22 0x6382867263727632823032877683728372638062863272858265768375638632826576838652863265326032)) = box12112_30_gram1073_run0 := by decide +kernel

private theorem box12112_30_gram1073_run : box12112_30_gram1072_left.bind (run row12112Orientation.signs 22 0x6382867263727632823032877683728372638062863272858265768375638632826576838652863265326032) = box12112_30_gram1073_run0 :=
  box12112_30_gram1073_run0_eq

def box12112_30_gram1073 : Tree 12 := .close 22 0x6382867263727632823032877683728372638062863272858265768375638632826576838652863265326032
private theorem box12112_30_gram1073_checked : box12112_30_gram1073.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1072_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1073_run (by decide +kernel)

private def box12112_30_gram1074_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1072_right.bind (run row12112Orientation.signs 25 0x3182817281628652863271326132213032b772838273b263b372b36272857563b2637263b362b3877683b873b263b3626532))).map Grid.toRows)
private def box12112_30_gram1074_run0 : Option (Grid 12) := box12112_30_gram1074_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1074_run0_eq : (box12112_30_gram1072_right.bind (run row12112Orientation.signs 25 0x3182817281628652863271326132213032b772838273b263b372b36272857563b2637263b362b3877683b873b263b3626532)) = box12112_30_gram1074_run0 := by decide +kernel

private theorem box12112_30_gram1074_run : box12112_30_gram1072_right.bind (run row12112Orientation.signs 25 0x3182817281628652863271326132213032b772838273b263b372b36272857563b2637263b362b3877683b873b263b3626532) = box12112_30_gram1074_run0 :=
  box12112_30_gram1074_run0_eq

def box12112_30_gram1074 : Tree 12 := .close 25 0x3182817281628652863271326132213032b772838273b263b372b36272857563b2637263b362b3877683b873b263b3626532
private theorem box12112_30_gram1074_checked : box12112_30_gram1074.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1072_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1074_run (by decide +kernel)

def box12112_30_gram1072 : Tree 12 := .split 1 0xb263 3 6 (92198149702507) box12112_30_gram1073 box12112_30_gram1074
theorem box12112_30_gram1072_checked : box12112_30_gram1072.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1071_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1072_run box12112_30_gram1072_left_eq box12112_30_gram1072_right_eq box12112_30_gram1073_checked box12112_30_gram1074_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
