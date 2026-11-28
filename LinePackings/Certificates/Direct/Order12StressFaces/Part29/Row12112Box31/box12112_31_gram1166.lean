module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

/-! # Gram checks for row 12112 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_31_gram1166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1165_left.bind (run row12112Orientation.signs 1 0xb263))).map Grid.toRows)
private def box12112_31_gram1166_run0 : Option (Grid 12) := box12112_31_gram1166_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1166_run0_eq : (box12112_31_gram1165_left.bind (run row12112Orientation.signs 1 0xb263)) = box12112_31_gram1166_run0 := by decide +kernel

private theorem box12112_31_gram1166_run : box12112_31_gram1165_left.bind (run row12112Orientation.signs 1 0xb263) = box12112_31_gram1166_run0 :=
  box12112_31_gram1166_run0_eq

private def box12112_31_gram1166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1166_run0 0 0 3 6 (92534961938684) false).map Grid.toRows)
private def box12112_31_gram1166_left : Option (Grid 12) := box12112_31_gram1166_leftRows.map Grid.ofRows
private theorem box12112_31_gram1166_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1166_run0 0 0 3 6 (92534961938684) false = box12112_31_gram1166_left := by decide +kernel

private def box12112_31_gram1166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1166_run0 0 0 3 6 (92534961938684) true).map Grid.toRows)
private def box12112_31_gram1166_right : Option (Grid 12) := box12112_31_gram1166_rightRows.map Grid.ofRows
private theorem box12112_31_gram1166_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1166_run0 0 0 3 6 (92534961938684) true = box12112_31_gram1166_right := by decide +kernel

private def box12112_31_gram1167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1166_left.bind (run row12112Orientation.signs 20 0x60838673637280628652863276326032328772838273726372857683756386328265768386326532))).map Grid.toRows)
private def box12112_31_gram1167_run0 : Option (Grid 12) := box12112_31_gram1167_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1167_run0_eq : (box12112_31_gram1166_left.bind (run row12112Orientation.signs 20 0x60838673637280628652863276326032328772838273726372857683756386328265768386326532)) = box12112_31_gram1167_run0 := by decide +kernel

private theorem box12112_31_gram1167_run : box12112_31_gram1166_left.bind (run row12112Orientation.signs 20 0x60838673637280628652863276326032328772838273726372857683756386328265768386326532) = box12112_31_gram1167_run0 :=
  box12112_31_gram1167_run0_eq

def box12112_31_gram1167 : Tree 12 := .close 20 0x60838673637280628652863276326032328772838273726372857683756386328265768386326532
private theorem box12112_31_gram1167_checked : box12112_31_gram1167.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1166_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1167_run (by decide +kernel)

private def box12112_31_gram1168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1166_right.bind (run row12112Orientation.signs 22 0x8073706363728062865286327032603232b77283b263b372b36272857563b2637263b3877683b873b3626532))).map Grid.toRows)
private def box12112_31_gram1168_run0 : Option (Grid 12) := box12112_31_gram1168_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1168_run0_eq : (box12112_31_gram1166_right.bind (run row12112Orientation.signs 22 0x8073706363728062865286327032603232b77283b263b372b36272857563b2637263b3877683b873b3626532)) = box12112_31_gram1168_run0 := by decide +kernel

private theorem box12112_31_gram1168_run : box12112_31_gram1166_right.bind (run row12112Orientation.signs 22 0x8073706363728062865286327032603232b77283b263b372b36272857563b2637263b3877683b873b3626532) = box12112_31_gram1168_run0 :=
  box12112_31_gram1168_run0_eq

def box12112_31_gram1168 : Tree 12 := .close 22 0x8073706363728062865286327032603232b77283b263b372b36272857563b2637263b3877683b873b3626532
private theorem box12112_31_gram1168_checked : box12112_31_gram1168.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1166_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1168_run (by decide +kernel)

def box12112_31_gram1166 : Tree 12 := .split 1 0xb263 3 6 (92534961938684) box12112_31_gram1167 box12112_31_gram1168
theorem box12112_31_gram1166_checked : box12112_31_gram1166.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1165_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1166_run box12112_31_gram1166_left_eq box12112_31_gram1166_right_eq box12112_31_gram1167_checked box12112_31_gram1168_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
