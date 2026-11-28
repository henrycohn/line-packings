module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box15.Bounds

/-! # Gram checks for row 27679 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_15_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram534_right.bind (run row27679Orientation.signs 7 0xa174a490a0879143904373414031))).map Grid.toRows)
private def box27679_15_gram544_run0 : Option (Grid 12) := box27679_15_gram544_run0Rows.map Grid.ofRows
private theorem box27679_15_gram544_run0_eq : (box27679_15_gram534_right.bind (run row27679Orientation.signs 7 0xa174a490a0879143904373414031)) = box27679_15_gram544_run0 := by decide +kernel

private theorem box27679_15_gram544_run : box27679_15_gram534_right.bind (run row27679Orientation.signs 7 0xa174a490a0879143904373414031) = box27679_15_gram544_run0 :=
  box27679_15_gram544_run0_eq

private def box27679_15_gram544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram544_run0 0 0 1 7 (-66960527069696) false).map Grid.toRows)
private def box27679_15_gram544_left : Option (Grid 12) := box27679_15_gram544_leftRows.map Grid.ofRows
private theorem box27679_15_gram544_left_eq : splitChild? row27679Orientation.signs box27679_15_gram544_run0 0 0 1 7 (-66960527069696) false = box27679_15_gram544_left := by decide +kernel

private def box27679_15_gram544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram544_run0 0 0 1 7 (-66960527069696) true).map Grid.toRows)
private def box27679_15_gram544_right : Option (Grid 12) := box27679_15_gram544_rightRows.map Grid.ofRows
private theorem box27679_15_gram544_right_eq : splitChild? row27679Orientation.signs box27679_15_gram544_run0 0 0 1 7 (-66960527069696) true = box27679_15_gram544_right := by decide +kernel

private def box27679_15_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram544_left.bind (run row27679Orientation.signs 32 0x7691976161a5a673765375a1a37163715341a3b861a5a165a673a8715471a3716371a34161a5a165a673617375637632a471a37163715371327061a5a16575a3a673617375637632a371534170313270a397a187a8715471974173417031))).map Grid.toRows)
private def box27679_15_gram545_run0 : Option (Grid 12) := box27679_15_gram545_run0Rows.map Grid.ofRows
private theorem box27679_15_gram545_run0_eq : (box27679_15_gram544_left.bind (run row27679Orientation.signs 32 0x7691976161a5a673765375a1a37163715341a3b861a5a165a673a8715471a3716371a34161a5a165a673617375637632a471a37163715371327061a5a16575a3a673617375637632a371534170313270a397a187a8715471974173417031)) = box27679_15_gram545_run0 := by decide +kernel

private def box27679_15_gram545_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram545_run0.bind (run row27679Orientation.signs 15 0x7691976161a5a673765375a1a37163715341a3b861a5a165a673a8715471))).map Grid.toRows)
private def box27679_15_gram545_run32 : Option (Grid 12) := box27679_15_gram545_run32Rows.map Grid.ofRows
private theorem box27679_15_gram545_run32_eq : (box27679_15_gram545_run0.bind (run row27679Orientation.signs 15 0x7691976161a5a673765375a1a37163715341a3b861a5a165a673a8715471)) = box27679_15_gram545_run32 := by decide +kernel

private theorem box27679_15_gram545_run : box27679_15_gram544_left.bind (run row27679Orientation.signs 47 0x7691976161a5a673765375a1a37163715341a3b861a5a165a673a8715471a3716371a34161a5a165a673617375637632a471a37163715371327061a5a16575a3a673617375637632a371534170313270a397a187a8715471974173417031) = box27679_15_gram545_run32 :=
  run_from_eq row27679Orientation.signs 32 15 0x7691976161a5a673765375a1a37163715341a3b861a5a165a673a8715471a3716371a34161a5a165a673617375637632a471a37163715371327061a5a16575a3a673617375637632a371534170313270a397a187a8715471974173417031 box27679_15_gram545_run0_eq (box27679_15_gram545_run32_eq)

def box27679_15_gram545 : Tree 12 := .close 47 0x7691976161a5a673765375a1a37163715341a3b861a5a165a673a8715471a3716371a34161a5a165a673617375637632a471a37163715371327061a5a16575a3a673617375637632a371534170313270a397a187a8715471974173417031
private theorem box27679_15_gram545_checked : box27679_15_gram545.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram544_left = true :=
  Tree.checkToFrom_close_eq box27679_15_gram545_run (by decide +kernel)

private def box27679_15_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram544_right.bind (run row27679Orientation.signs 27 0x719661a5a6737653763275a1a37163715371327061a5a16575a3a673617375637632534170313270a397a1875471a371974173417031))).map Grid.toRows)
private def box27679_15_gram546_run0 : Option (Grid 12) := box27679_15_gram546_run0Rows.map Grid.ofRows
private theorem box27679_15_gram546_run0_eq : (box27679_15_gram544_right.bind (run row27679Orientation.signs 27 0x719661a5a6737653763275a1a37163715371327061a5a16575a3a673617375637632534170313270a397a1875471a371974173417031)) = box27679_15_gram546_run0 := by decide +kernel

private theorem box27679_15_gram546_run : box27679_15_gram544_right.bind (run row27679Orientation.signs 27 0x719661a5a6737653763275a1a37163715371327061a5a16575a3a673617375637632534170313270a397a1875471a371974173417031) = box27679_15_gram546_run0 :=
  box27679_15_gram546_run0_eq

def box27679_15_gram546 : Tree 12 := .close 27 0x719661a5a6737653763275a1a37163715371327061a5a16575a3a673617375637632534170313270a397a1875471a371974173417031
private theorem box27679_15_gram546_checked : box27679_15_gram546.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram544_right = true :=
  Tree.checkToFrom_close_eq box27679_15_gram546_run (by decide +kernel)

def box27679_15_gram544 : Tree 12 := .split 7 0xa174a490a0879143904373414031 1 7 (-66960527069696) box27679_15_gram545 box27679_15_gram546
theorem box27679_15_gram544_checked : box27679_15_gram544.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram534_right = true :=
  Tree.checkToFrom_split_eq box27679_15_gram544_run box27679_15_gram544_left_eq box27679_15_gram544_right_eq box27679_15_gram545_checked box27679_15_gram546_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
