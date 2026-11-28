module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box19.Bounds

/-! # Gram checks for row 23860 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_19_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram66_right.bind (run row23860Orientation.signs 32 0x21b5b265b253215365b25021321021b5b265215365b2b253321021b5b265215365b2b265b25365b23210b265b253215365b23210b265b253215365b23210b253b351))).map Grid.toRows)
private def box23860_19_gram88_run0 : Option (Grid 12) := box23860_19_gram88_run0Rows.map Grid.ofRows
private theorem box23860_19_gram88_run0_eq : (box23860_19_gram66_right.bind (run row23860Orientation.signs 32 0x21b5b265b253215365b25021321021b5b265215365b2b253321021b5b265215365b2b265b25365b23210b265b253215365b23210b265b253215365b23210b253b351)) = box23860_19_gram88_run0 := by decide +kernel

private def box23860_19_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram88_run0.bind (run row23860Orientation.signs 1 0x21b5))).map Grid.toRows)
private def box23860_19_gram88_run32 : Option (Grid 12) := box23860_19_gram88_run32Rows.map Grid.ofRows
private theorem box23860_19_gram88_run32_eq : (box23860_19_gram88_run0.bind (run row23860Orientation.signs 1 0x21b5)) = box23860_19_gram88_run32 := by decide +kernel

private theorem box23860_19_gram88_run : box23860_19_gram66_right.bind (run row23860Orientation.signs 33 0x21b5b265b253215365b25021321021b5b265215365b2b253321021b5b265215365b2b265b25365b23210b265b253215365b23210b265b253215365b23210b253b351) = box23860_19_gram88_run32 :=
  run_from_eq row23860Orientation.signs 32 1 0x21b5b265b253215365b25021321021b5b265215365b2b253321021b5b265215365b2b265b25365b23210b265b253215365b23210b265b253215365b23210b253b351 box23860_19_gram88_run0_eq (box23860_19_gram88_run32_eq)

private def box23860_19_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram88_run32 0 0 0 5 (167019380636474) false).map Grid.toRows)
private def box23860_19_gram88_left : Option (Grid 12) := box23860_19_gram88_leftRows.map Grid.ofRows
private theorem box23860_19_gram88_left_eq : splitChild? row23860Orientation.signs box23860_19_gram88_run32 0 0 0 5 (167019380636474) false = box23860_19_gram88_left := by decide +kernel

private def box23860_19_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram88_run32 0 0 0 5 (167019380636474) true).map Grid.toRows)
private def box23860_19_gram88_right : Option (Grid 12) := box23860_19_gram88_rightRows.map Grid.ofRows
private theorem box23860_19_gram88_right_eq : splitChild? row23860Orientation.signs box23860_19_gram88_run32 0 0 0 5 (167019380636474) true = box23860_19_gram88_right := by decide +kernel

private def box23860_19_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram88_left.bind (run row23860Orientation.signs 6 0x62b5b25365b2b35153103210))).map Grid.toRows)
private def box23860_19_gram89_run0 : Option (Grid 12) := box23860_19_gram89_run0Rows.map Grid.ofRows
private theorem box23860_19_gram89_run0_eq : (box23860_19_gram88_left.bind (run row23860Orientation.signs 6 0x62b5b25365b2b35153103210)) = box23860_19_gram89_run0 := by decide +kernel

private theorem box23860_19_gram89_run : box23860_19_gram88_left.bind (run row23860Orientation.signs 6 0x62b5b25365b2b35153103210) = box23860_19_gram89_run0 :=
  box23860_19_gram89_run0_eq

def box23860_19_gram89 : Tree 12 := .close 6 0x62b5b25365b2b35153103210
private theorem box23860_19_gram89_checked : box23860_19_gram89.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_gram88_left = true :=
  Tree.checkToFrom_close_eq box23860_19_gram89_run (by decide +kernel)

private def box23860_19_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram88_right.bind (run row23860Orientation.signs 27 0x62b5b25365b2b321532121b0321021b5b265b25365b2b062b32121b5b265b253215365b232b0b260b130b253b0626052b351b0515310))).map Grid.toRows)
private def box23860_19_gram90_run0 : Option (Grid 12) := box23860_19_gram90_run0Rows.map Grid.ofRows
private theorem box23860_19_gram90_run0_eq : (box23860_19_gram88_right.bind (run row23860Orientation.signs 27 0x62b5b25365b2b321532121b0321021b5b265b25365b2b062b32121b5b265b253215365b232b0b260b130b253b0626052b351b0515310)) = box23860_19_gram90_run0 := by decide +kernel

private theorem box23860_19_gram90_run : box23860_19_gram88_right.bind (run row23860Orientation.signs 27 0x62b5b25365b2b321532121b0321021b5b265b25365b2b062b32121b5b265b253215365b232b0b260b130b253b0626052b351b0515310) = box23860_19_gram90_run0 :=
  box23860_19_gram90_run0_eq

def box23860_19_gram90 : Tree 12 := .close 27 0x62b5b25365b2b321532121b0321021b5b265b25365b2b062b32121b5b265b253215365b232b0b260b130b253b0626052b351b0515310
private theorem box23860_19_gram90_checked : box23860_19_gram90.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_gram88_right = true :=
  Tree.checkToFrom_close_eq box23860_19_gram90_run (by decide +kernel)

def box23860_19_gram88 : Tree 12 := .split 33 0x21b5b265b253215365b25021321021b5b265215365b2b253321021b5b265215365b2b265b25365b23210b265b253215365b23210b265b253215365b23210b253b351 0 5 (167019380636474) box23860_19_gram89 box23860_19_gram90
theorem box23860_19_gram88_checked : box23860_19_gram88.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_gram66_right = true :=
  Tree.checkToFrom_split_eq box23860_19_gram88_run box23860_19_gram88_left_eq box23860_19_gram88_right_eq box23860_19_gram89_checked box23860_19_gram90_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
