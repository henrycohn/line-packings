module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box22.Bounds

/-! # Gram checks for row 23860 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_22_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram96_right.bind (run row23860Orientation.signs 7 0x406161b565b2b25354b1b351b251))).map Grid.toRows)
private def box23860_22_gram124_run0 : Option (Grid 12) := box23860_22_gram124_run0Rows.map Grid.ofRows
private theorem box23860_22_gram124_run0_eq : (box23860_22_gram96_right.bind (run row23860Orientation.signs 7 0x406161b565b2b25354b1b351b251)) = box23860_22_gram124_run0 := by decide +kernel

private theorem box23860_22_gram124_run : box23860_22_gram96_right.bind (run row23860Orientation.signs 7 0x406161b565b2b25354b1b351b251) = box23860_22_gram124_run0 :=
  box23860_22_gram124_run0_eq

private def box23860_22_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram124_run0 0 0 0 5 (167084703040170) false).map Grid.toRows)
private def box23860_22_gram124_left : Option (Grid 12) := box23860_22_gram124_leftRows.map Grid.ofRows
private theorem box23860_22_gram124_left_eq : splitChild? row23860Orientation.signs box23860_22_gram124_run0 0 0 0 5 (167084703040170) false = box23860_22_gram124_left := by decide +kernel

private def box23860_22_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram124_run0 0 0 0 5 (167084703040170) true).map Grid.toRows)
private def box23860_22_gram124_right : Option (Grid 12) := box23860_22_gram124_rightRows.map Grid.ofRows
private theorem box23860_22_gram124_right_eq : splitChild? row23860Orientation.signs box23860_22_gram124_run0 0 0 0 5 (167084703040170) true = box23860_22_gram124_right := by decide +kernel

private def box23860_22_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram124_left.bind (run row23860Orientation.signs 11 0x10b661b5b1546054b062605240515021546064502150))).map Grid.toRows)
private def box23860_22_gram125_run0 : Option (Grid 12) := box23860_22_gram125_run0Rows.map Grid.ofRows
private theorem box23860_22_gram125_run0_eq : (box23860_22_gram124_left.bind (run row23860Orientation.signs 11 0x10b661b5b1546054b062605240515021546064502150)) = box23860_22_gram125_run0 := by decide +kernel

private theorem box23860_22_gram125_run : box23860_22_gram124_left.bind (run row23860Orientation.signs 11 0x10b661b5b1546054b062605240515021546064502150) = box23860_22_gram125_run0 :=
  box23860_22_gram125_run0_eq

def box23860_22_gram125 : Tree 12 := .close 11 0x10b661b5b1546054b062605240515021546064502150
private theorem box23860_22_gram125_checked : box23860_22_gram125.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram124_left = true :=
  Tree.checkToFrom_close_eq box23860_22_gram125_run (by decide +kernel)

private def box23860_22_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram124_right.bind (run row23860Orientation.signs 32 0x62b5b25365b2b261b321532121b0b1206120321061b521b5b265b25365b2b062b32121b5b265b25365b2b32121b0b130321021b5b26565b2b062b265b253215365b2b05132b0b130b265b25365b2b0623210b2532153b351b0515310))).map Grid.toRows)
private def box23860_22_gram126_run0 : Option (Grid 12) := box23860_22_gram126_run0Rows.map Grid.ofRows
private theorem box23860_22_gram126_run0_eq : (box23860_22_gram124_right.bind (run row23860Orientation.signs 32 0x62b5b25365b2b261b321532121b0b1206120321061b521b5b265b25365b2b062b32121b5b265b25365b2b32121b0b130321021b5b26565b2b062b265b253215365b2b05132b0b130b265b25365b2b0623210b2532153b351b0515310)) = box23860_22_gram126_run0 := by decide +kernel

private def box23860_22_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram126_run0.bind (run row23860Orientation.signs 14 0x62b5b25365b2b261b321532121b0b1206120321061b521b5b265b253))).map Grid.toRows)
private def box23860_22_gram126_run32 : Option (Grid 12) := box23860_22_gram126_run32Rows.map Grid.ofRows
private theorem box23860_22_gram126_run32_eq : (box23860_22_gram126_run0.bind (run row23860Orientation.signs 14 0x62b5b25365b2b261b321532121b0b1206120321061b521b5b265b253)) = box23860_22_gram126_run32 := by decide +kernel

private theorem box23860_22_gram126_run : box23860_22_gram124_right.bind (run row23860Orientation.signs 46 0x62b5b25365b2b261b321532121b0b1206120321061b521b5b265b25365b2b062b32121b5b265b25365b2b32121b0b130321021b5b26565b2b062b265b253215365b2b05132b0b130b265b25365b2b0623210b2532153b351b0515310) = box23860_22_gram126_run32 :=
  run_from_eq row23860Orientation.signs 32 14 0x62b5b25365b2b261b321532121b0b1206120321061b521b5b265b25365b2b062b32121b5b265b25365b2b32121b0b130321021b5b26565b2b062b265b253215365b2b05132b0b130b265b25365b2b0623210b2532153b351b0515310 box23860_22_gram126_run0_eq (box23860_22_gram126_run32_eq)

def box23860_22_gram126 : Tree 12 := .close 46 0x62b5b25365b2b261b321532121b0b1206120321061b521b5b265b25365b2b062b32121b5b265b25365b2b32121b0b130321021b5b26565b2b062b265b253215365b2b05132b0b130b265b25365b2b0623210b2532153b351b0515310
private theorem box23860_22_gram126_checked : box23860_22_gram126.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram124_right = true :=
  Tree.checkToFrom_close_eq box23860_22_gram126_run (by decide +kernel)

def box23860_22_gram124 : Tree 12 := .split 7 0x406161b565b2b25354b1b351b251 0 5 (167084703040170) box23860_22_gram125 box23860_22_gram126
theorem box23860_22_gram124_checked : box23860_22_gram124.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram96_right = true :=
  Tree.checkToFrom_split_eq box23860_22_gram124_run box23860_22_gram124_left_eq box23860_22_gram124_right_eq box23860_22_gram125_checked box23860_22_gram126_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
