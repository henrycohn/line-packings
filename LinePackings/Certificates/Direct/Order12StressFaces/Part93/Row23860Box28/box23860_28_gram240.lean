module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box28.Bounds

/-! # Gram checks for row 23860 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_28_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_28_gram198_right.bind (run row23860Orientation.signs 4 0x65b2b253b251b341))).map Grid.toRows)
private def box23860_28_gram240_run0 : Option (Grid 12) := box23860_28_gram240_run0Rows.map Grid.ofRows
private theorem box23860_28_gram240_run0_eq : (box23860_28_gram198_right.bind (run row23860Orientation.signs 4 0x65b2b253b251b341)) = box23860_28_gram240_run0 := by decide +kernel

private theorem box23860_28_gram240_run : box23860_28_gram198_right.bind (run row23860Orientation.signs 4 0x65b2b253b251b341) = box23860_28_gram240_run0 :=
  box23860_28_gram240_run0_eq

private def box23860_28_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram240_run0 0 0 0 5 (168274793332565) false).map Grid.toRows)
private def box23860_28_gram240_left : Option (Grid 12) := box23860_28_gram240_leftRows.map Grid.ofRows
private theorem box23860_28_gram240_left_eq : splitChild? row23860Orientation.signs box23860_28_gram240_run0 0 0 0 5 (168274793332565) false = box23860_28_gram240_left := by decide +kernel

private def box23860_28_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram240_run0 0 0 0 5 (168274793332565) true).map Grid.toRows)
private def box23860_28_gram240_right : Option (Grid 12) := box23860_28_gram240_rightRows.map Grid.ofRows
private theorem box23860_28_gram240_right_eq : splitChild? row23860Orientation.signs box23860_28_gram240_run0 0 0 0 5 (168274793332565) true = box23860_28_gram240_right := by decide +kernel

private def box23860_28_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_28_gram240_left.bind (run row23860Orientation.signs 7 0x521021b6b2536152b35121505310))).map Grid.toRows)
private def box23860_28_gram241_run0 : Option (Grid 12) := box23860_28_gram241_run0Rows.map Grid.ofRows
private theorem box23860_28_gram241_run0_eq : (box23860_28_gram240_left.bind (run row23860Orientation.signs 7 0x521021b6b2536152b35121505310)) = box23860_28_gram241_run0 := by decide +kernel

private theorem box23860_28_gram241_run : box23860_28_gram240_left.bind (run row23860Orientation.signs 7 0x521021b6b2536152b35121505310) = box23860_28_gram241_run0 :=
  box23860_28_gram241_run0_eq

def box23860_28_gram241 : Tree 12 := .close 7 0x521021b6b2536152b35121505310
private theorem box23860_28_gram241_checked : box23860_28_gram241.checkToFrom row23860Orientation.signs (fun _ => false) box23860_28_gram240_left = true :=
  Tree.checkToFrom_close_eq box23860_28_gram241_run (by decide +kernel)

private def box23860_28_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_28_gram240_right.bind (run row23860Orientation.signs 6 0xb253215332102153b3515310))).map Grid.toRows)
private def box23860_28_gram242_run0 : Option (Grid 12) := box23860_28_gram242_run0Rows.map Grid.ofRows
private theorem box23860_28_gram242_run0_eq : (box23860_28_gram240_right.bind (run row23860Orientation.signs 6 0xb253215332102153b3515310)) = box23860_28_gram242_run0 := by decide +kernel

private theorem box23860_28_gram242_run : box23860_28_gram240_right.bind (run row23860Orientation.signs 6 0xb253215332102153b3515310) = box23860_28_gram242_run0 :=
  box23860_28_gram242_run0_eq

private def box23860_28_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram242_run0 0 0 1 11 (179449241833852) false).map Grid.toRows)
private def box23860_28_gram242_left : Option (Grid 12) := box23860_28_gram242_leftRows.map Grid.ofRows
private theorem box23860_28_gram242_left_eq : splitChild? row23860Orientation.signs box23860_28_gram242_run0 0 0 1 11 (179449241833852) false = box23860_28_gram242_left := by decide +kernel

private def box23860_28_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram242_run0 0 0 1 11 (179449241833852) true).map Grid.toRows)
private def box23860_28_gram242_right : Option (Grid 12) := box23860_28_gram242_rightRows.map Grid.ofRows
private theorem box23860_28_gram242_right_eq : splitChild? row23860Orientation.signs box23860_28_gram242_run0 0 0 1 11 (179449241833852) true = box23860_28_gram242_right := by decide +kernel

private def box23860_28_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_28_gram242_left.bind (run row23860Orientation.signs 32 0xb21021b661b5b265b25365b2b062b261b321532121b021b661b5b25365b2b062b261b0615341b32143214260321061b521b5b253215365b26042b261534142314031b32143214260321042b561b521b5b253215365b26052b261b351435140515341321021b661b565b254b143b1))).map Grid.toRows)
private def box23860_28_gram243_run0 : Option (Grid 12) := box23860_28_gram243_run0Rows.map Grid.ofRows
private theorem box23860_28_gram243_run0_eq : (box23860_28_gram242_left.bind (run row23860Orientation.signs 32 0xb21021b661b5b265b25365b2b062b261b321532121b021b661b5b25365b2b062b261b0615341b32143214260321061b521b5b253215365b26042b261534142314031b32143214260321042b561b521b5b253215365b26052b261b351435140515341321021b661b565b254b143b1)) = box23860_28_gram243_run0 := by decide +kernel

private def box23860_28_gram243_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_28_gram243_run0.bind (run row23860Orientation.signs 23 0xb21021b661b5b265b25365b2b062b261b321532121b021b661b5b25365b2b062b261b0615341b321432142603210))).map Grid.toRows)
private def box23860_28_gram243_run32 : Option (Grid 12) := box23860_28_gram243_run32Rows.map Grid.ofRows
private theorem box23860_28_gram243_run32_eq : (box23860_28_gram243_run0.bind (run row23860Orientation.signs 23 0xb21021b661b5b265b25365b2b062b261b321532121b021b661b5b25365b2b062b261b0615341b321432142603210)) = box23860_28_gram243_run32 := by decide +kernel

private theorem box23860_28_gram243_run : box23860_28_gram242_left.bind (run row23860Orientation.signs 55 0xb21021b661b5b265b25365b2b062b261b321532121b021b661b5b25365b2b062b261b0615341b32143214260321061b521b5b253215365b26042b261534142314031b32143214260321042b561b521b5b253215365b26052b261b351435140515341321021b661b565b254b143b1) = box23860_28_gram243_run32 :=
  run_from_eq row23860Orientation.signs 32 23 0xb21021b661b5b265b25365b2b062b261b321532121b021b661b5b25365b2b062b261b0615341b32143214260321061b521b5b253215365b26042b261534142314031b32143214260321042b561b521b5b253215365b26052b261b351435140515341321021b661b565b254b143b1 box23860_28_gram243_run0_eq (box23860_28_gram243_run32_eq)

def box23860_28_gram243 : Tree 12 := .close 55 0xb21021b661b5b265b25365b2b062b261b321532121b021b661b5b25365b2b062b261b0615341b32143214260321061b521b5b253215365b26042b261534142314031b32143214260321042b561b521b5b253215365b26052b261b351435140515341321021b661b565b254b143b1
private theorem box23860_28_gram243_checked : box23860_28_gram243.checkToFrom row23860Orientation.signs (fun _ => false) box23860_28_gram242_left = true :=
  Tree.checkToFrom_close_eq box23860_28_gram243_run (by decide +kernel)

private def box23860_28_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_28_gram242_right.bind (run row23860Orientation.signs 1 0xb031))).map Grid.toRows)
private def box23860_28_gram244_run0 : Option (Grid 12) := box23860_28_gram244_run0Rows.map Grid.ofRows
private theorem box23860_28_gram244_run0_eq : (box23860_28_gram242_right.bind (run row23860Orientation.signs 1 0xb031)) = box23860_28_gram244_run0 := by decide +kernel

private theorem box23860_28_gram244_run : box23860_28_gram242_right.bind (run row23860Orientation.signs 1 0xb031) = box23860_28_gram244_run0 :=
  box23860_28_gram244_run0_eq

def box23860_28_gram244 : Tree 12 := .close 1 0xb031
private theorem box23860_28_gram244_checked : box23860_28_gram244.checkToFrom row23860Orientation.signs (fun _ => false) box23860_28_gram242_right = true :=
  Tree.checkToFrom_close_eq box23860_28_gram244_run (by decide +kernel)

def box23860_28_gram242 : Tree 12 := .split 6 0xb253215332102153b3515310 1 11 (179449241833852) box23860_28_gram243 box23860_28_gram244
private theorem box23860_28_gram242_checked : box23860_28_gram242.checkToFrom row23860Orientation.signs (fun _ => false) box23860_28_gram240_right = true :=
  Tree.checkToFrom_split_eq box23860_28_gram242_run box23860_28_gram242_left_eq box23860_28_gram242_right_eq box23860_28_gram243_checked box23860_28_gram244_checked

def box23860_28_gram240 : Tree 12 := .split 4 0x65b2b253b251b341 0 5 (168274793332565) box23860_28_gram241 box23860_28_gram242
theorem box23860_28_gram240_checked : box23860_28_gram240.checkToFrom row23860Orientation.signs (fun _ => false) box23860_28_gram198_right = true :=
  Tree.checkToFrom_split_eq box23860_28_gram240_run box23860_28_gram240_left_eq box23860_28_gram240_right_eq box23860_28_gram241_checked box23860_28_gram242_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
