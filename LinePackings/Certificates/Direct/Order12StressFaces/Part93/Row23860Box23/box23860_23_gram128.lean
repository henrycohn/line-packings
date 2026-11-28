module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box23.Bounds

/-! # Gram checks for row 23860 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_23_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram100_right.bind (run row23860Orientation.signs 5 0x65b2b062b253b351b251))).map Grid.toRows)
private def box23860_23_gram128_run0 : Option (Grid 12) := box23860_23_gram128_run0Rows.map Grid.ofRows
private theorem box23860_23_gram128_run0_eq : (box23860_23_gram100_right.bind (run row23860Orientation.signs 5 0x65b2b062b253b351b251)) = box23860_23_gram128_run0 := by decide +kernel

private theorem box23860_23_gram128_run : box23860_23_gram100_right.bind (run row23860Orientation.signs 5 0x65b2b062b253b351b251) = box23860_23_gram128_run0 :=
  box23860_23_gram128_run0_eq

private def box23860_23_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram128_run0 0 0 0 5 (167284980761421) false).map Grid.toRows)
private def box23860_23_gram128_left : Option (Grid 12) := box23860_23_gram128_leftRows.map Grid.ofRows
private theorem box23860_23_gram128_left_eq : splitChild? row23860Orientation.signs box23860_23_gram128_run0 0 0 0 5 (167284980761421) false = box23860_23_gram128_left := by decide +kernel

private def box23860_23_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram128_run0 0 0 0 5 (167284980761421) true).map Grid.toRows)
private def box23860_23_gram128_right : Option (Grid 12) := box23860_23_gram128_rightRows.map Grid.ofRows
private theorem box23860_23_gram128_right_eq : splitChild? row23860Orientation.signs box23860_23_gram128_run0 0 0 0 5 (167284980761421) true = box23860_23_gram128_right := by decide +kernel

private def box23860_23_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram128_left.bind (run row23860Orientation.signs 6 0x521021b6b253615221505310))).map Grid.toRows)
private def box23860_23_gram129_run0 : Option (Grid 12) := box23860_23_gram129_run0Rows.map Grid.ofRows
private theorem box23860_23_gram129_run0_eq : (box23860_23_gram128_left.bind (run row23860Orientation.signs 6 0x521021b6b253615221505310)) = box23860_23_gram129_run0 := by decide +kernel

private theorem box23860_23_gram129_run : box23860_23_gram128_left.bind (run row23860Orientation.signs 6 0x521021b6b253615221505310) = box23860_23_gram129_run0 :=
  box23860_23_gram129_run0_eq

def box23860_23_gram129 : Tree 12 := .close 6 0x521021b6b253615221505310
private theorem box23860_23_gram129_checked : box23860_23_gram129.checkToFrom row23860Orientation.signs (fun _ => false) box23860_23_gram128_left = true :=
  Tree.checkToFrom_close_eq box23860_23_gram129_run (by decide +kernel)

private def box23860_23_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram128_right.bind (run row23860Orientation.signs 32 0xb21021b6b265b25365b2b0626152b321532121b0321021b5b265b25365b2b062b32121b0b130321021b5b265b25365b2b062b32121b0b130321021b5b265b25365b2b062b32121b0b130321021b5b265b25365b2b062b32132b021b0b13021b5b265b25365b2b062b05132b0b130b265b25365b2b062b05132b0b130b265b25365b2b062b05132b0b130b265b25365b2b06232b0b260b2536052b351b0515310))).map Grid.toRows)
private def box23860_23_gram130_run0 : Option (Grid 12) := box23860_23_gram130_run0Rows.map Grid.ofRows
private theorem box23860_23_gram130_run0_eq : (box23860_23_gram128_right.bind (run row23860Orientation.signs 32 0xb21021b6b265b25365b2b0626152b321532121b0321021b5b265b25365b2b062b32121b0b130321021b5b265b25365b2b062b32121b0b130321021b5b265b25365b2b062b32121b0b130321021b5b265b25365b2b062b32132b021b0b13021b5b265b25365b2b062b05132b0b130b265b25365b2b062b05132b0b130b265b25365b2b062b05132b0b130b265b25365b2b06232b0b260b2536052b351b0515310)) = box23860_23_gram130_run0 := by decide +kernel

private def box23860_23_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram130_run0.bind (run row23860Orientation.signs 32 0xb21021b6b265b25365b2b0626152b321532121b0321021b5b265b25365b2b062b32121b0b130321021b5b265b25365b2b062b32121b0b130321021b5b265b25365b2b062b32121b0b130321021b5b265b25365b2b062b32132b021b0b13021b5))).map Grid.toRows)
private def box23860_23_gram130_run32 : Option (Grid 12) := box23860_23_gram130_run32Rows.map Grid.ofRows
private theorem box23860_23_gram130_run32_eq : (box23860_23_gram130_run0.bind (run row23860Orientation.signs 32 0xb21021b6b265b25365b2b0626152b321532121b0321021b5b265b25365b2b062b32121b0b130321021b5b265b25365b2b062b32121b0b130321021b5b265b25365b2b062b32121b0b130321021b5b265b25365b2b062b32132b021b0b13021b5)) = box23860_23_gram130_run32 := by decide +kernel

private def box23860_23_gram130_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram130_run32.bind (run row23860Orientation.signs 16 0xb21021b6b265b25365b2b0626152b321532121b0321021b5b265b25365b2b062))).map Grid.toRows)
private def box23860_23_gram130_run64 : Option (Grid 12) := box23860_23_gram130_run64Rows.map Grid.ofRows
private theorem box23860_23_gram130_run64_eq : (box23860_23_gram130_run32.bind (run row23860Orientation.signs 16 0xb21021b6b265b25365b2b0626152b321532121b0321021b5b265b25365b2b062)) = box23860_23_gram130_run64 := by decide +kernel

private theorem box23860_23_gram130_run : box23860_23_gram128_right.bind (run row23860Orientation.signs 80 0xb21021b6b265b25365b2b0626152b321532121b0321021b5b265b25365b2b062b32121b0b130321021b5b265b25365b2b062b32121b0b130321021b5b265b25365b2b062b32121b0b130321021b5b265b25365b2b062b32132b021b0b13021b5b265b25365b2b062b05132b0b130b265b25365b2b062b05132b0b130b265b25365b2b062b05132b0b130b265b25365b2b06232b0b260b2536052b351b0515310) = box23860_23_gram130_run64 :=
  run_from_eq row23860Orientation.signs 32 48 0xb21021b6b265b25365b2b0626152b321532121b0321021b5b265b25365b2b062b32121b0b130321021b5b265b25365b2b062b32121b0b130321021b5b265b25365b2b062b32121b0b130321021b5b265b25365b2b062b32132b021b0b13021b5b265b25365b2b062b05132b0b130b265b25365b2b062b05132b0b130b265b25365b2b062b05132b0b130b265b25365b2b06232b0b260b2536052b351b0515310 box23860_23_gram130_run0_eq (run_from_eq row23860Orientation.signs 32 16 0xb21021b6b265b25365b2b0626152b321532121b0321021b5b265b25365b2b062b32121b0b130321021b5b265b25365b2b062b32121b0b130321021b5b265b25365b2b062b32121b0b130321021b5b265b25365b2b062b32132b021b0b13021b5 box23860_23_gram130_run32_eq (box23860_23_gram130_run64_eq))

def box23860_23_gram130 : Tree 12 := .close 80 0xb21021b6b265b25365b2b0626152b321532121b0321021b5b265b25365b2b062b32121b0b130321021b5b265b25365b2b062b32121b0b130321021b5b265b25365b2b062b32121b0b130321021b5b265b25365b2b062b32132b021b0b13021b5b265b25365b2b062b05132b0b130b265b25365b2b062b05132b0b130b265b25365b2b062b05132b0b130b265b25365b2b06232b0b260b2536052b351b0515310
private theorem box23860_23_gram130_checked : box23860_23_gram130.checkToFrom row23860Orientation.signs (fun _ => false) box23860_23_gram128_right = true :=
  Tree.checkToFrom_close_eq box23860_23_gram130_run (by decide +kernel)

def box23860_23_gram128 : Tree 12 := .split 5 0x65b2b062b253b351b251 0 5 (167284980761421) box23860_23_gram129 box23860_23_gram130
theorem box23860_23_gram128_checked : box23860_23_gram128.checkToFrom row23860Orientation.signs (fun _ => false) box23860_23_gram100_right = true :=
  Tree.checkToFrom_split_eq box23860_23_gram128_run box23860_23_gram128_left_eq box23860_23_gram128_right_eq box23860_23_gram129_checked box23860_23_gram130_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
