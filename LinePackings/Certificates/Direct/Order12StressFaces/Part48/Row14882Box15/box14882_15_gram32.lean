module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14882Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14882Box15.Bounds

/-! # Gram checks for row 14882 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box14882_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_15_gram0_right.bind (run row14882Orientation.signs 32 0x72b9b297b97292b0b297b097b387b972b02192b0213072b9b972b02192b032b02130b297b097b9729271b02132b0213072b9b297b097b9729271b02132b0213072b9b297b097b9729271b02132b02130321072b9b297b097b9729271b0212130321072b992712130321072b992b0213092b732b7b297b097b9879287b187a276b083b872))).map Grid.toRows)
private def box14882_15_gram32_run0 : Option (Grid 12) := box14882_15_gram32_run0Rows.map Grid.ofRows
private theorem box14882_15_gram32_run0_eq : (box14882_15_gram0_right.bind (run row14882Orientation.signs 32 0x72b9b297b97292b0b297b097b387b972b02192b0213072b9b972b02192b032b02130b297b097b9729271b02132b0213072b9b297b097b9729271b02132b0213072b9b297b097b9729271b02132b02130321072b9b297b097b9729271b0212130321072b992712130321072b992b0213092b732b7b297b097b9879287b187a276b083b872)) = box14882_15_gram32_run0 := by decide +kernel

private def box14882_15_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_15_gram32_run0.bind (run row14882Orientation.signs 32 0x72b9b297b97292b0b297b097b387b972b02192b0213072b9b972b02192b032b02130b297b097b9729271b02132b0213072b9b297b097b9729271b02132b0213072b9b297))).map Grid.toRows)
private def box14882_15_gram32_run32 : Option (Grid 12) := box14882_15_gram32_run32Rows.map Grid.ofRows
private theorem box14882_15_gram32_run32_eq : (box14882_15_gram32_run0.bind (run row14882Orientation.signs 32 0x72b9b297b97292b0b297b097b387b972b02192b0213072b9b972b02192b032b02130b297b097b9729271b02132b0213072b9b297b097b9729271b02132b0213072b9b297)) = box14882_15_gram32_run32 := by decide +kernel

private def box14882_15_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_15_gram32_run32.bind (run row14882Orientation.signs 2 0x72b9b297))).map Grid.toRows)
private def box14882_15_gram32_run64 : Option (Grid 12) := box14882_15_gram32_run64Rows.map Grid.ofRows
private theorem box14882_15_gram32_run64_eq : (box14882_15_gram32_run32.bind (run row14882Orientation.signs 2 0x72b9b297)) = box14882_15_gram32_run64 := by decide +kernel

private theorem box14882_15_gram32_run : box14882_15_gram0_right.bind (run row14882Orientation.signs 66 0x72b9b297b97292b0b297b097b387b972b02192b0213072b9b972b02192b032b02130b297b097b9729271b02132b0213072b9b297b097b9729271b02132b0213072b9b297b097b9729271b02132b02130321072b9b297b097b9729271b0212130321072b992712130321072b992b0213092b732b7b297b097b9879287b187a276b083b872) = box14882_15_gram32_run64 :=
  run_from_eq row14882Orientation.signs 32 34 0x72b9b297b97292b0b297b097b387b972b02192b0213072b9b972b02192b032b02130b297b097b9729271b02132b0213072b9b297b097b9729271b02132b0213072b9b297b097b9729271b02132b02130321072b9b297b097b9729271b0212130321072b992712130321072b992b0213092b732b7b297b097b9879287b187a276b083b872 box14882_15_gram32_run0_eq (run_from_eq row14882Orientation.signs 32 2 0x72b9b297b97292b0b297b097b387b972b02192b0213072b9b972b02192b032b02130b297b097b9729271b02132b0213072b9b297b097b9729271b02132b0213072b9b297 box14882_15_gram32_run32_eq (box14882_15_gram32_run64_eq))

private def box14882_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_15_gram32_run64 0 0 2 3 (86562343107851) false).map Grid.toRows)
private def box14882_15_gram32_left : Option (Grid 12) := box14882_15_gram32_leftRows.map Grid.ofRows
private theorem box14882_15_gram32_left_eq : splitChild? row14882Orientation.signs box14882_15_gram32_run64 0 0 2 3 (86562343107851) false = box14882_15_gram32_left := by decide +kernel

private def box14882_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_15_gram32_run64 0 0 2 3 (86562343107851) true).map Grid.toRows)
private def box14882_15_gram32_right : Option (Grid 12) := box14882_15_gram32_rightRows.map Grid.ofRows
private theorem box14882_15_gram32_right_eq : splitChild? row14882Orientation.signs box14882_15_gram32_run64 0 0 2 3 (86562343107851) true = box14882_15_gram32_right := by decide +kernel

private def box14882_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_15_gram32_left.bind (run row14882Orientation.signs 32 0x217661a47193a172a762643242b1a281432142b09130713072b9b297b097a1b4b1938193709343b291b290b2ba92a892b9726372b172b03242b1a28192b042b072b9b397b297b097a1b4b193819391b2ba92a892b972b172b132b03240b192b072b9b297b09792738273b972b132b0329231b0212130))).map Grid.toRows)
private def box14882_15_gram33_run0 : Option (Grid 12) := box14882_15_gram33_run0Rows.map Grid.ofRows
private theorem box14882_15_gram33_run0_eq : (box14882_15_gram32_left.bind (run row14882Orientation.signs 32 0x217661a47193a172a762643242b1a281432142b09130713072b9b297b097a1b4b1938193709343b291b290b2ba92a892b9726372b172b03242b1a28192b042b072b9b397b297b097a1b4b193819391b2ba92a892b972b172b132b03240b192b072b9b297b09792738273b972b132b0329231b0212130)) = box14882_15_gram33_run0 := by decide +kernel

private def box14882_15_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_15_gram33_run0.bind (run row14882Orientation.signs 27 0x217661a47193a172a762643242b1a281432142b09130713072b9b297b097a1b4b1938193709343b291b290b2ba92a892b9726372b172))).map Grid.toRows)
private def box14882_15_gram33_run32 : Option (Grid 12) := box14882_15_gram33_run32Rows.map Grid.ofRows
private theorem box14882_15_gram33_run32_eq : (box14882_15_gram33_run0.bind (run row14882Orientation.signs 27 0x217661a47193a172a762643242b1a281432142b09130713072b9b297b097a1b4b1938193709343b291b290b2ba92a892b9726372b172)) = box14882_15_gram33_run32 := by decide +kernel

private theorem box14882_15_gram33_run : box14882_15_gram32_left.bind (run row14882Orientation.signs 59 0x217661a47193a172a762643242b1a281432142b09130713072b9b297b097a1b4b1938193709343b291b290b2ba92a892b9726372b172b03242b1a28192b042b072b9b397b297b097a1b4b193819391b2ba92a892b972b172b132b03240b192b072b9b297b09792738273b972b132b0329231b0212130) = box14882_15_gram33_run32 :=
  run_from_eq row14882Orientation.signs 32 27 0x217661a47193a172a762643242b1a281432142b09130713072b9b297b097a1b4b1938193709343b291b290b2ba92a892b9726372b172b03242b1a28192b042b072b9b397b297b097a1b4b193819391b2ba92a892b972b172b132b03240b192b072b9b297b09792738273b972b132b0329231b0212130 box14882_15_gram33_run0_eq (box14882_15_gram33_run32_eq)

def box14882_15_gram33 : Tree 12 := .close 59 0x217661a47193a172a762643242b1a281432142b09130713072b9b297b097a1b4b1938193709343b291b290b2ba92a892b9726372b172b03242b1a28192b042b072b9b397b297b097a1b4b193819391b2ba92a892b972b172b132b03240b192b072b9b297b09792738273b972b132b0329231b0212130
private theorem box14882_15_gram33_checked : box14882_15_gram33.checkToFrom row14882Orientation.signs (fun _ => false) box14882_15_gram32_left = true :=
  Tree.checkToFrom_close_eq box14882_15_gram33_run (by decide +kernel)

private def box14882_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_15_gram32_right.bind (run row14882Orientation.signs 8 0xb32032b7b297b097b972b0327230b320))).map Grid.toRows)
private def box14882_15_gram34_run0 : Option (Grid 12) := box14882_15_gram34_run0Rows.map Grid.ofRows
private theorem box14882_15_gram34_run0_eq : (box14882_15_gram32_right.bind (run row14882Orientation.signs 8 0xb32032b7b297b097b972b0327230b320)) = box14882_15_gram34_run0 := by decide +kernel

private theorem box14882_15_gram34_run : box14882_15_gram32_right.bind (run row14882Orientation.signs 8 0xb32032b7b297b097b972b0327230b320) = box14882_15_gram34_run0 :=
  box14882_15_gram34_run0_eq

def box14882_15_gram34 : Tree 12 := .close 8 0xb32032b7b297b097b972b0327230b320
private theorem box14882_15_gram34_checked : box14882_15_gram34.checkToFrom row14882Orientation.signs (fun _ => false) box14882_15_gram32_right = true :=
  Tree.checkToFrom_close_eq box14882_15_gram34_run (by decide +kernel)

def box14882_15_gram32 : Tree 12 := .split 66 0x72b9b297b97292b0b297b097b387b972b02192b0213072b9b972b02192b032b02130b297b097b9729271b02132b0213072b9b297b097b9729271b02132b0213072b9b297b097b9729271b02132b02130321072b9b297b097b9729271b0212130321072b992712130321072b992b0213092b732b7b297b097b9879287b187a276b083b872 2 3 (86562343107851) box14882_15_gram33 box14882_15_gram34
theorem box14882_15_gram32_checked : box14882_15_gram32.checkToFrom row14882Orientation.signs (fun _ => false) box14882_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box14882_15_gram32_run box14882_15_gram32_left_eq box14882_15_gram32_right_eq box14882_15_gram33_checked box14882_15_gram34_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
