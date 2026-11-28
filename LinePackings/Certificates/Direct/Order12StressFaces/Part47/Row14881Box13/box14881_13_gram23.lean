module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box13.Bounds

/-! # Gram checks for row 14881 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box14881_13_gram23_run : box14881_13_gram22_left.bind (run row14881Orientation.signs 0 0x0) = box14881_13_gram22_left :=
  run_from_zero row14881Orientation.signs 0 box14881_13_gram22_left

private def box14881_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram22_left 0 0 3 11 (-113951967433842) false).map Grid.toRows)
private def box14881_13_gram23_left : Option (Grid 12) := box14881_13_gram23_leftRows.map Grid.ofRows
private theorem box14881_13_gram23_left_eq : splitChild? row14881Orientation.signs box14881_13_gram22_left 0 0 3 11 (-113951967433842) false = box14881_13_gram23_left := by decide +kernel

private def box14881_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram22_left 0 0 3 11 (-113951967433842) true).map Grid.toRows)
private def box14881_13_gram23_right : Option (Grid 12) := box14881_13_gram23_rightRows.map Grid.ofRows
private theorem box14881_13_gram23_right_eq : splitChild? row14881Orientation.signs box14881_13_gram22_left 0 0 3 11 (-113951967433842) true = box14881_13_gram23_right := by decide +kernel

private def box14881_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram23_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_13_gram24_run0 : Option (Grid 12) := box14881_13_gram24_run0Rows.map Grid.ofRows
private theorem box14881_13_gram24_run0_eq : (box14881_13_gram23_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_13_gram24_run0 := by decide +kernel

private theorem box14881_13_gram24_run : box14881_13_gram23_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_13_gram24_run0 :=
  box14881_13_gram24_run0_eq

def box14881_13_gram24 : Tree 12 := .close 1 0xb031
private theorem box14881_13_gram24_checked : box14881_13_gram24.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram23_left = true :=
  Tree.checkToFrom_close_eq box14881_13_gram24_run (by decide +kernel)

private def box14881_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram23_right.bind (run row14881Orientation.signs 5 0x91737093978353b887b3))).map Grid.toRows)
private def box14881_13_gram25_run0 : Option (Grid 12) := box14881_13_gram25_run0Rows.map Grid.ofRows
private theorem box14881_13_gram25_run0_eq : (box14881_13_gram23_right.bind (run row14881Orientation.signs 5 0x91737093978353b887b3)) = box14881_13_gram25_run0 := by decide +kernel

private theorem box14881_13_gram25_run : box14881_13_gram23_right.bind (run row14881Orientation.signs 5 0x91737093978353b887b3) = box14881_13_gram25_run0 :=
  box14881_13_gram25_run0_eq

private def box14881_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram25_run0 0 0 1 11 (115917151217521) false).map Grid.toRows)
private def box14881_13_gram25_left : Option (Grid 12) := box14881_13_gram25_leftRows.map Grid.ofRows
private theorem box14881_13_gram25_left_eq : splitChild? row14881Orientation.signs box14881_13_gram25_run0 0 0 1 11 (115917151217521) false = box14881_13_gram25_left := by decide +kernel

private def box14881_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram25_run0 0 0 1 11 (115917151217521) true).map Grid.toRows)
private def box14881_13_gram25_right : Option (Grid 12) := box14881_13_gram25_rightRows.map Grid.ofRows
private theorem box14881_13_gram25_right_eq : splitChild? row14881Orientation.signs box14881_13_gram25_run0 0 0 1 11 (115917151217521) true = box14881_13_gram25_right := by decide +kernel

private def box14881_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram25_left.bind (run row14881Orientation.signs 1 0x43b1))).map Grid.toRows)
private def box14881_13_gram26_run0 : Option (Grid 12) := box14881_13_gram26_run0Rows.map Grid.ofRows
private theorem box14881_13_gram26_run0_eq : (box14881_13_gram25_left.bind (run row14881Orientation.signs 1 0x43b1)) = box14881_13_gram26_run0 := by decide +kernel

private theorem box14881_13_gram26_run : box14881_13_gram25_left.bind (run row14881Orientation.signs 1 0x43b1) = box14881_13_gram26_run0 :=
  box14881_13_gram26_run0_eq

private def box14881_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram26_run0 0 0 3 11 (-104451165593669) false).map Grid.toRows)
private def box14881_13_gram26_left : Option (Grid 12) := box14881_13_gram26_leftRows.map Grid.ofRows
private theorem box14881_13_gram26_left_eq : splitChild? row14881Orientation.signs box14881_13_gram26_run0 0 0 3 11 (-104451165593669) false = box14881_13_gram26_left := by decide +kernel

private def box14881_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram26_run0 0 0 3 11 (-104451165593669) true).map Grid.toRows)
private def box14881_13_gram26_right : Option (Grid 12) := box14881_13_gram26_rightRows.map Grid.ofRows
private theorem box14881_13_gram26_right_eq : splitChild? row14881Orientation.signs box14881_13_gram26_run0 0 0 3 11 (-104451165593669) true = box14881_13_gram26_right := by decide +kernel

private def box14881_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram26_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_13_gram27_run0 : Option (Grid 12) := box14881_13_gram27_run0Rows.map Grid.ofRows
private theorem box14881_13_gram27_run0_eq : (box14881_13_gram26_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_13_gram27_run0 := by decide +kernel

private theorem box14881_13_gram27_run : box14881_13_gram26_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_13_gram27_run0 :=
  box14881_13_gram27_run0_eq

def box14881_13_gram27 : Tree 12 := .close 1 0xb031
private theorem box14881_13_gram27_checked : box14881_13_gram27.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram26_left = true :=
  Tree.checkToFrom_close_eq box14881_13_gram27_run (by decide +kernel)

private def box14881_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram26_right.bind (run row14881Orientation.signs 32 0x64a996b794a6967596a4b6536453653232b064a932b896b782b56375b653b253653232b06375b253659294b092b032b0b29590b3b05254b1408192b0b295519391735073b052927194802150639795b375b351b3519397838073507372b975b853b896b7928597b387b395b392b3b093b983))).map Grid.toRows)
private def box14881_13_gram28_run0 : Option (Grid 12) := box14881_13_gram28_run0Rows.map Grid.ofRows
private theorem box14881_13_gram28_run0_eq : (box14881_13_gram26_right.bind (run row14881Orientation.signs 32 0x64a996b794a6967596a4b6536453653232b064a932b896b782b56375b653b253653232b06375b253659294b092b032b0b29590b3b05254b1408192b0b295519391735073b052927194802150639795b375b351b3519397838073507372b975b853b896b7928597b387b395b392b3b093b983)) = box14881_13_gram28_run0 := by decide +kernel

private def box14881_13_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram28_run0.bind (run row14881Orientation.signs 25 0x64a996b794a6967596a4b6536453653232b064a932b896b782b56375b653b253653232b06375b253659294b092b032b0b295))).map Grid.toRows)
private def box14881_13_gram28_run32 : Option (Grid 12) := box14881_13_gram28_run32Rows.map Grid.ofRows
private theorem box14881_13_gram28_run32_eq : (box14881_13_gram28_run0.bind (run row14881Orientation.signs 25 0x64a996b794a6967596a4b6536453653232b064a932b896b782b56375b653b253653232b06375b253659294b092b032b0b295)) = box14881_13_gram28_run32 := by decide +kernel

private theorem box14881_13_gram28_run : box14881_13_gram26_right.bind (run row14881Orientation.signs 57 0x64a996b794a6967596a4b6536453653232b064a932b896b782b56375b653b253653232b06375b253659294b092b032b0b29590b3b05254b1408192b0b295519391735073b052927194802150639795b375b351b3519397838073507372b975b853b896b7928597b387b395b392b3b093b983) = box14881_13_gram28_run32 :=
  run_from_eq row14881Orientation.signs 32 25 0x64a996b794a6967596a4b6536453653232b064a932b896b782b56375b653b253653232b06375b253659294b092b032b0b29590b3b05254b1408192b0b295519391735073b052927194802150639795b375b351b3519397838073507372b975b853b896b7928597b387b395b392b3b093b983 box14881_13_gram28_run0_eq (box14881_13_gram28_run32_eq)

def box14881_13_gram28 : Tree 12 := .close 57 0x64a996b794a6967596a4b6536453653232b064a932b896b782b56375b653b253653232b06375b253659294b092b032b0b29590b3b05254b1408192b0b295519391735073b052927194802150639795b375b351b3519397838073507372b975b853b896b7928597b387b395b392b3b093b983
private theorem box14881_13_gram28_checked : box14881_13_gram28.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram26_right = true :=
  Tree.checkToFrom_close_eq box14881_13_gram28_run (by decide +kernel)

def box14881_13_gram26 : Tree 12 := .split 1 0x43b1 3 11 (-104451165593669) box14881_13_gram27 box14881_13_gram28
private theorem box14881_13_gram26_checked : box14881_13_gram26.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram25_left = true :=
  Tree.checkToFrom_split_eq box14881_13_gram26_run box14881_13_gram26_left_eq box14881_13_gram26_right_eq box14881_13_gram27_checked box14881_13_gram28_checked

private def box14881_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram25_right.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_13_gram29_run0 : Option (Grid 12) := box14881_13_gram29_run0Rows.map Grid.ofRows
private theorem box14881_13_gram29_run0_eq : (box14881_13_gram25_right.bind (run row14881Orientation.signs 1 0xb031)) = box14881_13_gram29_run0 := by decide +kernel

private theorem box14881_13_gram29_run : box14881_13_gram25_right.bind (run row14881Orientation.signs 1 0xb031) = box14881_13_gram29_run0 :=
  box14881_13_gram29_run0_eq

def box14881_13_gram29 : Tree 12 := .close 1 0xb031
private theorem box14881_13_gram29_checked : box14881_13_gram29.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram25_right = true :=
  Tree.checkToFrom_close_eq box14881_13_gram29_run (by decide +kernel)

def box14881_13_gram25 : Tree 12 := .split 5 0x91737093978353b887b3 1 11 (115917151217521) box14881_13_gram26 box14881_13_gram29
private theorem box14881_13_gram25_checked : box14881_13_gram25.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram23_right = true :=
  Tree.checkToFrom_split_eq box14881_13_gram25_run box14881_13_gram25_left_eq box14881_13_gram25_right_eq box14881_13_gram26_checked box14881_13_gram29_checked

def box14881_13_gram23 : Tree 12 := .split 0 0x0 3 11 (-113951967433842) box14881_13_gram24 box14881_13_gram25
theorem box14881_13_gram23_checked : box14881_13_gram23.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram22_left = true :=
  Tree.checkToFrom_split_eq box14881_13_gram23_run box14881_13_gram23_left_eq box14881_13_gram23_right_eq box14881_13_gram24_checked box14881_13_gram25_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
