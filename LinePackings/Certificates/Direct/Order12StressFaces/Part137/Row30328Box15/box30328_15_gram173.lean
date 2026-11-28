module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.Bounds

/-! # Gram checks for row 30328 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_15_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram117_right.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
private def box30328_15_gram173_run0 : Option (Grid 12) := box30328_15_gram173_run0Rows.map Grid.ofRows
private theorem box30328_15_gram173_run0_eq : (box30328_15_gram117_right.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_15_gram173_run0 := by decide +kernel

private theorem box30328_15_gram173_run : box30328_15_gram117_right.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_15_gram173_run0 :=
  box30328_15_gram173_run0_eq

private def box30328_15_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram173_run0 0 0 0 5 (137347822306155) false).map Grid.toRows)
private def box30328_15_gram173_left : Option (Grid 12) := box30328_15_gram173_leftRows.map Grid.ofRows
private theorem box30328_15_gram173_left_eq : splitChild? row30328Orientation.signs box30328_15_gram173_run0 0 0 0 5 (137347822306155) false = box30328_15_gram173_left := by decide +kernel

private def box30328_15_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram173_run0 0 0 0 5 (137347822306155) true).map Grid.toRows)
private def box30328_15_gram173_right : Option (Grid 12) := box30328_15_gram173_rightRows.map Grid.ofRows
private theorem box30328_15_gram173_right_eq : splitChild? row30328Orientation.signs box30328_15_gram173_run0 0 0 0 5 (137347822306155) true = box30328_15_gram173_right := by decide +kernel

private def box30328_15_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram173_left.bind (run row30328Orientation.signs 3 0xb052a0512150))).map Grid.toRows)
private def box30328_15_gram174_run0 : Option (Grid 12) := box30328_15_gram174_run0Rows.map Grid.ofRows
private theorem box30328_15_gram174_run0_eq : (box30328_15_gram173_left.bind (run row30328Orientation.signs 3 0xb052a0512150)) = box30328_15_gram174_run0 := by decide +kernel

private theorem box30328_15_gram174_run : box30328_15_gram173_left.bind (run row30328Orientation.signs 3 0xb052a0512150) = box30328_15_gram174_run0 :=
  box30328_15_gram174_run0_eq

private def box30328_15_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram174_run0 0 0 0 7 (91084123580941) false).map Grid.toRows)
private def box30328_15_gram174_left : Option (Grid 12) := box30328_15_gram174_leftRows.map Grid.ofRows
private theorem box30328_15_gram174_left_eq : splitChild? row30328Orientation.signs box30328_15_gram174_run0 0 0 0 7 (91084123580941) false = box30328_15_gram174_left := by decide +kernel

private def box30328_15_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram174_run0 0 0 0 7 (91084123580941) true).map Grid.toRows)
private def box30328_15_gram174_right : Option (Grid 12) := box30328_15_gram174_rightRows.map Grid.ofRows
private theorem box30328_15_gram174_right_eq : splitChild? row30328Orientation.signs box30328_15_gram174_run0 0 0 0 7 (91084123580941) true = box30328_15_gram174_right := by decide +kernel

private theorem box30328_15_gram175_run : box30328_15_gram174_left.bind (run row30328Orientation.signs 0 0x0) = box30328_15_gram174_left :=
  run_from_zero row30328Orientation.signs 0 box30328_15_gram174_left

private def box30328_15_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram174_left 0 0 5 7 (-141590663774112) false).map Grid.toRows)
private def box30328_15_gram175_left : Option (Grid 12) := box30328_15_gram175_leftRows.map Grid.ofRows
private theorem box30328_15_gram175_left_eq : splitChild? row30328Orientation.signs box30328_15_gram174_left 0 0 5 7 (-141590663774112) false = box30328_15_gram175_left := by decide +kernel

private def box30328_15_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram174_left 0 0 5 7 (-141590663774112) true).map Grid.toRows)
private def box30328_15_gram175_right : Option (Grid 12) := box30328_15_gram175_rightRows.map Grid.ofRows
private theorem box30328_15_gram175_right_eq : splitChild? row30328Orientation.signs box30328_15_gram174_left 0 0 5 7 (-141590663774112) true = box30328_15_gram175_right := by decide +kernel

private def box30328_15_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram175_left.bind (run row30328Orientation.signs 9 0x70a5a075a051a120a0b7b052a0b5b2a5ba75))).map Grid.toRows)
private def box30328_15_gram176_run0 : Option (Grid 12) := box30328_15_gram176_run0Rows.map Grid.ofRows
private theorem box30328_15_gram176_run0_eq : (box30328_15_gram175_left.bind (run row30328Orientation.signs 9 0x70a5a075a051a120a0b7b052a0b5b2a5ba75)) = box30328_15_gram176_run0 := by decide +kernel

private theorem box30328_15_gram176_run : box30328_15_gram175_left.bind (run row30328Orientation.signs 9 0x70a5a075a051a120a0b7b052a0b5b2a5ba75) = box30328_15_gram176_run0 :=
  box30328_15_gram176_run0_eq

def box30328_15_gram176 : Tree 12 := .close 9 0x70a5a075a051a120a0b7b052a0b5b2a5ba75
private theorem box30328_15_gram176_checked : box30328_15_gram176.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram175_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram176_run (by decide +kernel)

private def box30328_15_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram175_right.bind (run row30328Orientation.signs 14 0x70a5a075a0727251a05172a07150712072b5a1b5a0b5b2a571a5ba75))).map Grid.toRows)
private def box30328_15_gram177_run0 : Option (Grid 12) := box30328_15_gram177_run0Rows.map Grid.ofRows
private theorem box30328_15_gram177_run0_eq : (box30328_15_gram175_right.bind (run row30328Orientation.signs 14 0x70a5a075a0727251a05172a07150712072b5a1b5a0b5b2a571a5ba75)) = box30328_15_gram177_run0 := by decide +kernel

private theorem box30328_15_gram177_run : box30328_15_gram175_right.bind (run row30328Orientation.signs 14 0x70a5a075a0727251a05172a07150712072b5a1b5a0b5b2a571a5ba75) = box30328_15_gram177_run0 :=
  box30328_15_gram177_run0_eq

def box30328_15_gram177 : Tree 12 := .close 14 0x70a5a075a0727251a05172a07150712072b5a1b5a0b5b2a571a5ba75
private theorem box30328_15_gram177_checked : box30328_15_gram177.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram175_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram177_run (by decide +kernel)

def box30328_15_gram175 : Tree 12 := .split 0 0x0 5 7 (-141590663774112) box30328_15_gram176 box30328_15_gram177
private theorem box30328_15_gram175_checked : box30328_15_gram175.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram174_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram175_run box30328_15_gram175_left_eq box30328_15_gram175_right_eq box30328_15_gram176_checked box30328_15_gram177_checked

private def box30328_15_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram174_right.bind (run row30328Orientation.signs 3 0x7120a0737230))).map Grid.toRows)
private def box30328_15_gram178_run0 : Option (Grid 12) := box30328_15_gram178_run0Rows.map Grid.ofRows
private theorem box30328_15_gram178_run0_eq : (box30328_15_gram174_right.bind (run row30328Orientation.signs 3 0x7120a0737230)) = box30328_15_gram178_run0 := by decide +kernel

private theorem box30328_15_gram178_run : box30328_15_gram174_right.bind (run row30328Orientation.signs 3 0x7120a0737230) = box30328_15_gram178_run0 :=
  box30328_15_gram178_run0_eq

private def box30328_15_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram178_run0 0 0 5 7 (-141590663774112) false).map Grid.toRows)
private def box30328_15_gram178_left : Option (Grid 12) := box30328_15_gram178_leftRows.map Grid.ofRows
private theorem box30328_15_gram178_left_eq : splitChild? row30328Orientation.signs box30328_15_gram178_run0 0 0 5 7 (-141590663774112) false = box30328_15_gram178_left := by decide +kernel

private def box30328_15_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram178_run0 0 0 5 7 (-141590663774112) true).map Grid.toRows)
private def box30328_15_gram178_right : Option (Grid 12) := box30328_15_gram178_rightRows.map Grid.ofRows
private theorem box30328_15_gram178_right_eq : splitChild? row30328Orientation.signs box30328_15_gram178_run0 0 0 5 7 (-141590663774112) true = box30328_15_gram178_right := by decide +kernel

private def box30328_15_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram178_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75))).map Grid.toRows)
private def box30328_15_gram179_run0 : Option (Grid 12) := box30328_15_gram179_run0Rows.map Grid.ofRows
private theorem box30328_15_gram179_run0_eq : (box30328_15_gram178_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75)) = box30328_15_gram179_run0 := by decide +kernel

private theorem box30328_15_gram179_run : box30328_15_gram178_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75) = box30328_15_gram179_run0 :=
  box30328_15_gram179_run0_eq

private def box30328_15_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram179_run0 0 0 0 5 (125781897624851) false).map Grid.toRows)
private def box30328_15_gram179_left : Option (Grid 12) := box30328_15_gram179_leftRows.map Grid.ofRows
private theorem box30328_15_gram179_left_eq : splitChild? row30328Orientation.signs box30328_15_gram179_run0 0 0 0 5 (125781897624851) false = box30328_15_gram179_left := by decide +kernel

private def box30328_15_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram179_run0 0 0 0 5 (125781897624851) true).map Grid.toRows)
private def box30328_15_gram179_right : Option (Grid 12) := box30328_15_gram179_rightRows.map Grid.ofRows
private theorem box30328_15_gram179_right_eq : splitChild? row30328Orientation.signs box30328_15_gram179_run0 0 0 0 5 (125781897624851) true = box30328_15_gram179_right := by decide +kernel

private def box30328_15_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram179_left.bind (run row30328Orientation.signs 18 0x50a770a5a075a072a051a1207210a0b772b571a5b052a120b210a0b7b0a7b052a0512150))).map Grid.toRows)
private def box30328_15_gram180_run0 : Option (Grid 12) := box30328_15_gram180_run0Rows.map Grid.ofRows
private theorem box30328_15_gram180_run0_eq : (box30328_15_gram179_left.bind (run row30328Orientation.signs 18 0x50a770a5a075a072a051a1207210a0b772b571a5b052a120b210a0b7b0a7b052a0512150)) = box30328_15_gram180_run0 := by decide +kernel

private theorem box30328_15_gram180_run : box30328_15_gram179_left.bind (run row30328Orientation.signs 18 0x50a770a5a075a072a051a1207210a0b772b571a5b052a120b210a0b7b0a7b052a0512150) = box30328_15_gram180_run0 :=
  box30328_15_gram180_run0_eq

def box30328_15_gram180 : Tree 12 := .close 18 0x50a770a5a075a072a051a1207210a0b772b571a5b052a120b210a0b7b0a7b052a0512150
private theorem box30328_15_gram180_checked : box30328_15_gram180.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram179_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram180_run (by decide +kernel)

private def box30328_15_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram179_right.bind (run row30328Orientation.signs 32 0x8762873282b6867587a3a85382536572a3728230651053103210a8b753b780738753617260723170b3105310721053b731b772b5b1a571a5a175b3a0a370a1207120b210a0b7b0a772b5b052b271a051a120712031207210a0b772b571a5b052a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a0512150))).map Grid.toRows)
private def box30328_15_gram181_run0 : Option (Grid 12) := box30328_15_gram181_run0Rows.map Grid.ofRows
private theorem box30328_15_gram181_run0_eq : (box30328_15_gram179_right.bind (run row30328Orientation.signs 32 0x8762873282b6867587a3a85382536572a3728230651053103210a8b753b780738753617260723170b3105310721053b731b772b5b1a571a5a175b3a0a370a1207120b210a0b7b0a772b5b052b271a051a120712031207210a0b772b571a5b052a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a0512150)) = box30328_15_gram181_run0 := by decide +kernel

private def box30328_15_gram181_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram181_run0.bind (run row30328Orientation.signs 29 0x8762873282b6867587a3a85382536572a3728230651053103210a8b753b780738753617260723170b3105310721053b731b772b5b1a571a5a175))).map Grid.toRows)
private def box30328_15_gram181_run32 : Option (Grid 12) := box30328_15_gram181_run32Rows.map Grid.ofRows
private theorem box30328_15_gram181_run32_eq : (box30328_15_gram181_run0.bind (run row30328Orientation.signs 29 0x8762873282b6867587a3a85382536572a3728230651053103210a8b753b780738753617260723170b3105310721053b731b772b5b1a571a5a175)) = box30328_15_gram181_run32 := by decide +kernel

private theorem box30328_15_gram181_run : box30328_15_gram179_right.bind (run row30328Orientation.signs 61 0x8762873282b6867587a3a85382536572a3728230651053103210a8b753b780738753617260723170b3105310721053b731b772b5b1a571a5a175b3a0a370a1207120b210a0b7b0a772b5b052b271a051a120712031207210a0b772b571a5b052a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a0512150) = box30328_15_gram181_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x8762873282b6867587a3a85382536572a3728230651053103210a8b753b780738753617260723170b3105310721053b731b772b5b1a571a5a175b3a0a370a1207120b210a0b7b0a772b5b052b271a051a120712031207210a0b772b571a5b052a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a0512150 box30328_15_gram181_run0_eq (box30328_15_gram181_run32_eq)

def box30328_15_gram181 : Tree 12 := .close 61 0x8762873282b6867587a3a85382536572a3728230651053103210a8b753b780738753617260723170b3105310721053b731b772b5b1a571a5a175b3a0a370a1207120b210a0b7b0a772b5b052b271a051a120712031207210a0b772b571a5b052a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a0512150
private theorem box30328_15_gram181_checked : box30328_15_gram181.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram179_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram181_run (by decide +kernel)

def box30328_15_gram179 : Tree 12 := .split 3 0xa1b5b2a5ba75 0 5 (125781897624851) box30328_15_gram180 box30328_15_gram181
private theorem box30328_15_gram179_checked : box30328_15_gram179.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram178_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram179_run box30328_15_gram179_left_eq box30328_15_gram179_right_eq box30328_15_gram180_checked box30328_15_gram181_checked

private def box30328_15_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram178_right.bind (run row30328Orientation.signs 15 0xb0a7b075b052a051a120b210a0b7b0a7b052a051b210a1b7b0a771a5ba75))).map Grid.toRows)
private def box30328_15_gram182_run0 : Option (Grid 12) := box30328_15_gram182_run0Rows.map Grid.ofRows
private theorem box30328_15_gram182_run0_eq : (box30328_15_gram178_right.bind (run row30328Orientation.signs 15 0xb0a7b075b052a051a120b210a0b7b0a7b052a051b210a1b7b0a771a5ba75)) = box30328_15_gram182_run0 := by decide +kernel

private theorem box30328_15_gram182_run : box30328_15_gram178_right.bind (run row30328Orientation.signs 15 0xb0a7b075b052a051a120b210a0b7b0a7b052a051b210a1b7b0a771a5ba75) = box30328_15_gram182_run0 :=
  box30328_15_gram182_run0_eq

def box30328_15_gram182 : Tree 12 := .close 15 0xb0a7b075b052a051a120b210a0b7b0a7b052a051b210a1b7b0a771a5ba75
private theorem box30328_15_gram182_checked : box30328_15_gram182.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram178_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram182_run (by decide +kernel)

def box30328_15_gram178 : Tree 12 := .split 3 0x7120a0737230 5 7 (-141590663774112) box30328_15_gram179 box30328_15_gram182
private theorem box30328_15_gram178_checked : box30328_15_gram178.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram174_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram178_run box30328_15_gram178_left_eq box30328_15_gram178_right_eq box30328_15_gram179_checked box30328_15_gram182_checked

def box30328_15_gram174 : Tree 12 := .split 3 0xb052a0512150 0 7 (91084123580941) box30328_15_gram175 box30328_15_gram178
private theorem box30328_15_gram174_checked : box30328_15_gram174.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram173_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram174_run box30328_15_gram174_left_eq box30328_15_gram174_right_eq box30328_15_gram175_checked box30328_15_gram178_checked

private def box30328_15_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram173_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_15_gram183_run0 : Option (Grid 12) := box30328_15_gram183_run0Rows.map Grid.ofRows
private theorem box30328_15_gram183_run0_eq : (box30328_15_gram173_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_15_gram183_run0 := by decide +kernel

private theorem box30328_15_gram183_run : box30328_15_gram173_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_15_gram183_run0 :=
  box30328_15_gram183_run0_eq

private def box30328_15_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram183_run0 0 0 0 7 (91084123580941) false).map Grid.toRows)
private def box30328_15_gram183_left : Option (Grid 12) := box30328_15_gram183_leftRows.map Grid.ofRows
private theorem box30328_15_gram183_left_eq : splitChild? row30328Orientation.signs box30328_15_gram183_run0 0 0 0 7 (91084123580941) false = box30328_15_gram183_left := by decide +kernel

private def box30328_15_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram183_run0 0 0 0 7 (91084123580941) true).map Grid.toRows)
private def box30328_15_gram183_right : Option (Grid 12) := box30328_15_gram183_rightRows.map Grid.ofRows
private theorem box30328_15_gram183_right_eq : splitChild? row30328Orientation.signs box30328_15_gram183_run0 0 0 0 7 (91084123580941) true = box30328_15_gram183_right := by decide +kernel

private theorem box30328_15_gram184_run : box30328_15_gram183_left.bind (run row30328Orientation.signs 0 0x0) = box30328_15_gram183_left :=
  run_from_zero row30328Orientation.signs 0 box30328_15_gram183_left

private def box30328_15_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram183_left 0 0 5 7 (-141590663774112) false).map Grid.toRows)
private def box30328_15_gram184_left : Option (Grid 12) := box30328_15_gram184_leftRows.map Grid.ofRows
private theorem box30328_15_gram184_left_eq : splitChild? row30328Orientation.signs box30328_15_gram183_left 0 0 5 7 (-141590663774112) false = box30328_15_gram184_left := by decide +kernel

private def box30328_15_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram183_left 0 0 5 7 (-141590663774112) true).map Grid.toRows)
private def box30328_15_gram184_right : Option (Grid 12) := box30328_15_gram184_rightRows.map Grid.ofRows
private theorem box30328_15_gram184_right_eq : splitChild? row30328Orientation.signs box30328_15_gram183_left 0 0 5 7 (-141590663774112) true = box30328_15_gram184_right := by decide +kernel

private def box30328_15_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram184_left.bind (run row30328Orientation.signs 32 0x8563865353828572657263725372873276b072a032a0531063b831b782b6a2b5b1a58675b275a17582a3a8738273a85387536572a3725372a0726072b071a05171b053a072a032a0ba70a270b31072b5b1a571a5a372a1723172a072b052b271b071a051a1b071b072a03270217072b571a5a172a072b052b271b071a051a1b071b072a0a0b7b0a771a5b052a051712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_15_gram185_run0 : Option (Grid 12) := box30328_15_gram185_run0Rows.map Grid.ofRows
private theorem box30328_15_gram185_run0_eq : (box30328_15_gram184_left.bind (run row30328Orientation.signs 32 0x8563865353828572657263725372873276b072a032a0531063b831b782b6a2b5b1a58675b275a17582a3a8738273a85387536572a3725372a0726072b071a05171b053a072a032a0ba70a270b31072b5b1a571a5a372a1723172a072b052b271b071a051a1b071b072a03270217072b571a5a172a072b052b271b071a051a1b071b072a0a0b7b0a771a5b052a051712072b5a1b5b2a5ba75)) = box30328_15_gram185_run0 := by decide +kernel

private def box30328_15_gram185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram185_run0.bind (run row30328Orientation.signs 32 0x8563865353828572657263725372873276b072a032a0531063b831b782b6a2b5b1a58675b275a17582a3a8738273a85387536572a3725372a0726072b071a05171b053a072a032a0ba70a270b31072b5b1a571a5a372a172))).map Grid.toRows)
private def box30328_15_gram185_run32 : Option (Grid 12) := box30328_15_gram185_run32Rows.map Grid.ofRows
private theorem box30328_15_gram185_run32_eq : (box30328_15_gram185_run0.bind (run row30328Orientation.signs 32 0x8563865353828572657263725372873276b072a032a0531063b831b782b6a2b5b1a58675b275a17582a3a8738273a85387536572a3725372a0726072b071a05171b053a072a032a0ba70a270b31072b5b1a571a5a372a172)) = box30328_15_gram185_run32 := by decide +kernel

private def box30328_15_gram185_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram185_run32.bind (run row30328Orientation.signs 12 0x8563865353828572657263725372873276b072a032a05310))).map Grid.toRows)
private def box30328_15_gram185_run64 : Option (Grid 12) := box30328_15_gram185_run64Rows.map Grid.ofRows
private theorem box30328_15_gram185_run64_eq : (box30328_15_gram185_run32.bind (run row30328Orientation.signs 12 0x8563865353828572657263725372873276b072a032a05310)) = box30328_15_gram185_run64 := by decide +kernel

private theorem box30328_15_gram185_run : box30328_15_gram184_left.bind (run row30328Orientation.signs 76 0x8563865353828572657263725372873276b072a032a0531063b831b782b6a2b5b1a58675b275a17582a3a8738273a85387536572a3725372a0726072b071a05171b053a072a032a0ba70a270b31072b5b1a571a5a372a1723172a072b052b271b071a051a1b071b072a03270217072b571a5a172a072b052b271b071a051a1b071b072a0a0b7b0a771a5b052a051712072b5a1b5b2a5ba75) = box30328_15_gram185_run64 :=
  run_from_eq row30328Orientation.signs 32 44 0x8563865353828572657263725372873276b072a032a0531063b831b782b6a2b5b1a58675b275a17582a3a8738273a85387536572a3725372a0726072b071a05171b053a072a032a0ba70a270b31072b5b1a571a5a372a1723172a072b052b271b071a051a1b071b072a03270217072b571a5a172a072b052b271b071a051a1b071b072a0a0b7b0a771a5b052a051712072b5a1b5b2a5ba75 box30328_15_gram185_run0_eq (run_from_eq row30328Orientation.signs 32 12 0x8563865353828572657263725372873276b072a032a0531063b831b782b6a2b5b1a58675b275a17582a3a8738273a85387536572a3725372a0726072b071a05171b053a072a032a0ba70a270b31072b5b1a571a5a372a172 box30328_15_gram185_run32_eq (box30328_15_gram185_run64_eq))

def box30328_15_gram185 : Tree 12 := .close 76 0x8563865353828572657263725372873276b072a032a0531063b831b782b6a2b5b1a58675b275a17582a3a8738273a85387536572a3725372a0726072b071a05171b053a072a032a0ba70a270b31072b5b1a571a5a372a1723172a072b052b271b071a051a1b071b072a03270217072b571a5a172a072b052b271b071a051a1b071b072a0a0b7b0a771a5b052a051712072b5a1b5b2a5ba75
private theorem box30328_15_gram185_checked : box30328_15_gram185.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram184_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram185_run (by decide +kernel)

private def box30328_15_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram184_right.bind (run row30328Orientation.signs 13 0xb0a7b075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_15_gram186_run0 : Option (Grid 12) := box30328_15_gram186_run0Rows.map Grid.ofRows
private theorem box30328_15_gram186_run0_eq : (box30328_15_gram184_right.bind (run row30328Orientation.signs 13 0xb0a7b075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75)) = box30328_15_gram186_run0 := by decide +kernel

private theorem box30328_15_gram186_run : box30328_15_gram184_right.bind (run row30328Orientation.signs 13 0xb0a7b075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75) = box30328_15_gram186_run0 :=
  box30328_15_gram186_run0_eq

def box30328_15_gram186 : Tree 12 := .close 13 0xb0a7b075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75
private theorem box30328_15_gram186_checked : box30328_15_gram186.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram184_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram186_run (by decide +kernel)

def box30328_15_gram184 : Tree 12 := .split 0 0x0 5 7 (-141590663774112) box30328_15_gram185 box30328_15_gram186
private theorem box30328_15_gram184_checked : box30328_15_gram184.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram183_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram184_run box30328_15_gram184_left_eq box30328_15_gram184_right_eq box30328_15_gram185_checked box30328_15_gram186_checked

private def box30328_15_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram183_right.bind (run row30328Orientation.signs 2 0xa0737230))).map Grid.toRows)
private def box30328_15_gram187_run0 : Option (Grid 12) := box30328_15_gram187_run0Rows.map Grid.ofRows
private theorem box30328_15_gram187_run0_eq : (box30328_15_gram183_right.bind (run row30328Orientation.signs 2 0xa0737230)) = box30328_15_gram187_run0 := by decide +kernel

private theorem box30328_15_gram187_run : box30328_15_gram183_right.bind (run row30328Orientation.signs 2 0xa0737230) = box30328_15_gram187_run0 :=
  box30328_15_gram187_run0_eq

private def box30328_15_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram187_run0 0 0 5 7 (-141590663774112) false).map Grid.toRows)
private def box30328_15_gram187_left : Option (Grid 12) := box30328_15_gram187_leftRows.map Grid.ofRows
private theorem box30328_15_gram187_left_eq : splitChild? row30328Orientation.signs box30328_15_gram187_run0 0 0 5 7 (-141590663774112) false = box30328_15_gram187_left := by decide +kernel

private def box30328_15_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram187_run0 0 0 5 7 (-141590663774112) true).map Grid.toRows)
private def box30328_15_gram187_right : Option (Grid 12) := box30328_15_gram187_rightRows.map Grid.ofRows
private theorem box30328_15_gram187_right_eq : splitChild? row30328Orientation.signs box30328_15_gram187_run0 0 0 5 7 (-141590663774112) true = box30328_15_gram187_right := by decide +kernel

private def box30328_15_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram187_left.bind (run row30328Orientation.signs 4 0xa8b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_15_gram188_run0 : Option (Grid 12) := box30328_15_gram188_run0Rows.map Grid.ofRows
private theorem box30328_15_gram188_run0_eq : (box30328_15_gram187_left.bind (run row30328Orientation.signs 4 0xa8b5a1b5b2a5ba75)) = box30328_15_gram188_run0 := by decide +kernel

private theorem box30328_15_gram188_run : box30328_15_gram187_left.bind (run row30328Orientation.signs 4 0xa8b5a1b5b2a5ba75) = box30328_15_gram188_run0 :=
  box30328_15_gram188_run0_eq

private def box30328_15_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram188_run0 0 0 0 5 (148913746987458) false).map Grid.toRows)
private def box30328_15_gram188_left : Option (Grid 12) := box30328_15_gram188_leftRows.map Grid.ofRows
private theorem box30328_15_gram188_left_eq : splitChild? row30328Orientation.signs box30328_15_gram188_run0 0 0 0 5 (148913746987458) false = box30328_15_gram188_left := by decide +kernel

private def box30328_15_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram188_run0 0 0 0 5 (148913746987458) true).map Grid.toRows)
private def box30328_15_gram188_right : Option (Grid 12) := box30328_15_gram188_rightRows.map Grid.ofRows
private theorem box30328_15_gram188_right_eq : splitChild? row30328Orientation.signs box30328_15_gram188_run0 0 0 0 5 (148913746987458) true = box30328_15_gram188_right := by decide +kernel

private def box30328_15_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram188_left.bind (run row30328Orientation.signs 32 0x8562853232a082b665838653a25382536572a3726372a07272a032a0865063b8867580a382738073a8538753a2536572a37272a065105310321053b7a2b56172a0726072b27172a0b3703170b310a2b5b1a5a1753172a072b271b071a05171b072a032a0b0a772b5a0b571a5a372a172b052b271a051a1b071b072a0327071203120a0b772b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_15_gram189_run0 : Option (Grid 12) := box30328_15_gram189_run0Rows.map Grid.ofRows
private theorem box30328_15_gram189_run0_eq : (box30328_15_gram188_left.bind (run row30328Orientation.signs 32 0x8562853232a082b665838653a25382536572a3726372a07272a032a0865063b8867580a382738073a8538753a2536572a37272a065105310321053b7a2b56172a0726072b27172a0b3703170b310a2b5b1a5a1753172a072b271b071a05171b072a032a0b0a772b5a0b571a5a372a172b052b271a051a1b071b072a0327071203120a0b772b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a0512150)) = box30328_15_gram189_run0 := by decide +kernel

private def box30328_15_gram189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram189_run0.bind (run row30328Orientation.signs 32 0x8562853232a082b665838653a25382536572a3726372a07272a032a0865063b8867580a382738073a8538753a2536572a37272a065105310321053b7a2b56172a0726072b27172a0b3703170b310a2b5b1a5a1753172a072b271b071a05171b072a032a0b0a772b5a0b5))).map Grid.toRows)
private def box30328_15_gram189_run32 : Option (Grid 12) := box30328_15_gram189_run32Rows.map Grid.ofRows
private theorem box30328_15_gram189_run32_eq : (box30328_15_gram189_run0.bind (run row30328Orientation.signs 32 0x8562853232a082b665838653a25382536572a3726372a07272a032a0865063b8867580a382738073a8538753a2536572a37272a065105310321053b7a2b56172a0726072b27172a0b3703170b310a2b5b1a5a1753172a072b271b071a05171b072a032a0b0a772b5a0b5)) = box30328_15_gram189_run32 := by decide +kernel

private def box30328_15_gram189_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram189_run32.bind (run row30328Orientation.signs 21 0x8562853232a082b665838653a25382536572a3726372a07272a032a0865063b8867580a382738073a853))).map Grid.toRows)
private def box30328_15_gram189_run64 : Option (Grid 12) := box30328_15_gram189_run64Rows.map Grid.ofRows
private theorem box30328_15_gram189_run64_eq : (box30328_15_gram189_run32.bind (run row30328Orientation.signs 21 0x8562853232a082b665838653a25382536572a3726372a07272a032a0865063b8867580a382738073a853)) = box30328_15_gram189_run64 := by decide +kernel

private theorem box30328_15_gram189_run : box30328_15_gram188_left.bind (run row30328Orientation.signs 85 0x8562853232a082b665838653a25382536572a3726372a07272a032a0865063b8867580a382738073a8538753a2536572a37272a065105310321053b7a2b56172a0726072b27172a0b3703170b310a2b5b1a5a1753172a072b271b071a05171b072a032a0b0a772b5a0b571a5a372a172b052b271a051a1b071b072a0327071203120a0b772b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a0512150) = box30328_15_gram189_run64 :=
  run_from_eq row30328Orientation.signs 32 53 0x8562853232a082b665838653a25382536572a3726372a07272a032a0865063b8867580a382738073a8538753a2536572a37272a065105310321053b7a2b56172a0726072b27172a0b3703170b310a2b5b1a5a1753172a072b271b071a05171b072a032a0b0a772b5a0b571a5a372a172b052b271a051a1b071b072a0327071203120a0b772b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a0512150 box30328_15_gram189_run0_eq (run_from_eq row30328Orientation.signs 32 21 0x8562853232a082b665838653a25382536572a3726372a07272a032a0865063b8867580a382738073a8538753a2536572a37272a065105310321053b7a2b56172a0726072b27172a0b3703170b310a2b5b1a5a1753172a072b271b071a05171b072a032a0b0a772b5a0b5 box30328_15_gram189_run32_eq (box30328_15_gram189_run64_eq))

def box30328_15_gram189 : Tree 12 := .close 85 0x8562853232a082b665838653a25382536572a3726372a07272a032a0865063b8867580a382738073a8538753a2536572a37272a065105310321053b7a2b56172a0726072b27172a0b3703170b310a2b5b1a5a1753172a072b271b071a05171b072a032a0b0a772b5a0b571a5a372a172b052b271a051a1b071b072a0327071203120a0b772b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a0512150
private theorem box30328_15_gram189_checked : box30328_15_gram189.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram188_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram189_run (by decide +kernel)

private def box30328_15_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram188_right.bind (run row30328Orientation.signs 32 0x768086708760865087307620652060b886738073637260728762b0528052b271b07171b072a063b882b686a0b1a5a8538253a672a372a8b7a2b582a382738073a8538753a372a17253103210a0726072b052b271a05171b0b3a072a03170a2b5b1a5a1723172a072b052b271b071a051a1b071b072a072b5a0b571a5b0a5b052b271a051a1b071b072a032a0a370712072b5a0b571a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_15_gram190_run0 : Option (Grid 12) := box30328_15_gram190_run0Rows.map Grid.ofRows
private theorem box30328_15_gram190_run0_eq : (box30328_15_gram188_right.bind (run row30328Orientation.signs 32 0x768086708760865087307620652060b886738073637260728762b0528052b271b07171b072a063b882b686a0b1a5a8538253a672a372a8b7a2b582a382738073a8538753a372a17253103210a0726072b052b271a05171b0b3a072a03170a2b5b1a5a1723172a072b052b271b071a051a1b071b072a072b5a0b571a5b0a5b052b271a051a1b071b072a032a0a370712072b5a0b571a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150)) = box30328_15_gram190_run0 := by decide +kernel

private def box30328_15_gram190_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram190_run0.bind (run row30328Orientation.signs 32 0x768086708760865087307620652060b886738073637260728762b0528052b271b07171b072a063b882b686a0b1a5a8538253a672a372a8b7a2b582a382738073a8538753a372a17253103210a0726072b052b271a05171b0b3a072a03170a2b5b1a5a1723172a072b052b271b071a051a1b071b0))).map Grid.toRows)
private def box30328_15_gram190_run32 : Option (Grid 12) := box30328_15_gram190_run32Rows.map Grid.ofRows
private theorem box30328_15_gram190_run32_eq : (box30328_15_gram190_run0.bind (run row30328Orientation.signs 32 0x768086708760865087307620652060b886738073637260728762b0528052b271b07171b072a063b882b686a0b1a5a8538253a672a372a8b7a2b582a382738073a8538753a372a17253103210a0726072b052b271a05171b0b3a072a03170a2b5b1a5a1723172a072b052b271b071a051a1b071b0)) = box30328_15_gram190_run32 := by decide +kernel

private def box30328_15_gram190_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram190_run32.bind (run row30328Orientation.signs 26 0x768086708760865087307620652060b886738073637260728762b0528052b271b07171b072a063b882b686a0b1a5a8538253a672))).map Grid.toRows)
private def box30328_15_gram190_run64 : Option (Grid 12) := box30328_15_gram190_run64Rows.map Grid.ofRows
private theorem box30328_15_gram190_run64_eq : (box30328_15_gram190_run32.bind (run row30328Orientation.signs 26 0x768086708760865087307620652060b886738073637260728762b0528052b271b07171b072a063b882b686a0b1a5a8538253a672)) = box30328_15_gram190_run64 := by decide +kernel

private theorem box30328_15_gram190_run : box30328_15_gram188_right.bind (run row30328Orientation.signs 90 0x768086708760865087307620652060b886738073637260728762b0528052b271b07171b072a063b882b686a0b1a5a8538253a672a372a8b7a2b582a382738073a8538753a372a17253103210a0726072b052b271a05171b0b3a072a03170a2b5b1a5a1723172a072b052b271b071a051a1b071b072a072b5a0b571a5b0a5b052b271a051a1b071b072a032a0a370712072b5a0b571a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150) = box30328_15_gram190_run64 :=
  run_from_eq row30328Orientation.signs 32 58 0x768086708760865087307620652060b886738073637260728762b0528052b271b07171b072a063b882b686a0b1a5a8538253a672a372a8b7a2b582a382738073a8538753a372a17253103210a0726072b052b271a05171b0b3a072a03170a2b5b1a5a1723172a072b052b271b071a051a1b071b072a072b5a0b571a5b0a5b052b271a051a1b071b072a032a0a370712072b5a0b571a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150 box30328_15_gram190_run0_eq (run_from_eq row30328Orientation.signs 32 26 0x768086708760865087307620652060b886738073637260728762b0528052b271b07171b072a063b882b686a0b1a5a8538253a672a372a8b7a2b582a382738073a8538753a372a17253103210a0726072b052b271a05171b0b3a072a03170a2b5b1a5a1723172a072b052b271b071a051a1b071b0 box30328_15_gram190_run32_eq (box30328_15_gram190_run64_eq))

def box30328_15_gram190 : Tree 12 := .close 90 0x768086708760865087307620652060b886738073637260728762b0528052b271b07171b072a063b882b686a0b1a5a8538253a672a372a8b7a2b582a382738073a8538753a372a17253103210a0726072b052b271a05171b0b3a072a03170a2b5b1a5a1723172a072b052b271b071a051a1b071b072a072b5a0b571a5b0a5b052b271a051a1b071b072a032a0a370712072b5a0b571a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150
private theorem box30328_15_gram190_checked : box30328_15_gram190.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram188_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram190_run (by decide +kernel)

def box30328_15_gram188 : Tree 12 := .split 4 0xa8b5a1b5b2a5ba75 0 5 (148913746987458) box30328_15_gram189 box30328_15_gram190
private theorem box30328_15_gram188_checked : box30328_15_gram188.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram187_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram188_run box30328_15_gram188_left_eq box30328_15_gram188_right_eq box30328_15_gram189_checked box30328_15_gram190_checked

private def box30328_15_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram187_right.bind (run row30328Orientation.signs 3 0xb3a7b0a7ba75))).map Grid.toRows)
private def box30328_15_gram191_run0 : Option (Grid 12) := box30328_15_gram191_run0Rows.map Grid.ofRows
private theorem box30328_15_gram191_run0_eq : (box30328_15_gram187_right.bind (run row30328Orientation.signs 3 0xb3a7b0a7ba75)) = box30328_15_gram191_run0 := by decide +kernel

private theorem box30328_15_gram191_run : box30328_15_gram187_right.bind (run row30328Orientation.signs 3 0xb3a7b0a7ba75) = box30328_15_gram191_run0 :=
  box30328_15_gram191_run0_eq

private def box30328_15_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram191_run0 0 0 0 5 (148913746987458) false).map Grid.toRows)
private def box30328_15_gram191_left : Option (Grid 12) := box30328_15_gram191_leftRows.map Grid.ofRows
private theorem box30328_15_gram191_left_eq : splitChild? row30328Orientation.signs box30328_15_gram191_run0 0 0 0 5 (148913746987458) false = box30328_15_gram191_left := by decide +kernel

private def box30328_15_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram191_run0 0 0 0 5 (148913746987458) true).map Grid.toRows)
private def box30328_15_gram191_right : Option (Grid 12) := box30328_15_gram191_rightRows.map Grid.ofRows
private theorem box30328_15_gram191_right_eq : splitChild? row30328Orientation.signs box30328_15_gram191_run0 0 0 0 5 (148913746987458) true = box30328_15_gram191_right := by decide +kernel

private def box30328_15_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram191_left.bind (run row30328Orientation.signs 21 0x52707250721071a570a5a075a051a120a0b772b5b052b210b0a7a051a120a0b7b052b210a0b5b0522150))).map Grid.toRows)
private def box30328_15_gram192_run0 : Option (Grid 12) := box30328_15_gram192_run0Rows.map Grid.ofRows
private theorem box30328_15_gram192_run0_eq : (box30328_15_gram191_left.bind (run row30328Orientation.signs 21 0x52707250721071a570a5a075a051a120a0b772b5b052b210b0a7a051a120a0b7b052b210a0b5b0522150)) = box30328_15_gram192_run0 := by decide +kernel

private theorem box30328_15_gram192_run : box30328_15_gram191_left.bind (run row30328Orientation.signs 21 0x52707250721071a570a5a075a051a120a0b772b5b052b210b0a7a051a120a0b7b052b210a0b5b0522150) = box30328_15_gram192_run0 :=
  box30328_15_gram192_run0_eq

def box30328_15_gram192 : Tree 12 := .close 21 0x52707250721071a570a5a075a051a120a0b772b5b052b210b0a7a051a120a0b7b052b210a0b5b0522150
private theorem box30328_15_gram192_checked : box30328_15_gram192.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram191_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram192_run (by decide +kernel)

private def box30328_15_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram191_right.bind (run row30328Orientation.signs 5 0x71a5a152b052b2512150))).map Grid.toRows)
private def box30328_15_gram193_run0 : Option (Grid 12) := box30328_15_gram193_run0Rows.map Grid.ofRows
private theorem box30328_15_gram193_run0_eq : (box30328_15_gram191_right.bind (run row30328Orientation.signs 5 0x71a5a152b052b2512150)) = box30328_15_gram193_run0 := by decide +kernel

private theorem box30328_15_gram193_run : box30328_15_gram191_right.bind (run row30328Orientation.signs 5 0x71a5a152b052b2512150) = box30328_15_gram193_run0 :=
  box30328_15_gram193_run0_eq

private def box30328_15_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram193_run0 0 0 0 7 (102650048262244) false).map Grid.toRows)
private def box30328_15_gram193_left : Option (Grid 12) := box30328_15_gram193_leftRows.map Grid.ofRows
private theorem box30328_15_gram193_left_eq : splitChild? row30328Orientation.signs box30328_15_gram193_run0 0 0 0 7 (102650048262244) false = box30328_15_gram193_left := by decide +kernel

private def box30328_15_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram193_run0 0 0 0 7 (102650048262244) true).map Grid.toRows)
private def box30328_15_gram193_right : Option (Grid 12) := box30328_15_gram193_rightRows.map Grid.ofRows
private theorem box30328_15_gram193_right_eq : splitChild? row30328Orientation.signs box30328_15_gram193_run0 0 0 0 7 (102650048262244) true = box30328_15_gram193_right := by decide +kernel

private def box30328_15_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram193_left.bind (run row30328Orientation.signs 9 0x51707150712072b571a5b210a1b7b0a77120))).map Grid.toRows)
private def box30328_15_gram194_run0 : Option (Grid 12) := box30328_15_gram194_run0Rows.map Grid.ofRows
private theorem box30328_15_gram194_run0_eq : (box30328_15_gram193_left.bind (run row30328Orientation.signs 9 0x51707150712072b571a5b210a1b7b0a77120)) = box30328_15_gram194_run0 := by decide +kernel

private theorem box30328_15_gram194_run : box30328_15_gram193_left.bind (run row30328Orientation.signs 9 0x51707150712072b571a5b210a1b7b0a77120) = box30328_15_gram194_run0 :=
  box30328_15_gram194_run0_eq

def box30328_15_gram194 : Tree 12 := .close 9 0x51707150712072b571a5b210a1b7b0a77120
private theorem box30328_15_gram194_checked : box30328_15_gram194.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram193_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram194_run (by decide +kernel)

private def box30328_15_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram193_right.bind (run row30328Orientation.signs 32 0x765353826372653282a032a0531063b8a8b7a3b7a0b782b6a2b58675b275876587b380736572b05287b072a0b37031707120b310b210a0b7b0a7a2b572b5b1a5b2753172b052b271a05172a03270a1207120a0b772b571a5a172b05272a07120b210b0a7a0b5a07380737230))).map Grid.toRows)
private def box30328_15_gram195_run0 : Option (Grid 12) := box30328_15_gram195_run0Rows.map Grid.ofRows
private theorem box30328_15_gram195_run0_eq : (box30328_15_gram193_right.bind (run row30328Orientation.signs 32 0x765353826372653282a032a0531063b8a8b7a3b7a0b782b6a2b58675b275876587b380736572b05287b072a0b37031707120b310b210a0b7b0a7a2b572b5b1a5b2753172b052b271a05172a03270a1207120a0b772b571a5a172b05272a07120b210b0a7a0b5a07380737230)) = box30328_15_gram195_run0 := by decide +kernel

private def box30328_15_gram195_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram195_run0.bind (run row30328Orientation.signs 22 0x765353826372653282a032a0531063b8a8b7a3b7a0b782b6a2b58675b275876587b380736572b05287b072a0))).map Grid.toRows)
private def box30328_15_gram195_run32 : Option (Grid 12) := box30328_15_gram195_run32Rows.map Grid.ofRows
private theorem box30328_15_gram195_run32_eq : (box30328_15_gram195_run0.bind (run row30328Orientation.signs 22 0x765353826372653282a032a0531063b8a8b7a3b7a0b782b6a2b58675b275876587b380736572b05287b072a0)) = box30328_15_gram195_run32 := by decide +kernel

private theorem box30328_15_gram195_run : box30328_15_gram193_right.bind (run row30328Orientation.signs 54 0x765353826372653282a032a0531063b8a8b7a3b7a0b782b6a2b58675b275876587b380736572b05287b072a0b37031707120b310b210a0b7b0a7a2b572b5b1a5b2753172b052b271a05172a03270a1207120a0b772b571a5a172b05272a07120b210b0a7a0b5a07380737230) = box30328_15_gram195_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x765353826372653282a032a0531063b8a8b7a3b7a0b782b6a2b58675b275876587b380736572b05287b072a0b37031707120b310b210a0b7b0a7a2b572b5b1a5b2753172b052b271a05172a03270a1207120a0b772b571a5a172b05272a07120b210b0a7a0b5a07380737230 box30328_15_gram195_run0_eq (box30328_15_gram195_run32_eq)

def box30328_15_gram195 : Tree 12 := .close 54 0x765353826372653282a032a0531063b8a8b7a3b7a0b782b6a2b58675b275876587b380736572b05287b072a0b37031707120b310b210a0b7b0a7a2b572b5b1a5b2753172b052b271a05172a03270a1207120a0b772b571a5a172b05272a07120b210b0a7a0b5a07380737230
private theorem box30328_15_gram195_checked : box30328_15_gram195.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram193_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram195_run (by decide +kernel)

def box30328_15_gram193 : Tree 12 := .split 5 0x71a5a152b052b2512150 0 7 (102650048262244) box30328_15_gram194 box30328_15_gram195
private theorem box30328_15_gram193_checked : box30328_15_gram193.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram191_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram193_run box30328_15_gram193_left_eq box30328_15_gram193_right_eq box30328_15_gram194_checked box30328_15_gram195_checked

def box30328_15_gram191 : Tree 12 := .split 3 0xb3a7b0a7ba75 0 5 (148913746987458) box30328_15_gram192 box30328_15_gram193
private theorem box30328_15_gram191_checked : box30328_15_gram191.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram187_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram191_run box30328_15_gram191_left_eq box30328_15_gram191_right_eq box30328_15_gram192_checked box30328_15_gram193_checked

def box30328_15_gram187 : Tree 12 := .split 2 0xa0737230 5 7 (-141590663774112) box30328_15_gram188 box30328_15_gram191
private theorem box30328_15_gram187_checked : box30328_15_gram187.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram183_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram187_run box30328_15_gram187_left_eq box30328_15_gram187_right_eq box30328_15_gram188_checked box30328_15_gram191_checked

def box30328_15_gram183 : Tree 12 := .split 1 0x2150 0 7 (91084123580941) box30328_15_gram184 box30328_15_gram187
private theorem box30328_15_gram183_checked : box30328_15_gram183.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram173_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram183_run box30328_15_gram183_left_eq box30328_15_gram183_right_eq box30328_15_gram184_checked box30328_15_gram187_checked

def box30328_15_gram173 : Tree 12 := .split 2 0xa1b5ba75 0 5 (137347822306155) box30328_15_gram174 box30328_15_gram183
theorem box30328_15_gram173_checked : box30328_15_gram173.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram117_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram173_run box30328_15_gram173_left_eq box30328_15_gram173_right_eq box30328_15_gram174_checked box30328_15_gram183_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
