module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box12.Bounds

/-! # Gram checks for row 22008 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22008_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram44_right.bind (run row22008Orientation.signs 21 0x2153b7813210a1b781b72153a5b1b781537121303210a1b781b72153a7b175b1b7815371a1b871b871b5))).map Grid.toRows)
private def box22008_12_gram68_run0 : Option (Grid 12) := box22008_12_gram68_run0Rows.map Grid.ofRows
private theorem box22008_12_gram68_run0_eq : (box22008_12_gram44_right.bind (run row22008Orientation.signs 21 0x2153b7813210a1b781b72153a5b1b781537121303210a1b781b72153a7b175b1b7815371a1b871b871b5)) = box22008_12_gram68_run0 := by decide +kernel

private theorem box22008_12_gram68_run : box22008_12_gram44_right.bind (run row22008Orientation.signs 21 0x2153b7813210a1b781b72153a5b1b781537121303210a1b781b72153a7b175b1b7815371a1b871b871b5) = box22008_12_gram68_run0 :=
  box22008_12_gram68_run0_eq

private def box22008_12_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram68_run0 0 0 3 11 (-116461529334236) false).map Grid.toRows)
private def box22008_12_gram68_left : Option (Grid 12) := box22008_12_gram68_leftRows.map Grid.ofRows
private theorem box22008_12_gram68_left_eq : splitChild? row22008Orientation.signs box22008_12_gram68_run0 0 0 3 11 (-116461529334236) false = box22008_12_gram68_left := by decide +kernel

private def box22008_12_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram68_run0 0 0 3 11 (-116461529334236) true).map Grid.toRows)
private def box22008_12_gram68_right : Option (Grid 12) := box22008_12_gram68_rightRows.map Grid.ofRows
private theorem box22008_12_gram68_right_eq : splitChild? row22008Orientation.signs box22008_12_gram68_run0 0 0 3 11 (-116461529334236) true = box22008_12_gram68_right := by decide +kernel

private def box22008_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram68_left.bind (run row22008Orientation.signs 1 0xb031))).map Grid.toRows)
private def box22008_12_gram69_run0 : Option (Grid 12) := box22008_12_gram69_run0Rows.map Grid.ofRows
private theorem box22008_12_gram69_run0_eq : (box22008_12_gram68_left.bind (run row22008Orientation.signs 1 0xb031)) = box22008_12_gram69_run0 := by decide +kernel

private theorem box22008_12_gram69_run : box22008_12_gram68_left.bind (run row22008Orientation.signs 1 0xb031) = box22008_12_gram69_run0 :=
  box22008_12_gram69_run0_eq

def box22008_12_gram69 : Tree 12 := .close 1 0xb031
private theorem box22008_12_gram69_checked : box22008_12_gram69.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram68_left = true :=
  Tree.checkToFrom_close_eq box22008_12_gram69_run (by decide +kernel)

private def box22008_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram68_right.bind (run row22008Orientation.signs 32 0x10a3a043a342a142a042a132423140314321321021b521a4b273a273a25343a2321021b521a4a5b3b273a273a2535371a051321073b9a3b873b8a5b3a273215321303210))).map Grid.toRows)
private def box22008_12_gram70_run0 : Option (Grid 12) := box22008_12_gram70_run0Rows.map Grid.ofRows
private theorem box22008_12_gram70_run0_eq : (box22008_12_gram68_right.bind (run row22008Orientation.signs 32 0x10a3a043a342a142a042a132423140314321321021b521a4b273a273a25343a2321021b521a4a5b3b273a273a2535371a051321073b9a3b873b8a5b3a273215321303210)) = box22008_12_gram70_run0 := by decide +kernel

private def box22008_12_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram70_run0.bind (run row22008Orientation.signs 2 0x10a3a043))).map Grid.toRows)
private def box22008_12_gram70_run32 : Option (Grid 12) := box22008_12_gram70_run32Rows.map Grid.ofRows
private theorem box22008_12_gram70_run32_eq : (box22008_12_gram70_run0.bind (run row22008Orientation.signs 2 0x10a3a043)) = box22008_12_gram70_run32 := by decide +kernel

private theorem box22008_12_gram70_run : box22008_12_gram68_right.bind (run row22008Orientation.signs 34 0x10a3a043a342a142a042a132423140314321321021b521a4b273a273a25343a2321021b521a4a5b3b273a273a2535371a051321073b9a3b873b8a5b3a273215321303210) = box22008_12_gram70_run32 :=
  run_from_eq row22008Orientation.signs 32 2 0x10a3a043a342a142a042a132423140314321321021b521a4b273a273a25343a2321021b521a4a5b3b273a273a2535371a051321073b9a3b873b8a5b3a273215321303210 box22008_12_gram70_run0_eq (box22008_12_gram70_run32_eq)

def box22008_12_gram70 : Tree 12 := .close 34 0x10a3a043a342a142a042a132423140314321321021b521a4b273a273a25343a2321021b521a4a5b3b273a273a2535371a051321073b9a3b873b8a5b3a273215321303210
private theorem box22008_12_gram70_checked : box22008_12_gram70.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram68_right = true :=
  Tree.checkToFrom_close_eq box22008_12_gram70_run (by decide +kernel)

def box22008_12_gram68 : Tree 12 := .split 21 0x2153b7813210a1b781b72153a5b1b781537121303210a1b781b72153a7b175b1b7815371a1b871b871b5 3 11 (-116461529334236) box22008_12_gram69 box22008_12_gram70
theorem box22008_12_gram68_checked : box22008_12_gram68.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram44_right = true :=
  Tree.checkToFrom_split_eq box22008_12_gram68_run box22008_12_gram68_left_eq box22008_12_gram68_right_eq box22008_12_gram69_checked box22008_12_gram70_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
