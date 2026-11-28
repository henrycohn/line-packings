module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box09.Bounds

/-! # Gram checks for row 27773 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27773_9_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram43_right.bind (run row27773Orientation.signs 2 0x43904051))).map Grid.toRows)
private def box27773_9_gram65_run0 : Option (Grid 12) := box27773_9_gram65_run0Rows.map Grid.ofRows
private theorem box27773_9_gram65_run0_eq : (box27773_9_gram43_right.bind (run row27773Orientation.signs 2 0x43904051)) = box27773_9_gram65_run0 := by decide +kernel

private theorem box27773_9_gram65_run : box27773_9_gram43_right.bind (run row27773Orientation.signs 2 0x43904051) = box27773_9_gram65_run0 :=
  box27773_9_gram65_run0_eq

private def box27773_9_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram65_run0 0 0 1 2 (55825171224638) false).map Grid.toRows)
private def box27773_9_gram65_left : Option (Grid 12) := box27773_9_gram65_leftRows.map Grid.ofRows
private theorem box27773_9_gram65_left_eq : splitChild? row27773Orientation.signs box27773_9_gram65_run0 0 0 1 2 (55825171224638) false = box27773_9_gram65_left := by decide +kernel

private def box27773_9_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram65_run0 0 0 1 2 (55825171224638) true).map Grid.toRows)
private def box27773_9_gram65_right : Option (Grid 12) := box27773_9_gram65_rightRows.map Grid.ofRows
private theorem box27773_9_gram65_right_eq : splitChild? row27773Orientation.signs box27773_9_gram65_run0 0 0 1 2 (55825171224638) true = box27773_9_gram65_right := by decide +kernel

private theorem box27773_9_gram66_run : box27773_9_gram65_left.bind (run row27773Orientation.signs 0 0x0) = box27773_9_gram65_left :=
  run_from_zero row27773Orientation.signs 0 box27773_9_gram65_left

private def box27773_9_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram65_left 0 0 0 5 (184993823925872) false).map Grid.toRows)
private def box27773_9_gram66_left : Option (Grid 12) := box27773_9_gram66_leftRows.map Grid.ofRows
private theorem box27773_9_gram66_left_eq : splitChild? row27773Orientation.signs box27773_9_gram65_left 0 0 0 5 (184993823925872) false = box27773_9_gram66_left := by decide +kernel

private def box27773_9_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram65_left 0 0 0 5 (184993823925872) true).map Grid.toRows)
private def box27773_9_gram66_right : Option (Grid 12) := box27773_9_gram66_rightRows.map Grid.ofRows
private theorem box27773_9_gram66_right_eq : splitChild? row27773Orientation.signs box27773_9_gram65_left 0 0 0 5 (184993823925872) true = box27773_9_gram66_right := by decide +kernel

private def box27773_9_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram66_left.bind (run row27773Orientation.signs 3 0x304143505310))).map Grid.toRows)
private def box27773_9_gram67_run0 : Option (Grid 12) := box27773_9_gram67_run0Rows.map Grid.ofRows
private theorem box27773_9_gram67_run0_eq : (box27773_9_gram66_left.bind (run row27773Orientation.signs 3 0x304143505310)) = box27773_9_gram67_run0 := by decide +kernel

private theorem box27773_9_gram67_run : box27773_9_gram66_left.bind (run row27773Orientation.signs 3 0x304143505310) = box27773_9_gram67_run0 :=
  box27773_9_gram67_run0_eq

def box27773_9_gram67 : Tree 12 := .close 3 0x304143505310
private theorem box27773_9_gram67_checked : box27773_9_gram67.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram66_left = true :=
  Tree.checkToFrom_close_eq box27773_9_gram67_run (by decide +kernel)

private def box27773_9_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram66_right.bind (run row27773Orientation.signs 3 0x543143505310))).map Grid.toRows)
private def box27773_9_gram68_run0 : Option (Grid 12) := box27773_9_gram68_run0Rows.map Grid.ofRows
private theorem box27773_9_gram68_run0_eq : (box27773_9_gram66_right.bind (run row27773Orientation.signs 3 0x543143505310)) = box27773_9_gram68_run0 := by decide +kernel

private theorem box27773_9_gram68_run : box27773_9_gram66_right.bind (run row27773Orientation.signs 3 0x543143505310) = box27773_9_gram68_run0 :=
  box27773_9_gram68_run0_eq

def box27773_9_gram68 : Tree 12 := .close 3 0x543143505310
private theorem box27773_9_gram68_checked : box27773_9_gram68.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram66_right = true :=
  Tree.checkToFrom_close_eq box27773_9_gram68_run (by decide +kernel)

def box27773_9_gram66 : Tree 12 := .split 0 0x0 0 5 (184993823925872) box27773_9_gram67 box27773_9_gram68
private theorem box27773_9_gram66_checked : box27773_9_gram66.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram65_left = true :=
  Tree.checkToFrom_split_eq box27773_9_gram66_run box27773_9_gram66_left_eq box27773_9_gram66_right_eq box27773_9_gram67_checked box27773_9_gram68_checked

private def box27773_9_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram65_right.bind (run row27773Orientation.signs 5 0x30414321425152103210))).map Grid.toRows)
private def box27773_9_gram69_run0 : Option (Grid 12) := box27773_9_gram69_run0Rows.map Grid.ofRows
private theorem box27773_9_gram69_run0_eq : (box27773_9_gram65_right.bind (run row27773Orientation.signs 5 0x30414321425152103210)) = box27773_9_gram69_run0 := by decide +kernel

private theorem box27773_9_gram69_run : box27773_9_gram65_right.bind (run row27773Orientation.signs 5 0x30414321425152103210) = box27773_9_gram69_run0 :=
  box27773_9_gram69_run0_eq

def box27773_9_gram69 : Tree 12 := .close 5 0x30414321425152103210
private theorem box27773_9_gram69_checked : box27773_9_gram69.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram65_right = true :=
  Tree.checkToFrom_close_eq box27773_9_gram69_run (by decide +kernel)

def box27773_9_gram65 : Tree 12 := .split 2 0x43904051 1 2 (55825171224638) box27773_9_gram66 box27773_9_gram69
theorem box27773_9_gram65_checked : box27773_9_gram65.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram43_right = true :=
  Tree.checkToFrom_split_eq box27773_9_gram65_run box27773_9_gram65_left_eq box27773_9_gram65_right_eq box27773_9_gram66_checked box27773_9_gram69_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
