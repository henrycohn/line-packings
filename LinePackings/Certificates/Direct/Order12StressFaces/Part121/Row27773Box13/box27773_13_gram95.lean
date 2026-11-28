module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box13.Bounds

/-! # Gram checks for row 27773 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27773_13_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram61_right.bind (run row27773Orientation.signs 2 0x43904051))).map Grid.toRows)
private def box27773_13_gram95_run0 : Option (Grid 12) := box27773_13_gram95_run0Rows.map Grid.ofRows
private theorem box27773_13_gram95_run0_eq : (box27773_13_gram61_right.bind (run row27773Orientation.signs 2 0x43904051)) = box27773_13_gram95_run0 := by decide +kernel

private theorem box27773_13_gram95_run : box27773_13_gram61_right.bind (run row27773Orientation.signs 2 0x43904051) = box27773_13_gram95_run0 :=
  box27773_13_gram95_run0_eq

private def box27773_13_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram95_run0 0 0 1 2 (59646916331018) false).map Grid.toRows)
private def box27773_13_gram95_left : Option (Grid 12) := box27773_13_gram95_leftRows.map Grid.ofRows
private theorem box27773_13_gram95_left_eq : splitChild? row27773Orientation.signs box27773_13_gram95_run0 0 0 1 2 (59646916331018) false = box27773_13_gram95_left := by decide +kernel

private def box27773_13_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram95_run0 0 0 1 2 (59646916331018) true).map Grid.toRows)
private def box27773_13_gram95_right : Option (Grid 12) := box27773_13_gram95_rightRows.map Grid.ofRows
private theorem box27773_13_gram95_right_eq : splitChild? row27773Orientation.signs box27773_13_gram95_run0 0 0 1 2 (59646916331018) true = box27773_13_gram95_right := by decide +kernel

private theorem box27773_13_gram96_run : box27773_13_gram95_left.bind (run row27773Orientation.signs 0 0x0) = box27773_13_gram95_left :=
  run_from_zero row27773Orientation.signs 0 box27773_13_gram95_left

private def box27773_13_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram95_left 0 0 0 5 (186800457873884) false).map Grid.toRows)
private def box27773_13_gram96_left : Option (Grid 12) := box27773_13_gram96_leftRows.map Grid.ofRows
private theorem box27773_13_gram96_left_eq : splitChild? row27773Orientation.signs box27773_13_gram95_left 0 0 0 5 (186800457873884) false = box27773_13_gram96_left := by decide +kernel

private def box27773_13_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram95_left 0 0 0 5 (186800457873884) true).map Grid.toRows)
private def box27773_13_gram96_right : Option (Grid 12) := box27773_13_gram96_rightRows.map Grid.ofRows
private theorem box27773_13_gram96_right_eq : splitChild? row27773Orientation.signs box27773_13_gram95_left 0 0 0 5 (186800457873884) true = box27773_13_gram96_right := by decide +kernel

private def box27773_13_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram96_left.bind (run row27773Orientation.signs 3 0x304143505310))).map Grid.toRows)
private def box27773_13_gram97_run0 : Option (Grid 12) := box27773_13_gram97_run0Rows.map Grid.ofRows
private theorem box27773_13_gram97_run0_eq : (box27773_13_gram96_left.bind (run row27773Orientation.signs 3 0x304143505310)) = box27773_13_gram97_run0 := by decide +kernel

private theorem box27773_13_gram97_run : box27773_13_gram96_left.bind (run row27773Orientation.signs 3 0x304143505310) = box27773_13_gram97_run0 :=
  box27773_13_gram97_run0_eq

def box27773_13_gram97 : Tree 12 := .close 3 0x304143505310
private theorem box27773_13_gram97_checked : box27773_13_gram97.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram96_left = true :=
  Tree.checkToFrom_close_eq box27773_13_gram97_run (by decide +kernel)

private def box27773_13_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram96_right.bind (run row27773Orientation.signs 3 0x543143505310))).map Grid.toRows)
private def box27773_13_gram98_run0 : Option (Grid 12) := box27773_13_gram98_run0Rows.map Grid.ofRows
private theorem box27773_13_gram98_run0_eq : (box27773_13_gram96_right.bind (run row27773Orientation.signs 3 0x543143505310)) = box27773_13_gram98_run0 := by decide +kernel

private theorem box27773_13_gram98_run : box27773_13_gram96_right.bind (run row27773Orientation.signs 3 0x543143505310) = box27773_13_gram98_run0 :=
  box27773_13_gram98_run0_eq

def box27773_13_gram98 : Tree 12 := .close 3 0x543143505310
private theorem box27773_13_gram98_checked : box27773_13_gram98.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram96_right = true :=
  Tree.checkToFrom_close_eq box27773_13_gram98_run (by decide +kernel)

def box27773_13_gram96 : Tree 12 := .split 0 0x0 0 5 (186800457873884) box27773_13_gram97 box27773_13_gram98
private theorem box27773_13_gram96_checked : box27773_13_gram96.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram95_left = true :=
  Tree.checkToFrom_split_eq box27773_13_gram96_run box27773_13_gram96_left_eq box27773_13_gram96_right_eq box27773_13_gram97_checked box27773_13_gram98_checked

private def box27773_13_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram95_right.bind (run row27773Orientation.signs 5 0x30414321425152103210))).map Grid.toRows)
private def box27773_13_gram99_run0 : Option (Grid 12) := box27773_13_gram99_run0Rows.map Grid.ofRows
private theorem box27773_13_gram99_run0_eq : (box27773_13_gram95_right.bind (run row27773Orientation.signs 5 0x30414321425152103210)) = box27773_13_gram99_run0 := by decide +kernel

private theorem box27773_13_gram99_run : box27773_13_gram95_right.bind (run row27773Orientation.signs 5 0x30414321425152103210) = box27773_13_gram99_run0 :=
  box27773_13_gram99_run0_eq

def box27773_13_gram99 : Tree 12 := .close 5 0x30414321425152103210
private theorem box27773_13_gram99_checked : box27773_13_gram99.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram95_right = true :=
  Tree.checkToFrom_close_eq box27773_13_gram99_run (by decide +kernel)

def box27773_13_gram95 : Tree 12 := .split 2 0x43904051 1 2 (59646916331018) box27773_13_gram96 box27773_13_gram99
theorem box27773_13_gram95_checked : box27773_13_gram95.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram61_right = true :=
  Tree.checkToFrom_split_eq box27773_13_gram95_run box27773_13_gram95_left_eq box27773_13_gram95_right_eq box27773_13_gram96_checked box27773_13_gram99_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
