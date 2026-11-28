module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box13.Bounds

/-! # Gram checks for row 27768 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27768_13_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram63_right.bind (run row27768Orientation.signs 2 0x43904051))).map Grid.toRows)
private def box27768_13_gram99_run0 : Option (Grid 12) := box27768_13_gram99_run0Rows.map Grid.ofRows
private theorem box27768_13_gram99_run0_eq : (box27768_13_gram63_right.bind (run row27768Orientation.signs 2 0x43904051)) = box27768_13_gram99_run0 := by decide +kernel

private theorem box27768_13_gram99_run : box27768_13_gram63_right.bind (run row27768Orientation.signs 2 0x43904051) = box27768_13_gram99_run0 :=
  box27768_13_gram99_run0_eq

private def box27768_13_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram99_run0 0 0 1 2 (59646916331018) false).map Grid.toRows)
private def box27768_13_gram99_left : Option (Grid 12) := box27768_13_gram99_leftRows.map Grid.ofRows
private theorem box27768_13_gram99_left_eq : splitChild? row27768Orientation.signs box27768_13_gram99_run0 0 0 1 2 (59646916331018) false = box27768_13_gram99_left := by decide +kernel

private def box27768_13_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram99_run0 0 0 1 2 (59646916331018) true).map Grid.toRows)
private def box27768_13_gram99_right : Option (Grid 12) := box27768_13_gram99_rightRows.map Grid.ofRows
private theorem box27768_13_gram99_right_eq : splitChild? row27768Orientation.signs box27768_13_gram99_run0 0 0 1 2 (59646916331018) true = box27768_13_gram99_right := by decide +kernel

private theorem box27768_13_gram100_run : box27768_13_gram99_left.bind (run row27768Orientation.signs 0 0x0) = box27768_13_gram99_left :=
  run_from_zero row27768Orientation.signs 0 box27768_13_gram99_left

private def box27768_13_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram99_left 0 0 0 5 (186800457873884) false).map Grid.toRows)
private def box27768_13_gram100_left : Option (Grid 12) := box27768_13_gram100_leftRows.map Grid.ofRows
private theorem box27768_13_gram100_left_eq : splitChild? row27768Orientation.signs box27768_13_gram99_left 0 0 0 5 (186800457873884) false = box27768_13_gram100_left := by decide +kernel

private def box27768_13_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram99_left 0 0 0 5 (186800457873884) true).map Grid.toRows)
private def box27768_13_gram100_right : Option (Grid 12) := box27768_13_gram100_rightRows.map Grid.ofRows
private theorem box27768_13_gram100_right_eq : splitChild? row27768Orientation.signs box27768_13_gram99_left 0 0 0 5 (186800457873884) true = box27768_13_gram100_right := by decide +kernel

private def box27768_13_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram100_left.bind (run row27768Orientation.signs 3 0x304143505310))).map Grid.toRows)
private def box27768_13_gram101_run0 : Option (Grid 12) := box27768_13_gram101_run0Rows.map Grid.ofRows
private theorem box27768_13_gram101_run0_eq : (box27768_13_gram100_left.bind (run row27768Orientation.signs 3 0x304143505310)) = box27768_13_gram101_run0 := by decide +kernel

private theorem box27768_13_gram101_run : box27768_13_gram100_left.bind (run row27768Orientation.signs 3 0x304143505310) = box27768_13_gram101_run0 :=
  box27768_13_gram101_run0_eq

def box27768_13_gram101 : Tree 12 := .close 3 0x304143505310
private theorem box27768_13_gram101_checked : box27768_13_gram101.checkToFrom row27768Orientation.signs (fun _ => false) box27768_13_gram100_left = true :=
  Tree.checkToFrom_close_eq box27768_13_gram101_run (by decide +kernel)

private def box27768_13_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram100_right.bind (run row27768Orientation.signs 3 0x543143505310))).map Grid.toRows)
private def box27768_13_gram102_run0 : Option (Grid 12) := box27768_13_gram102_run0Rows.map Grid.ofRows
private theorem box27768_13_gram102_run0_eq : (box27768_13_gram100_right.bind (run row27768Orientation.signs 3 0x543143505310)) = box27768_13_gram102_run0 := by decide +kernel

private theorem box27768_13_gram102_run : box27768_13_gram100_right.bind (run row27768Orientation.signs 3 0x543143505310) = box27768_13_gram102_run0 :=
  box27768_13_gram102_run0_eq

def box27768_13_gram102 : Tree 12 := .close 3 0x543143505310
private theorem box27768_13_gram102_checked : box27768_13_gram102.checkToFrom row27768Orientation.signs (fun _ => false) box27768_13_gram100_right = true :=
  Tree.checkToFrom_close_eq box27768_13_gram102_run (by decide +kernel)

def box27768_13_gram100 : Tree 12 := .split 0 0x0 0 5 (186800457873884) box27768_13_gram101 box27768_13_gram102
private theorem box27768_13_gram100_checked : box27768_13_gram100.checkToFrom row27768Orientation.signs (fun _ => false) box27768_13_gram99_left = true :=
  Tree.checkToFrom_split_eq box27768_13_gram100_run box27768_13_gram100_left_eq box27768_13_gram100_right_eq box27768_13_gram101_checked box27768_13_gram102_checked

private def box27768_13_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram99_right.bind (run row27768Orientation.signs 4 0x521021a552a15210))).map Grid.toRows)
private def box27768_13_gram103_run0 : Option (Grid 12) := box27768_13_gram103_run0Rows.map Grid.ofRows
private theorem box27768_13_gram103_run0_eq : (box27768_13_gram99_right.bind (run row27768Orientation.signs 4 0x521021a552a15210)) = box27768_13_gram103_run0 := by decide +kernel

private theorem box27768_13_gram103_run : box27768_13_gram99_right.bind (run row27768Orientation.signs 4 0x521021a552a15210) = box27768_13_gram103_run0 :=
  box27768_13_gram103_run0_eq

def box27768_13_gram103 : Tree 12 := .close 4 0x521021a552a15210
private theorem box27768_13_gram103_checked : box27768_13_gram103.checkToFrom row27768Orientation.signs (fun _ => false) box27768_13_gram99_right = true :=
  Tree.checkToFrom_close_eq box27768_13_gram103_run (by decide +kernel)

def box27768_13_gram99 : Tree 12 := .split 2 0x43904051 1 2 (59646916331018) box27768_13_gram100 box27768_13_gram103
theorem box27768_13_gram99_checked : box27768_13_gram99.checkToFrom row27768Orientation.signs (fun _ => false) box27768_13_gram63_right = true :=
  Tree.checkToFrom_split_eq box27768_13_gram99_run box27768_13_gram99_left_eq box27768_13_gram99_right_eq box27768_13_gram100_checked box27768_13_gram103_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
