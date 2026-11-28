module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box00.Bounds

/-! # Gram checks for row 27034 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27034_0_gram86_run : box27034_0_gram85_left.bind (run row27034Orientation.signs 0 0x0) = box27034_0_gram85_left :=
  run_from_zero row27034Orientation.signs 0 box27034_0_gram85_left

private def box27034_0_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram85_left 0 0 4 6 (-108883598559678) false).map Grid.toRows)
private def box27034_0_gram86_left : Option (Grid 12) := box27034_0_gram86_leftRows.map Grid.ofRows
private theorem box27034_0_gram86_left_eq : splitChild? row27034Orientation.signs box27034_0_gram85_left 0 0 4 6 (-108883598559678) false = box27034_0_gram86_left := by decide +kernel

private def box27034_0_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram85_left 0 0 4 6 (-108883598559678) true).map Grid.toRows)
private def box27034_0_gram86_right : Option (Grid 12) := box27034_0_gram86_rightRows.map Grid.ofRows
private theorem box27034_0_gram86_right_eq : splitChild? row27034Orientation.signs box27034_0_gram85_left 0 0 4 6 (-108883598559678) true = box27034_0_gram86_right := by decide +kernel

private def box27034_0_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram86_left.bind (run row27034Orientation.signs 1 0xb496))).map Grid.toRows)
private def box27034_0_gram87_run0 : Option (Grid 12) := box27034_0_gram87_run0Rows.map Grid.ofRows
private theorem box27034_0_gram87_run0_eq : (box27034_0_gram86_left.bind (run row27034Orientation.signs 1 0xb496)) = box27034_0_gram87_run0 := by decide +kernel

private theorem box27034_0_gram87_run : box27034_0_gram86_left.bind (run row27034Orientation.signs 1 0xb496) = box27034_0_gram87_run0 :=
  box27034_0_gram87_run0_eq

private def box27034_0_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram87_run0 0 0 0 11 (60506952112072) false).map Grid.toRows)
private def box27034_0_gram87_left : Option (Grid 12) := box27034_0_gram87_leftRows.map Grid.ofRows
private theorem box27034_0_gram87_left_eq : splitChild? row27034Orientation.signs box27034_0_gram87_run0 0 0 0 11 (60506952112072) false = box27034_0_gram87_left := by decide +kernel

private def box27034_0_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram87_run0 0 0 0 11 (60506952112072) true).map Grid.toRows)
private def box27034_0_gram87_right : Option (Grid 12) := box27034_0_gram87_rightRows.map Grid.ofRows
private theorem box27034_0_gram87_right_eq : splitChild? row27034Orientation.signs box27034_0_gram87_run0 0 0 0 11 (60506952112072) true = box27034_0_gram87_right := by decide +kernel

private def box27034_0_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram87_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_0_gram88_run0 : Option (Grid 12) := box27034_0_gram88_run0Rows.map Grid.ofRows
private theorem box27034_0_gram88_run0_eq : (box27034_0_gram87_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_0_gram88_run0 := by decide +kernel

private theorem box27034_0_gram88_run : box27034_0_gram87_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_0_gram88_run0 :=
  box27034_0_gram88_run0_eq

private def box27034_0_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram88_run0 0 0 0 6 (61246738316794) false).map Grid.toRows)
private def box27034_0_gram88_left : Option (Grid 12) := box27034_0_gram88_leftRows.map Grid.ofRows
private theorem box27034_0_gram88_left_eq : splitChild? row27034Orientation.signs box27034_0_gram88_run0 0 0 0 6 (61246738316794) false = box27034_0_gram88_left := by decide +kernel

private def box27034_0_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram88_run0 0 0 0 6 (61246738316794) true).map Grid.toRows)
private def box27034_0_gram88_right : Option (Grid 12) := box27034_0_gram88_rightRows.map Grid.ofRows
private theorem box27034_0_gram88_right_eq : splitChild? row27034Orientation.signs box27034_0_gram88_run0 0 0 0 6 (61246738316794) true = box27034_0_gram88_right := by decide +kernel

private def box27034_0_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram88_left.bind (run row27034Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box27034_0_gram89_run0 : Option (Grid 12) := box27034_0_gram89_run0Rows.map Grid.ofRows
private theorem box27034_0_gram89_run0_eq : (box27034_0_gram88_left.bind (run row27034Orientation.signs 1 0x90b6)) = box27034_0_gram89_run0 := by decide +kernel

private theorem box27034_0_gram89_run : box27034_0_gram88_left.bind (run row27034Orientation.signs 1 0x90b6) = box27034_0_gram89_run0 :=
  box27034_0_gram89_run0_eq

private def box27034_0_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram89_run0 0 0 4 6 (-156520458802562) false).map Grid.toRows)
private def box27034_0_gram89_left : Option (Grid 12) := box27034_0_gram89_leftRows.map Grid.ofRows
private theorem box27034_0_gram89_left_eq : splitChild? row27034Orientation.signs box27034_0_gram89_run0 0 0 4 6 (-156520458802562) false = box27034_0_gram89_left := by decide +kernel

private def box27034_0_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram89_run0 0 0 4 6 (-156520458802562) true).map Grid.toRows)
private def box27034_0_gram89_right : Option (Grid 12) := box27034_0_gram89_rightRows.map Grid.ofRows
private theorem box27034_0_gram89_right_eq : splitChild? row27034Orientation.signs box27034_0_gram89_run0 0 0 4 6 (-156520458802562) true = box27034_0_gram89_right := by decide +kernel

private def box27034_0_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram89_left.bind (run row27034Orientation.signs 4 0xb496b940b496b460))).map Grid.toRows)
private def box27034_0_gram90_run0 : Option (Grid 12) := box27034_0_gram90_run0Rows.map Grid.ofRows
private theorem box27034_0_gram90_run0_eq : (box27034_0_gram89_left.bind (run row27034Orientation.signs 4 0xb496b940b496b460)) = box27034_0_gram90_run0 := by decide +kernel

private theorem box27034_0_gram90_run : box27034_0_gram89_left.bind (run row27034Orientation.signs 4 0xb496b940b496b460) = box27034_0_gram90_run0 :=
  box27034_0_gram90_run0_eq

def box27034_0_gram90 : Tree 12 := .close 4 0xb496b940b496b460
private theorem box27034_0_gram90_checked : box27034_0_gram90.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram89_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram90_run (by decide +kernel)

private def box27034_0_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram89_right.bind (run row27034Orientation.signs 5 0xb64064b9b49664b0b460))).map Grid.toRows)
private def box27034_0_gram91_run0 : Option (Grid 12) := box27034_0_gram91_run0Rows.map Grid.ofRows
private theorem box27034_0_gram91_run0_eq : (box27034_0_gram89_right.bind (run row27034Orientation.signs 5 0xb64064b9b49664b0b460)) = box27034_0_gram91_run0 := by decide +kernel

private theorem box27034_0_gram91_run : box27034_0_gram89_right.bind (run row27034Orientation.signs 5 0xb64064b9b49664b0b460) = box27034_0_gram91_run0 :=
  box27034_0_gram91_run0_eq

def box27034_0_gram91 : Tree 12 := .close 5 0xb64064b9b49664b0b460
private theorem box27034_0_gram91_checked : box27034_0_gram91.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram89_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram91_run (by decide +kernel)

def box27034_0_gram89 : Tree 12 := .split 1 0x90b6 4 6 (-156520458802562) box27034_0_gram90 box27034_0_gram91
private theorem box27034_0_gram89_checked : box27034_0_gram89.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram88_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram89_run box27034_0_gram89_left_eq box27034_0_gram89_right_eq box27034_0_gram90_checked box27034_0_gram91_checked

private theorem box27034_0_gram92_run : box27034_0_gram88_right.bind (run row27034Orientation.signs 0 0x0) = box27034_0_gram88_right :=
  run_from_zero row27034Orientation.signs 0 box27034_0_gram88_right

private def box27034_0_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram88_right 0 0 4 6 (-156520458802562) false).map Grid.toRows)
private def box27034_0_gram92_left : Option (Grid 12) := box27034_0_gram92_leftRows.map Grid.ofRows
private theorem box27034_0_gram92_left_eq : splitChild? row27034Orientation.signs box27034_0_gram88_right 0 0 4 6 (-156520458802562) false = box27034_0_gram92_left := by decide +kernel

private def box27034_0_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram88_right 0 0 4 6 (-156520458802562) true).map Grid.toRows)
private def box27034_0_gram92_right : Option (Grid 12) := box27034_0_gram92_rightRows.map Grid.ofRows
private theorem box27034_0_gram92_right_eq : splitChild? row27034Orientation.signs box27034_0_gram88_right 0 0 4 6 (-156520458802562) true = box27034_0_gram92_right := by decide +kernel

private def box27034_0_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram92_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_0_gram93_run0 : Option (Grid 12) := box27034_0_gram93_run0Rows.map Grid.ofRows
private theorem box27034_0_gram93_run0_eq : (box27034_0_gram92_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_0_gram93_run0 := by decide +kernel

private theorem box27034_0_gram93_run : box27034_0_gram92_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_0_gram93_run0 :=
  box27034_0_gram93_run0_eq

private def box27034_0_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram93_run0 0 0 0 11 (36565224289843) false).map Grid.toRows)
private def box27034_0_gram93_left : Option (Grid 12) := box27034_0_gram93_leftRows.map Grid.ofRows
private theorem box27034_0_gram93_left_eq : splitChild? row27034Orientation.signs box27034_0_gram93_run0 0 0 0 11 (36565224289843) false = box27034_0_gram93_left := by decide +kernel

private def box27034_0_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram93_run0 0 0 0 11 (36565224289843) true).map Grid.toRows)
private def box27034_0_gram93_right : Option (Grid 12) := box27034_0_gram93_rightRows.map Grid.ofRows
private theorem box27034_0_gram93_right_eq : splitChild? row27034Orientation.signs box27034_0_gram93_run0 0 0 0 11 (36565224289843) true = box27034_0_gram93_right := by decide +kernel

private theorem box27034_0_gram94_run : box27034_0_gram93_left.bind (run row27034Orientation.signs 0 0x0) = box27034_0_gram93_left :=
  run_from_zero row27034Orientation.signs 0 box27034_0_gram93_left

private def box27034_0_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram93_left 0 0 0 6 (85065168438236) false).map Grid.toRows)
private def box27034_0_gram94_left : Option (Grid 12) := box27034_0_gram94_leftRows.map Grid.ofRows
private theorem box27034_0_gram94_left_eq : splitChild? row27034Orientation.signs box27034_0_gram93_left 0 0 0 6 (85065168438236) false = box27034_0_gram94_left := by decide +kernel

private def box27034_0_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram93_left 0 0 0 6 (85065168438236) true).map Grid.toRows)
private def box27034_0_gram94_right : Option (Grid 12) := box27034_0_gram94_rightRows.map Grid.ofRows
private theorem box27034_0_gram94_right_eq : splitChild? row27034Orientation.signs box27034_0_gram93_left 0 0 0 6 (85065168438236) true = box27034_0_gram94_right := by decide +kernel

private def box27034_0_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram94_left.bind (run row27034Orientation.signs 10 0xb094b964906292b690b6b496b96464b0b460b260))).map Grid.toRows)
private def box27034_0_gram95_run0 : Option (Grid 12) := box27034_0_gram95_run0Rows.map Grid.ofRows
private theorem box27034_0_gram95_run0_eq : (box27034_0_gram94_left.bind (run row27034Orientation.signs 10 0xb094b964906292b690b6b496b96464b0b460b260)) = box27034_0_gram95_run0 := by decide +kernel

private theorem box27034_0_gram95_run : box27034_0_gram94_left.bind (run row27034Orientation.signs 10 0xb094b964906292b690b6b496b96464b0b460b260) = box27034_0_gram95_run0 :=
  box27034_0_gram95_run0_eq

def box27034_0_gram95 : Tree 12 := .close 10 0xb094b964906292b690b6b496b96464b0b460b260
private theorem box27034_0_gram95_checked : box27034_0_gram95.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram94_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram95_run (by decide +kernel)

private def box27034_0_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram94_right.bind (run row27034Orientation.signs 2 0xb460b260))).map Grid.toRows)
private def box27034_0_gram96_run0 : Option (Grid 12) := box27034_0_gram96_run0Rows.map Grid.ofRows
private theorem box27034_0_gram96_run0_eq : (box27034_0_gram94_right.bind (run row27034Orientation.signs 2 0xb460b260)) = box27034_0_gram96_run0 := by decide +kernel

private theorem box27034_0_gram96_run : box27034_0_gram94_right.bind (run row27034Orientation.signs 2 0xb460b260) = box27034_0_gram96_run0 :=
  box27034_0_gram96_run0_eq

private def box27034_0_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram96_run0 0 0 4 6 (-180338888924004) false).map Grid.toRows)
private def box27034_0_gram96_left : Option (Grid 12) := box27034_0_gram96_leftRows.map Grid.ofRows
private theorem box27034_0_gram96_left_eq : splitChild? row27034Orientation.signs box27034_0_gram96_run0 0 0 4 6 (-180338888924004) false = box27034_0_gram96_left := by decide +kernel

private def box27034_0_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram96_run0 0 0 4 6 (-180338888924004) true).map Grid.toRows)
private def box27034_0_gram96_right : Option (Grid 12) := box27034_0_gram96_rightRows.map Grid.ofRows
private theorem box27034_0_gram96_right_eq : splitChild? row27034Orientation.signs box27034_0_gram96_run0 0 0 4 6 (-180338888924004) true = box27034_0_gram96_right := by decide +kernel

private def box27034_0_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram96_left.bind (run row27034Orientation.signs 5 0xb094906292b690b6b964))).map Grid.toRows)
private def box27034_0_gram97_run0 : Option (Grid 12) := box27034_0_gram97_run0Rows.map Grid.ofRows
private theorem box27034_0_gram97_run0_eq : (box27034_0_gram96_left.bind (run row27034Orientation.signs 5 0xb094906292b690b6b964)) = box27034_0_gram97_run0 := by decide +kernel

private theorem box27034_0_gram97_run : box27034_0_gram96_left.bind (run row27034Orientation.signs 5 0xb094906292b690b6b964) = box27034_0_gram97_run0 :=
  box27034_0_gram97_run0_eq

def box27034_0_gram97 : Tree 12 := .close 5 0xb094906292b690b6b964
private theorem box27034_0_gram97_checked : box27034_0_gram97.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram96_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram97_run (by decide +kernel)

private def box27034_0_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram96_right.bind (run row27034Orientation.signs 4 0xb964b94242b0b460))).map Grid.toRows)
private def box27034_0_gram98_run0 : Option (Grid 12) := box27034_0_gram98_run0Rows.map Grid.ofRows
private theorem box27034_0_gram98_run0_eq : (box27034_0_gram96_right.bind (run row27034Orientation.signs 4 0xb964b94242b0b460)) = box27034_0_gram98_run0 := by decide +kernel

private theorem box27034_0_gram98_run : box27034_0_gram96_right.bind (run row27034Orientation.signs 4 0xb964b94242b0b460) = box27034_0_gram98_run0 :=
  box27034_0_gram98_run0_eq

def box27034_0_gram98 : Tree 12 := .close 4 0xb964b94242b0b460
private theorem box27034_0_gram98_checked : box27034_0_gram98.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram96_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram98_run (by decide +kernel)

def box27034_0_gram96 : Tree 12 := .split 2 0xb460b260 4 6 (-180338888924004) box27034_0_gram97 box27034_0_gram98
private theorem box27034_0_gram96_checked : box27034_0_gram96.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram94_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram96_run box27034_0_gram96_left_eq box27034_0_gram96_right_eq box27034_0_gram97_checked box27034_0_gram98_checked

def box27034_0_gram94 : Tree 12 := .split 0 0x0 0 6 (85065168438236) box27034_0_gram95 box27034_0_gram96
private theorem box27034_0_gram94_checked : box27034_0_gram94.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram93_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram94_run box27034_0_gram94_left_eq box27034_0_gram94_right_eq box27034_0_gram95_checked box27034_0_gram96_checked

private theorem box27034_0_gram99_run : box27034_0_gram93_right.bind (run row27034Orientation.signs 0 0x0) = box27034_0_gram93_right :=
  run_from_zero row27034Orientation.signs 0 box27034_0_gram93_right

private def box27034_0_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram93_right 0 0 0 6 (85065168438236) false).map Grid.toRows)
private def box27034_0_gram99_left : Option (Grid 12) := box27034_0_gram99_leftRows.map Grid.ofRows
private theorem box27034_0_gram99_left_eq : splitChild? row27034Orientation.signs box27034_0_gram93_right 0 0 0 6 (85065168438236) false = box27034_0_gram99_left := by decide +kernel

private def box27034_0_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram93_right 0 0 0 6 (85065168438236) true).map Grid.toRows)
private def box27034_0_gram99_right : Option (Grid 12) := box27034_0_gram99_rightRows.map Grid.ofRows
private theorem box27034_0_gram99_right_eq : splitChild? row27034Orientation.signs box27034_0_gram93_right 0 0 0 6 (85065168438236) true = box27034_0_gram99_right := by decide +kernel

private def box27034_0_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram99_left.bind (run row27034Orientation.signs 16 0x926492b364b0b460b940b340324064b990b6b496b964936464b042b0b460b260))).map Grid.toRows)
private def box27034_0_gram100_run0 : Option (Grid 12) := box27034_0_gram100_run0Rows.map Grid.ofRows
private theorem box27034_0_gram100_run0_eq : (box27034_0_gram99_left.bind (run row27034Orientation.signs 16 0x926492b364b0b460b940b340324064b990b6b496b964936464b042b0b460b260)) = box27034_0_gram100_run0 := by decide +kernel

private theorem box27034_0_gram100_run : box27034_0_gram99_left.bind (run row27034Orientation.signs 16 0x926492b364b0b460b940b340324064b990b6b496b964936464b042b0b460b260) = box27034_0_gram100_run0 :=
  box27034_0_gram100_run0_eq

def box27034_0_gram100 : Tree 12 := .close 16 0x926492b364b0b460b940b340324064b990b6b496b964936464b042b0b460b260
private theorem box27034_0_gram100_checked : box27034_0_gram100.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram99_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram100_run (by decide +kernel)

private def box27034_0_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram99_right.bind (run row27034Orientation.signs 24 0x429692b3b940906292b3904393646350504165b054b0504154b0504154b050b1b3403240b140b96442b0b460b2606340))).map Grid.toRows)
private def box27034_0_gram101_run0 : Option (Grid 12) := box27034_0_gram101_run0Rows.map Grid.ofRows
private theorem box27034_0_gram101_run0_eq : (box27034_0_gram99_right.bind (run row27034Orientation.signs 24 0x429692b3b940906292b3904393646350504165b054b0504154b0504154b050b1b3403240b140b96442b0b460b2606340)) = box27034_0_gram101_run0 := by decide +kernel

private theorem box27034_0_gram101_run : box27034_0_gram99_right.bind (run row27034Orientation.signs 24 0x429692b3b940906292b3904393646350504165b054b0504154b0504154b050b1b3403240b140b96442b0b460b2606340) = box27034_0_gram101_run0 :=
  box27034_0_gram101_run0_eq

def box27034_0_gram101 : Tree 12 := .close 24 0x429692b3b940906292b3904393646350504165b054b0504154b0504154b050b1b3403240b140b96442b0b460b2606340
private theorem box27034_0_gram101_checked : box27034_0_gram101.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram99_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram101_run (by decide +kernel)

def box27034_0_gram99 : Tree 12 := .split 0 0x0 0 6 (85065168438236) box27034_0_gram100 box27034_0_gram101
private theorem box27034_0_gram99_checked : box27034_0_gram99.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram93_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram99_run box27034_0_gram99_left_eq box27034_0_gram99_right_eq box27034_0_gram100_checked box27034_0_gram101_checked

def box27034_0_gram93 : Tree 12 := .split 2 0xb4966394 0 11 (36565224289843) box27034_0_gram94 box27034_0_gram99
private theorem box27034_0_gram93_checked : box27034_0_gram93.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram92_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram93_run box27034_0_gram93_left_eq box27034_0_gram93_right_eq box27034_0_gram94_checked box27034_0_gram99_checked

private theorem box27034_0_gram102_run : box27034_0_gram92_right.bind (run row27034Orientation.signs 0 0x0) = box27034_0_gram92_right :=
  run_from_zero row27034Orientation.signs 0 box27034_0_gram92_right

private def box27034_0_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram92_right 0 0 0 11 (36565224289843) false).map Grid.toRows)
private def box27034_0_gram102_left : Option (Grid 12) := box27034_0_gram102_leftRows.map Grid.ofRows
private theorem box27034_0_gram102_left_eq : splitChild? row27034Orientation.signs box27034_0_gram92_right 0 0 0 11 (36565224289843) false = box27034_0_gram102_left := by decide +kernel

private def box27034_0_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram92_right 0 0 0 11 (36565224289843) true).map Grid.toRows)
private def box27034_0_gram102_right : Option (Grid 12) := box27034_0_gram102_rightRows.map Grid.ofRows
private theorem box27034_0_gram102_right_eq : splitChild? row27034Orientation.signs box27034_0_gram92_right 0 0 0 11 (36565224289843) true = box27034_0_gram102_right := by decide +kernel

private def box27034_0_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram102_left.bind (run row27034Orientation.signs 13 0x429692b3b96342b093646340631032b061b0b340b140b460b260))).map Grid.toRows)
private def box27034_0_gram103_run0 : Option (Grid 12) := box27034_0_gram103_run0Rows.map Grid.ofRows
private theorem box27034_0_gram103_run0_eq : (box27034_0_gram102_left.bind (run row27034Orientation.signs 13 0x429692b3b96342b093646340631032b061b0b340b140b460b260)) = box27034_0_gram103_run0 := by decide +kernel

private theorem box27034_0_gram103_run : box27034_0_gram102_left.bind (run row27034Orientation.signs 13 0x429692b3b96342b093646340631032b061b0b340b140b460b260) = box27034_0_gram103_run0 :=
  box27034_0_gram103_run0_eq

def box27034_0_gram103 : Tree 12 := .close 13 0x429692b3b96342b093646340631032b061b0b340b140b460b260
private theorem box27034_0_gram103_checked : box27034_0_gram103.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram102_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram103_run (by decide +kernel)

private def box27034_0_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram102_right.bind (run row27034Orientation.signs 8 0xb496b460b94064b990b6b49664b0b460))).map Grid.toRows)
private def box27034_0_gram104_run0 : Option (Grid 12) := box27034_0_gram104_run0Rows.map Grid.ofRows
private theorem box27034_0_gram104_run0_eq : (box27034_0_gram102_right.bind (run row27034Orientation.signs 8 0xb496b460b94064b990b6b49664b0b460)) = box27034_0_gram104_run0 := by decide +kernel

private theorem box27034_0_gram104_run : box27034_0_gram102_right.bind (run row27034Orientation.signs 8 0xb496b460b94064b990b6b49664b0b460) = box27034_0_gram104_run0 :=
  box27034_0_gram104_run0_eq

def box27034_0_gram104 : Tree 12 := .close 8 0xb496b460b94064b990b6b49664b0b460
private theorem box27034_0_gram104_checked : box27034_0_gram104.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram102_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram104_run (by decide +kernel)

def box27034_0_gram102 : Tree 12 := .split 0 0x0 0 11 (36565224289843) box27034_0_gram103 box27034_0_gram104
private theorem box27034_0_gram102_checked : box27034_0_gram102.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram92_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram102_run box27034_0_gram102_left_eq box27034_0_gram102_right_eq box27034_0_gram103_checked box27034_0_gram104_checked

def box27034_0_gram92 : Tree 12 := .split 0 0x0 4 6 (-156520458802562) box27034_0_gram93 box27034_0_gram102
private theorem box27034_0_gram92_checked : box27034_0_gram92.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram88_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram92_run box27034_0_gram92_left_eq box27034_0_gram92_right_eq box27034_0_gram93_checked box27034_0_gram102_checked

def box27034_0_gram88 : Tree 12 := .split 1 0xb410 0 6 (61246738316794) box27034_0_gram89 box27034_0_gram92
private theorem box27034_0_gram88_checked : box27034_0_gram88.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram87_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram88_run box27034_0_gram88_left_eq box27034_0_gram88_right_eq box27034_0_gram89_checked box27034_0_gram92_checked

private theorem box27034_0_gram105_run : box27034_0_gram87_right.bind (run row27034Orientation.signs 0 0x0) = box27034_0_gram87_right :=
  run_from_zero row27034Orientation.signs 0 box27034_0_gram87_right

private def box27034_0_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram87_right 0 0 0 6 (61246738316794) false).map Grid.toRows)
private def box27034_0_gram105_left : Option (Grid 12) := box27034_0_gram105_leftRows.map Grid.ofRows
private theorem box27034_0_gram105_left_eq : splitChild? row27034Orientation.signs box27034_0_gram87_right 0 0 0 6 (61246738316794) false = box27034_0_gram105_left := by decide +kernel

private def box27034_0_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram87_right 0 0 0 6 (61246738316794) true).map Grid.toRows)
private def box27034_0_gram105_right : Option (Grid 12) := box27034_0_gram105_rightRows.map Grid.ofRows
private theorem box27034_0_gram105_right_eq : splitChild? row27034Orientation.signs box27034_0_gram87_right 0 0 0 6 (61246738316794) true = box27034_0_gram105_right := by decide +kernel

private theorem box27034_0_gram106_run : box27034_0_gram105_left.bind (run row27034Orientation.signs 0 0x0) = box27034_0_gram105_left :=
  run_from_zero row27034Orientation.signs 0 box27034_0_gram105_left

private def box27034_0_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram105_left 0 0 4 6 (-156520458802562) false).map Grid.toRows)
private def box27034_0_gram106_left : Option (Grid 12) := box27034_0_gram106_leftRows.map Grid.ofRows
private theorem box27034_0_gram106_left_eq : splitChild? row27034Orientation.signs box27034_0_gram105_left 0 0 4 6 (-156520458802562) false = box27034_0_gram106_left := by decide +kernel

private def box27034_0_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram105_left 0 0 4 6 (-156520458802562) true).map Grid.toRows)
private def box27034_0_gram106_right : Option (Grid 12) := box27034_0_gram106_rightRows.map Grid.ofRows
private theorem box27034_0_gram106_right_eq : splitChild? row27034Orientation.signs box27034_0_gram105_left 0 0 4 6 (-156520458802562) true = box27034_0_gram106_right := by decide +kernel

private def box27034_0_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram106_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_0_gram107_run0 : Option (Grid 12) := box27034_0_gram107_run0Rows.map Grid.ofRows
private theorem box27034_0_gram107_run0_eq : (box27034_0_gram106_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_0_gram107_run0 := by decide +kernel

private theorem box27034_0_gram107_run : box27034_0_gram106_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_0_gram107_run0 :=
  box27034_0_gram107_run0_eq

private def box27034_0_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram107_run0 0 0 0 11 (84448679934301) false).map Grid.toRows)
private def box27034_0_gram107_left : Option (Grid 12) := box27034_0_gram107_leftRows.map Grid.ofRows
private theorem box27034_0_gram107_left_eq : splitChild? row27034Orientation.signs box27034_0_gram107_run0 0 0 0 11 (84448679934301) false = box27034_0_gram107_left := by decide +kernel

private def box27034_0_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram107_run0 0 0 0 11 (84448679934301) true).map Grid.toRows)
private def box27034_0_gram107_right : Option (Grid 12) := box27034_0_gram107_rightRows.map Grid.ofRows
private theorem box27034_0_gram107_right_eq : splitChild? row27034Orientation.signs box27034_0_gram107_run0 0 0 0 11 (84448679934301) true = box27034_0_gram107_right := by decide +kernel

private def box27034_0_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram107_left.bind (run row27034Orientation.signs 2 0x90b6b410))).map Grid.toRows)
private def box27034_0_gram108_run0 : Option (Grid 12) := box27034_0_gram108_run0Rows.map Grid.ofRows
private theorem box27034_0_gram108_run0_eq : (box27034_0_gram107_left.bind (run row27034Orientation.signs 2 0x90b6b410)) = box27034_0_gram108_run0 := by decide +kernel

private theorem box27034_0_gram108_run : box27034_0_gram107_left.bind (run row27034Orientation.signs 2 0x90b6b410) = box27034_0_gram108_run0 :=
  box27034_0_gram108_run0_eq

private def box27034_0_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram108_run0 0 0 0 6 (37428308195352) false).map Grid.toRows)
private def box27034_0_gram108_left : Option (Grid 12) := box27034_0_gram108_leftRows.map Grid.ofRows
private theorem box27034_0_gram108_left_eq : splitChild? row27034Orientation.signs box27034_0_gram108_run0 0 0 0 6 (37428308195352) false = box27034_0_gram108_left := by decide +kernel

private def box27034_0_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram108_run0 0 0 0 6 (37428308195352) true).map Grid.toRows)
private def box27034_0_gram108_right : Option (Grid 12) := box27034_0_gram108_rightRows.map Grid.ofRows
private theorem box27034_0_gram108_right_eq : splitChild? row27034Orientation.signs box27034_0_gram108_run0 0 0 0 6 (37428308195352) true = box27034_0_gram108_right := by decide +kernel

private def box27034_0_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram108_left.bind (run row27034Orientation.signs 3 0xb06464b0b460))).map Grid.toRows)
private def box27034_0_gram109_run0 : Option (Grid 12) := box27034_0_gram109_run0Rows.map Grid.ofRows
private theorem box27034_0_gram109_run0_eq : (box27034_0_gram108_left.bind (run row27034Orientation.signs 3 0xb06464b0b460)) = box27034_0_gram109_run0 := by decide +kernel

private theorem box27034_0_gram109_run : box27034_0_gram108_left.bind (run row27034Orientation.signs 3 0xb06464b0b460) = box27034_0_gram109_run0 :=
  box27034_0_gram109_run0_eq

def box27034_0_gram109 : Tree 12 := .close 3 0xb06464b0b460
private theorem box27034_0_gram109_checked : box27034_0_gram109.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram108_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram109_run (by decide +kernel)

private def box27034_0_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram108_right.bind (run row27034Orientation.signs 5 0x109690b4b96464b0b460))).map Grid.toRows)
private def box27034_0_gram110_run0 : Option (Grid 12) := box27034_0_gram110_run0Rows.map Grid.ofRows
private theorem box27034_0_gram110_run0_eq : (box27034_0_gram108_right.bind (run row27034Orientation.signs 5 0x109690b4b96464b0b460)) = box27034_0_gram110_run0 := by decide +kernel

private theorem box27034_0_gram110_run : box27034_0_gram108_right.bind (run row27034Orientation.signs 5 0x109690b4b96464b0b460) = box27034_0_gram110_run0 :=
  box27034_0_gram110_run0_eq

def box27034_0_gram110 : Tree 12 := .close 5 0x109690b4b96464b0b460
private theorem box27034_0_gram110_checked : box27034_0_gram110.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram108_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram110_run (by decide +kernel)

def box27034_0_gram108 : Tree 12 := .split 2 0x90b6b410 0 6 (37428308195352) box27034_0_gram109 box27034_0_gram110
private theorem box27034_0_gram108_checked : box27034_0_gram108.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram107_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram108_run box27034_0_gram108_left_eq box27034_0_gram108_right_eq box27034_0_gram109_checked box27034_0_gram110_checked

private theorem box27034_0_gram111_run : box27034_0_gram107_right.bind (run row27034Orientation.signs 0 0x0) = box27034_0_gram107_right :=
  run_from_zero row27034Orientation.signs 0 box27034_0_gram107_right

private def box27034_0_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram107_right 0 0 0 6 (37428308195352) false).map Grid.toRows)
private def box27034_0_gram111_left : Option (Grid 12) := box27034_0_gram111_leftRows.map Grid.ofRows
private theorem box27034_0_gram111_left_eq : splitChild? row27034Orientation.signs box27034_0_gram107_right 0 0 0 6 (37428308195352) false = box27034_0_gram111_left := by decide +kernel

private def box27034_0_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram107_right 0 0 0 6 (37428308195352) true).map Grid.toRows)
private def box27034_0_gram111_right : Option (Grid 12) := box27034_0_gram111_rightRows.map Grid.ofRows
private theorem box27034_0_gram111_right_eq : splitChild? row27034Orientation.signs box27034_0_gram107_right 0 0 0 6 (37428308195352) true = box27034_0_gram111_right := by decide +kernel

private def box27034_0_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram111_left.bind (run row27034Orientation.signs 3 0x65b050b665b0))).map Grid.toRows)
private def box27034_0_gram112_run0 : Option (Grid 12) := box27034_0_gram112_run0Rows.map Grid.ofRows
private theorem box27034_0_gram112_run0_eq : (box27034_0_gram111_left.bind (run row27034Orientation.signs 3 0x65b050b665b0)) = box27034_0_gram112_run0 := by decide +kernel

private theorem box27034_0_gram112_run : box27034_0_gram111_left.bind (run row27034Orientation.signs 3 0x65b050b665b0) = box27034_0_gram112_run0 :=
  box27034_0_gram112_run0_eq

private def box27034_0_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram112_run0 0 0 4 6 (-180338888924004) false).map Grid.toRows)
private def box27034_0_gram112_left : Option (Grid 12) := box27034_0_gram112_leftRows.map Grid.ofRows
private theorem box27034_0_gram112_left_eq : splitChild? row27034Orientation.signs box27034_0_gram112_run0 0 0 4 6 (-180338888924004) false = box27034_0_gram112_left := by decide +kernel

private def box27034_0_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram112_run0 0 0 4 6 (-180338888924004) true).map Grid.toRows)
private def box27034_0_gram112_right : Option (Grid 12) := box27034_0_gram112_rightRows.map Grid.ofRows
private theorem box27034_0_gram112_right_eq : splitChild? row27034Orientation.signs box27034_0_gram112_run0 0 0 4 6 (-180338888924004) true = box27034_0_gram112_right := by decide +kernel

private def box27034_0_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram112_left.bind (run row27034Orientation.signs 3 0x64b0b460b496))).map Grid.toRows)
private def box27034_0_gram113_run0 : Option (Grid 12) := box27034_0_gram113_run0Rows.map Grid.ofRows
private theorem box27034_0_gram113_run0_eq : (box27034_0_gram112_left.bind (run row27034Orientation.signs 3 0x64b0b460b496)) = box27034_0_gram113_run0 := by decide +kernel

private theorem box27034_0_gram113_run : box27034_0_gram112_left.bind (run row27034Orientation.signs 3 0x64b0b460b496) = box27034_0_gram113_run0 :=
  box27034_0_gram113_run0_eq

def box27034_0_gram113 : Tree 12 := .close 3 0x64b0b460b496
private theorem box27034_0_gram113_checked : box27034_0_gram113.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram112_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram113_run (by decide +kernel)

private def box27034_0_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram112_right.bind (run row27034Orientation.signs 3 0x54b0b4605460))).map Grid.toRows)
private def box27034_0_gram114_run0 : Option (Grid 12) := box27034_0_gram114_run0Rows.map Grid.ofRows
private theorem box27034_0_gram114_run0_eq : (box27034_0_gram112_right.bind (run row27034Orientation.signs 3 0x54b0b4605460)) = box27034_0_gram114_run0 := by decide +kernel

private theorem box27034_0_gram114_run : box27034_0_gram112_right.bind (run row27034Orientation.signs 3 0x54b0b4605460) = box27034_0_gram114_run0 :=
  box27034_0_gram114_run0_eq

def box27034_0_gram114 : Tree 12 := .close 3 0x54b0b4605460
private theorem box27034_0_gram114_checked : box27034_0_gram114.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram112_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram114_run (by decide +kernel)

def box27034_0_gram112 : Tree 12 := .split 3 0x65b050b665b0 4 6 (-180338888924004) box27034_0_gram113 box27034_0_gram114
private theorem box27034_0_gram112_checked : box27034_0_gram112.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram111_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram112_run box27034_0_gram112_left_eq box27034_0_gram112_right_eq box27034_0_gram113_checked box27034_0_gram114_checked

private def box27034_0_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram111_right.bind (run row27034Orientation.signs 4 0x904390b693646340))).map Grid.toRows)
private def box27034_0_gram115_run0 : Option (Grid 12) := box27034_0_gram115_run0Rows.map Grid.ofRows
private theorem box27034_0_gram115_run0_eq : (box27034_0_gram111_right.bind (run row27034Orientation.signs 4 0x904390b693646340)) = box27034_0_gram115_run0 := by decide +kernel

private theorem box27034_0_gram115_run : box27034_0_gram111_right.bind (run row27034Orientation.signs 4 0x904390b693646340) = box27034_0_gram115_run0 :=
  box27034_0_gram115_run0_eq

private def box27034_0_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram115_run0 0 0 4 6 (-180338888924004) false).map Grid.toRows)
private def box27034_0_gram115_left : Option (Grid 12) := box27034_0_gram115_leftRows.map Grid.ofRows
private theorem box27034_0_gram115_left_eq : splitChild? row27034Orientation.signs box27034_0_gram115_run0 0 0 4 6 (-180338888924004) false = box27034_0_gram115_left := by decide +kernel

private def box27034_0_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram115_run0 0 0 4 6 (-180338888924004) true).map Grid.toRows)
private def box27034_0_gram115_right : Option (Grid 12) := box27034_0_gram115_rightRows.map Grid.ofRows
private theorem box27034_0_gram115_right_eq : splitChild? row27034Orientation.signs box27034_0_gram115_run0 0 0 4 6 (-180338888924004) true = box27034_0_gram115_right := by decide +kernel

private def box27034_0_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram115_left.bind (run row27034Orientation.signs 8 0x31909360634091406394936490646340))).map Grid.toRows)
private def box27034_0_gram116_run0 : Option (Grid 12) := box27034_0_gram116_run0Rows.map Grid.ofRows
private theorem box27034_0_gram116_run0_eq : (box27034_0_gram115_left.bind (run row27034Orientation.signs 8 0x31909360634091406394936490646340)) = box27034_0_gram116_run0 := by decide +kernel

private theorem box27034_0_gram116_run : box27034_0_gram115_left.bind (run row27034Orientation.signs 8 0x31909360634091406394936490646340) = box27034_0_gram116_run0 :=
  box27034_0_gram116_run0_eq

def box27034_0_gram116 : Tree 12 := .close 8 0x31909360634091406394936490646340
private theorem box27034_0_gram116_checked : box27034_0_gram116.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram115_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram116_run (by decide +kernel)

private def box27034_0_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram115_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_0_gram117_run0 : Option (Grid 12) := box27034_0_gram117_run0Rows.map Grid.ofRows
private theorem box27034_0_gram117_run0_eq : (box27034_0_gram115_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_0_gram117_run0 := by decide +kernel

private theorem box27034_0_gram117_run : box27034_0_gram115_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_0_gram117_run0 :=
  box27034_0_gram117_run0_eq

def box27034_0_gram117 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_0_gram117_checked : box27034_0_gram117.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram115_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram117_run (by decide +kernel)

def box27034_0_gram115 : Tree 12 := .split 4 0x904390b693646340 4 6 (-180338888924004) box27034_0_gram116 box27034_0_gram117
private theorem box27034_0_gram115_checked : box27034_0_gram115.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram111_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram115_run box27034_0_gram115_left_eq box27034_0_gram115_right_eq box27034_0_gram116_checked box27034_0_gram117_checked

def box27034_0_gram111 : Tree 12 := .split 0 0x0 0 6 (37428308195352) box27034_0_gram112 box27034_0_gram115
private theorem box27034_0_gram111_checked : box27034_0_gram111.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram107_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram111_run box27034_0_gram111_left_eq box27034_0_gram111_right_eq box27034_0_gram112_checked box27034_0_gram115_checked

def box27034_0_gram107 : Tree 12 := .split 2 0xb4966394 0 11 (84448679934301) box27034_0_gram108 box27034_0_gram111
private theorem box27034_0_gram107_checked : box27034_0_gram107.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram106_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram107_run box27034_0_gram107_left_eq box27034_0_gram107_right_eq box27034_0_gram108_checked box27034_0_gram111_checked

private theorem box27034_0_gram118_run : box27034_0_gram106_right.bind (run row27034Orientation.signs 0 0x0) = box27034_0_gram106_right :=
  run_from_zero row27034Orientation.signs 0 box27034_0_gram106_right

private def box27034_0_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram106_right 0 0 0 11 (84448679934301) false).map Grid.toRows)
private def box27034_0_gram118_left : Option (Grid 12) := box27034_0_gram118_leftRows.map Grid.ofRows
private theorem box27034_0_gram118_left_eq : splitChild? row27034Orientation.signs box27034_0_gram106_right 0 0 0 11 (84448679934301) false = box27034_0_gram118_left := by decide +kernel

private def box27034_0_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram106_right 0 0 0 11 (84448679934301) true).map Grid.toRows)
private def box27034_0_gram118_right : Option (Grid 12) := box27034_0_gram118_rightRows.map Grid.ofRows
private theorem box27034_0_gram118_right_eq : splitChild? row27034Orientation.signs box27034_0_gram106_right 0 0 0 11 (84448679934301) true = box27034_0_gram118_right := by decide +kernel

private def box27034_0_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram118_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_0_gram119_run0 : Option (Grid 12) := box27034_0_gram119_run0Rows.map Grid.ofRows
private theorem box27034_0_gram119_run0_eq : (box27034_0_gram118_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_0_gram119_run0 := by decide +kernel

private theorem box27034_0_gram119_run : box27034_0_gram118_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_0_gram119_run0 :=
  box27034_0_gram119_run0_eq

private def box27034_0_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram119_run0 0 0 0 6 (37428308195352) false).map Grid.toRows)
private def box27034_0_gram119_left : Option (Grid 12) := box27034_0_gram119_leftRows.map Grid.ofRows
private theorem box27034_0_gram119_left_eq : splitChild? row27034Orientation.signs box27034_0_gram119_run0 0 0 0 6 (37428308195352) false = box27034_0_gram119_left := by decide +kernel

private def box27034_0_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram119_run0 0 0 0 6 (37428308195352) true).map Grid.toRows)
private def box27034_0_gram119_right : Option (Grid 12) := box27034_0_gram119_rightRows.map Grid.ofRows
private theorem box27034_0_gram119_right_eq : splitChild? row27034Orientation.signs box27034_0_gram119_run0 0 0 0 6 (37428308195352) true = box27034_0_gram119_right := by decide +kernel

private def box27034_0_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram119_left.bind (run row27034Orientation.signs 3 0xb49664b0b460))).map Grid.toRows)
private def box27034_0_gram120_run0 : Option (Grid 12) := box27034_0_gram120_run0Rows.map Grid.ofRows
private theorem box27034_0_gram120_run0_eq : (box27034_0_gram119_left.bind (run row27034Orientation.signs 3 0xb49664b0b460)) = box27034_0_gram120_run0 := by decide +kernel

private theorem box27034_0_gram120_run : box27034_0_gram119_left.bind (run row27034Orientation.signs 3 0xb49664b0b460) = box27034_0_gram120_run0 :=
  box27034_0_gram120_run0_eq

def box27034_0_gram120 : Tree 12 := .close 3 0xb49664b0b460
private theorem box27034_0_gram120_checked : box27034_0_gram120.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram119_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram120_run (by decide +kernel)

private def box27034_0_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram119_right.bind (run row27034Orientation.signs 3 0xb49664b0b460))).map Grid.toRows)
private def box27034_0_gram121_run0 : Option (Grid 12) := box27034_0_gram121_run0Rows.map Grid.ofRows
private theorem box27034_0_gram121_run0_eq : (box27034_0_gram119_right.bind (run row27034Orientation.signs 3 0xb49664b0b460)) = box27034_0_gram121_run0 := by decide +kernel

private theorem box27034_0_gram121_run : box27034_0_gram119_right.bind (run row27034Orientation.signs 3 0xb49664b0b460) = box27034_0_gram121_run0 :=
  box27034_0_gram121_run0_eq

def box27034_0_gram121 : Tree 12 := .close 3 0xb49664b0b460
private theorem box27034_0_gram121_checked : box27034_0_gram121.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram119_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram121_run (by decide +kernel)

def box27034_0_gram119 : Tree 12 := .split 1 0xb410 0 6 (37428308195352) box27034_0_gram120 box27034_0_gram121
private theorem box27034_0_gram119_checked : box27034_0_gram119.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram118_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram119_run box27034_0_gram119_left_eq box27034_0_gram119_right_eq box27034_0_gram120_checked box27034_0_gram121_checked

private def box27034_0_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram118_right.bind (run row27034Orientation.signs 32 0x50b6504365b0546050b6504365b0546050b6504365b0546050b6504365b0546050b6504365b05460504365b0546050435460504365b054605043546065b050b665b050b665b0))).map Grid.toRows)
private def box27034_0_gram122_run0 : Option (Grid 12) := box27034_0_gram122_run0Rows.map Grid.ofRows
private theorem box27034_0_gram122_run0_eq : (box27034_0_gram118_right.bind (run row27034Orientation.signs 32 0x50b6504365b0546050b6504365b0546050b6504365b0546050b6504365b0546050b6504365b05460504365b0546050435460504365b054605043546065b050b665b050b665b0)) = box27034_0_gram122_run0 := by decide +kernel

private def box27034_0_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram122_run0.bind (run row27034Orientation.signs 3 0x50b6504365b0))).map Grid.toRows)
private def box27034_0_gram122_run32 : Option (Grid 12) := box27034_0_gram122_run32Rows.map Grid.ofRows
private theorem box27034_0_gram122_run32_eq : (box27034_0_gram122_run0.bind (run row27034Orientation.signs 3 0x50b6504365b0)) = box27034_0_gram122_run32 := by decide +kernel

private theorem box27034_0_gram122_run : box27034_0_gram118_right.bind (run row27034Orientation.signs 35 0x50b6504365b0546050b6504365b0546050b6504365b0546050b6504365b0546050b6504365b05460504365b0546050435460504365b054605043546065b050b665b050b665b0) = box27034_0_gram122_run32 :=
  run_from_eq row27034Orientation.signs 32 3 0x50b6504365b0546050b6504365b0546050b6504365b0546050b6504365b0546050b6504365b05460504365b0546050435460504365b054605043546065b050b665b050b665b0 box27034_0_gram122_run0_eq (box27034_0_gram122_run32_eq)

private def box27034_0_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram122_run32 0 0 0 6 (37428308195352) false).map Grid.toRows)
private def box27034_0_gram122_left : Option (Grid 12) := box27034_0_gram122_leftRows.map Grid.ofRows
private theorem box27034_0_gram122_left_eq : splitChild? row27034Orientation.signs box27034_0_gram122_run32 0 0 0 6 (37428308195352) false = box27034_0_gram122_left := by decide +kernel

private def box27034_0_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram122_run32 0 0 0 6 (37428308195352) true).map Grid.toRows)
private def box27034_0_gram122_right : Option (Grid 12) := box27034_0_gram122_rightRows.map Grid.ofRows
private theorem box27034_0_gram122_right_eq : splitChild? row27034Orientation.signs box27034_0_gram122_run32 0 0 0 6 (37428308195352) true = box27034_0_gram122_right := by decide +kernel

private def box27034_0_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram122_left.bind (run row27034Orientation.signs 9 0x6540541050b6504165b05460504365b05460))).map Grid.toRows)
private def box27034_0_gram123_run0 : Option (Grid 12) := box27034_0_gram123_run0Rows.map Grid.ofRows
private theorem box27034_0_gram123_run0_eq : (box27034_0_gram122_left.bind (run row27034Orientation.signs 9 0x6540541050b6504165b05460504365b05460)) = box27034_0_gram123_run0 := by decide +kernel

private theorem box27034_0_gram123_run : box27034_0_gram122_left.bind (run row27034Orientation.signs 9 0x6540541050b6504165b05460504365b05460) = box27034_0_gram123_run0 :=
  box27034_0_gram123_run0_eq

def box27034_0_gram123 : Tree 12 := .close 9 0x6540541050b6504165b05460504365b05460
private theorem box27034_0_gram123_checked : box27034_0_gram123.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram122_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram123_run (by decide +kernel)

private def box27034_0_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram122_right.bind (run row27034Orientation.signs 12 0x54b0b460b450541050b6504165b0546050b6504365b05460))).map Grid.toRows)
private def box27034_0_gram124_run0 : Option (Grid 12) := box27034_0_gram124_run0Rows.map Grid.ofRows
private theorem box27034_0_gram124_run0_eq : (box27034_0_gram122_right.bind (run row27034Orientation.signs 12 0x54b0b460b450541050b6504165b0546050b6504365b05460)) = box27034_0_gram124_run0 := by decide +kernel

private theorem box27034_0_gram124_run : box27034_0_gram122_right.bind (run row27034Orientation.signs 12 0x54b0b460b450541050b6504165b0546050b6504365b05460) = box27034_0_gram124_run0 :=
  box27034_0_gram124_run0_eq

def box27034_0_gram124 : Tree 12 := .close 12 0x54b0b460b450541050b6504165b0546050b6504365b05460
private theorem box27034_0_gram124_checked : box27034_0_gram124.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram122_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram124_run (by decide +kernel)

def box27034_0_gram122 : Tree 12 := .split 35 0x50b6504365b0546050b6504365b0546050b6504365b0546050b6504365b0546050b6504365b05460504365b0546050435460504365b054605043546065b050b665b050b665b0 0 6 (37428308195352) box27034_0_gram123 box27034_0_gram124
private theorem box27034_0_gram122_checked : box27034_0_gram122.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram118_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram122_run box27034_0_gram122_left_eq box27034_0_gram122_right_eq box27034_0_gram123_checked box27034_0_gram124_checked

def box27034_0_gram118 : Tree 12 := .split 0 0x0 0 11 (84448679934301) box27034_0_gram119 box27034_0_gram122
private theorem box27034_0_gram118_checked : box27034_0_gram118.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram106_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram118_run box27034_0_gram118_left_eq box27034_0_gram118_right_eq box27034_0_gram119_checked box27034_0_gram122_checked

def box27034_0_gram106 : Tree 12 := .split 0 0x0 4 6 (-156520458802562) box27034_0_gram107 box27034_0_gram118
private theorem box27034_0_gram106_checked : box27034_0_gram106.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram105_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram106_run box27034_0_gram106_left_eq box27034_0_gram106_right_eq box27034_0_gram107_checked box27034_0_gram118_checked

private theorem box27034_0_gram125_run : box27034_0_gram105_right.bind (run row27034Orientation.signs 0 0x0) = box27034_0_gram105_right :=
  run_from_zero row27034Orientation.signs 0 box27034_0_gram105_right

private def box27034_0_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram105_right 0 0 4 6 (-156520458802562) false).map Grid.toRows)
private def box27034_0_gram125_left : Option (Grid 12) := box27034_0_gram125_leftRows.map Grid.ofRows
private theorem box27034_0_gram125_left_eq : splitChild? row27034Orientation.signs box27034_0_gram105_right 0 0 4 6 (-156520458802562) false = box27034_0_gram125_left := by decide +kernel

private def box27034_0_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram105_right 0 0 4 6 (-156520458802562) true).map Grid.toRows)
private def box27034_0_gram125_right : Option (Grid 12) := box27034_0_gram125_rightRows.map Grid.ofRows
private theorem box27034_0_gram125_right_eq : splitChild? row27034Orientation.signs box27034_0_gram105_right 0 0 4 6 (-156520458802562) true = box27034_0_gram125_right := by decide +kernel

private def box27034_0_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram125_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_0_gram126_run0 : Option (Grid 12) := box27034_0_gram126_run0Rows.map Grid.ofRows
private theorem box27034_0_gram126_run0_eq : (box27034_0_gram125_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_0_gram126_run0 := by decide +kernel

private theorem box27034_0_gram126_run : box27034_0_gram125_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_0_gram126_run0 :=
  box27034_0_gram126_run0_eq

private def box27034_0_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram126_run0 0 0 0 11 (84448679934301) false).map Grid.toRows)
private def box27034_0_gram126_left : Option (Grid 12) := box27034_0_gram126_leftRows.map Grid.ofRows
private theorem box27034_0_gram126_left_eq : splitChild? row27034Orientation.signs box27034_0_gram126_run0 0 0 0 11 (84448679934301) false = box27034_0_gram126_left := by decide +kernel

private def box27034_0_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram126_run0 0 0 0 11 (84448679934301) true).map Grid.toRows)
private def box27034_0_gram126_right : Option (Grid 12) := box27034_0_gram126_rightRows.map Grid.ofRows
private theorem box27034_0_gram126_right_eq : splitChild? row27034Orientation.signs box27034_0_gram126_run0 0 0 0 11 (84448679934301) true = box27034_0_gram126_right := by decide +kernel

private def box27034_0_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram126_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_0_gram127_run0 : Option (Grid 12) := box27034_0_gram127_run0Rows.map Grid.ofRows
private theorem box27034_0_gram127_run0_eq : (box27034_0_gram126_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_0_gram127_run0 := by decide +kernel

private theorem box27034_0_gram127_run : box27034_0_gram126_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_0_gram127_run0 :=
  box27034_0_gram127_run0_eq

private def box27034_0_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram127_run0 0 0 0 6 (85065168438236) false).map Grid.toRows)
private def box27034_0_gram127_left : Option (Grid 12) := box27034_0_gram127_leftRows.map Grid.ofRows
private theorem box27034_0_gram127_left_eq : splitChild? row27034Orientation.signs box27034_0_gram127_run0 0 0 0 6 (85065168438236) false = box27034_0_gram127_left := by decide +kernel

private def box27034_0_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram127_run0 0 0 0 6 (85065168438236) true).map Grid.toRows)
private def box27034_0_gram127_right : Option (Grid 12) := box27034_0_gram127_rightRows.map Grid.ofRows
private theorem box27034_0_gram127_right_eq : splitChild? row27034Orientation.signs box27034_0_gram127_run0 0 0 0 6 (85065168438236) true = box27034_0_gram127_right := by decide +kernel

private def box27034_0_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram127_left.bind (run row27034Orientation.signs 4 0x904390b693646340))).map Grid.toRows)
private def box27034_0_gram128_run0 : Option (Grid 12) := box27034_0_gram128_run0Rows.map Grid.ofRows
private theorem box27034_0_gram128_run0_eq : (box27034_0_gram127_left.bind (run row27034Orientation.signs 4 0x904390b693646340)) = box27034_0_gram128_run0 := by decide +kernel

private theorem box27034_0_gram128_run : box27034_0_gram127_left.bind (run row27034Orientation.signs 4 0x904390b693646340) = box27034_0_gram128_run0 :=
  box27034_0_gram128_run0_eq

private def box27034_0_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram128_run0 0 0 4 6 (-180338888924004) false).map Grid.toRows)
private def box27034_0_gram128_left : Option (Grid 12) := box27034_0_gram128_leftRows.map Grid.ofRows
private theorem box27034_0_gram128_left_eq : splitChild? row27034Orientation.signs box27034_0_gram128_run0 0 0 4 6 (-180338888924004) false = box27034_0_gram128_left := by decide +kernel

private def box27034_0_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram128_run0 0 0 4 6 (-180338888924004) true).map Grid.toRows)
private def box27034_0_gram128_right : Option (Grid 12) := box27034_0_gram128_rightRows.map Grid.ofRows
private theorem box27034_0_gram128_right_eq : splitChild? row27034Orientation.signs box27034_0_gram128_run0 0 0 4 6 (-180338888924004) true = box27034_0_gram128_right := by decide +kernel

private def box27034_0_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram128_left.bind (run row27034Orientation.signs 3 0xb094b964b460))).map Grid.toRows)
private def box27034_0_gram129_run0 : Option (Grid 12) := box27034_0_gram129_run0Rows.map Grid.ofRows
private theorem box27034_0_gram129_run0_eq : (box27034_0_gram128_left.bind (run row27034Orientation.signs 3 0xb094b964b460)) = box27034_0_gram129_run0 := by decide +kernel

private theorem box27034_0_gram129_run : box27034_0_gram128_left.bind (run row27034Orientation.signs 3 0xb094b964b460) = box27034_0_gram129_run0 :=
  box27034_0_gram129_run0_eq

def box27034_0_gram129 : Tree 12 := .close 3 0xb094b964b460
private theorem box27034_0_gram129_checked : box27034_0_gram129.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram128_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram129_run (by decide +kernel)

private def box27034_0_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram128_right.bind (run row27034Orientation.signs 1 0xb460))).map Grid.toRows)
private def box27034_0_gram130_run0 : Option (Grid 12) := box27034_0_gram130_run0Rows.map Grid.ofRows
private theorem box27034_0_gram130_run0_eq : (box27034_0_gram128_right.bind (run row27034Orientation.signs 1 0xb460)) = box27034_0_gram130_run0 := by decide +kernel

private theorem box27034_0_gram130_run : box27034_0_gram128_right.bind (run row27034Orientation.signs 1 0xb460) = box27034_0_gram130_run0 :=
  box27034_0_gram130_run0_eq

def box27034_0_gram130 : Tree 12 := .close 1 0xb460
private theorem box27034_0_gram130_checked : box27034_0_gram130.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram128_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram130_run (by decide +kernel)

def box27034_0_gram128 : Tree 12 := .split 4 0x904390b693646340 4 6 (-180338888924004) box27034_0_gram129 box27034_0_gram130
private theorem box27034_0_gram128_checked : box27034_0_gram128.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram127_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram128_run box27034_0_gram128_left_eq box27034_0_gram128_right_eq box27034_0_gram129_checked box27034_0_gram130_checked

private def box27034_0_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram127_right.bind (run row27034Orientation.signs 2 0x90b6b260))).map Grid.toRows)
private def box27034_0_gram131_run0 : Option (Grid 12) := box27034_0_gram131_run0Rows.map Grid.ofRows
private theorem box27034_0_gram131_run0_eq : (box27034_0_gram127_right.bind (run row27034Orientation.signs 2 0x90b6b260)) = box27034_0_gram131_run0 := by decide +kernel

private theorem box27034_0_gram131_run : box27034_0_gram127_right.bind (run row27034Orientation.signs 2 0x90b6b260) = box27034_0_gram131_run0 :=
  box27034_0_gram131_run0_eq

private def box27034_0_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram131_run0 0 0 4 6 (-180338888924004) false).map Grid.toRows)
private def box27034_0_gram131_left : Option (Grid 12) := box27034_0_gram131_leftRows.map Grid.ofRows
private theorem box27034_0_gram131_left_eq : splitChild? row27034Orientation.signs box27034_0_gram131_run0 0 0 4 6 (-180338888924004) false = box27034_0_gram131_left := by decide +kernel

private def box27034_0_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram131_run0 0 0 4 6 (-180338888924004) true).map Grid.toRows)
private def box27034_0_gram131_right : Option (Grid 12) := box27034_0_gram131_rightRows.map Grid.ofRows
private theorem box27034_0_gram131_right_eq : splitChild? row27034Orientation.signs box27034_0_gram131_run0 0 0 4 6 (-180338888924004) true = box27034_0_gram131_right := by decide +kernel

private def box27034_0_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram131_left.bind (run row27034Orientation.signs 13 0xb96393b2b940b34063403240b4966394b964936442b0b4606340))).map Grid.toRows)
private def box27034_0_gram132_run0 : Option (Grid 12) := box27034_0_gram132_run0Rows.map Grid.ofRows
private theorem box27034_0_gram132_run0_eq : (box27034_0_gram131_left.bind (run row27034Orientation.signs 13 0xb96393b2b940b34063403240b4966394b964936442b0b4606340)) = box27034_0_gram132_run0 := by decide +kernel

private theorem box27034_0_gram132_run : box27034_0_gram131_left.bind (run row27034Orientation.signs 13 0xb96393b2b940b34063403240b4966394b964936442b0b4606340) = box27034_0_gram132_run0 :=
  box27034_0_gram132_run0_eq

def box27034_0_gram132 : Tree 12 := .close 13 0xb96393b2b940b34063403240b4966394b964936442b0b4606340
private theorem box27034_0_gram132_checked : box27034_0_gram132.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram131_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram132_run (by decide +kernel)

private def box27034_0_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram131_right.bind (run row27034Orientation.signs 4 0xb964b94242b0b460))).map Grid.toRows)
private def box27034_0_gram133_run0 : Option (Grid 12) := box27034_0_gram133_run0Rows.map Grid.ofRows
private theorem box27034_0_gram133_run0_eq : (box27034_0_gram131_right.bind (run row27034Orientation.signs 4 0xb964b94242b0b460)) = box27034_0_gram133_run0 := by decide +kernel

private theorem box27034_0_gram133_run : box27034_0_gram131_right.bind (run row27034Orientation.signs 4 0xb964b94242b0b460) = box27034_0_gram133_run0 :=
  box27034_0_gram133_run0_eq

def box27034_0_gram133 : Tree 12 := .close 4 0xb964b94242b0b460
private theorem box27034_0_gram133_checked : box27034_0_gram133.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram131_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram133_run (by decide +kernel)

def box27034_0_gram131 : Tree 12 := .split 2 0x90b6b260 4 6 (-180338888924004) box27034_0_gram132 box27034_0_gram133
private theorem box27034_0_gram131_checked : box27034_0_gram131.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram127_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram131_run box27034_0_gram131_left_eq box27034_0_gram131_right_eq box27034_0_gram132_checked box27034_0_gram133_checked

def box27034_0_gram127 : Tree 12 := .split 1 0xb410 0 6 (85065168438236) box27034_0_gram128 box27034_0_gram131
private theorem box27034_0_gram127_checked : box27034_0_gram127.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram126_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram127_run box27034_0_gram127_left_eq box27034_0_gram127_right_eq box27034_0_gram128_checked box27034_0_gram131_checked

private theorem box27034_0_gram134_run : box27034_0_gram126_right.bind (run row27034Orientation.signs 0 0x0) = box27034_0_gram126_right :=
  run_from_zero row27034Orientation.signs 0 box27034_0_gram126_right

private def box27034_0_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram126_right 0 0 0 6 (85065168438236) false).map Grid.toRows)
private def box27034_0_gram134_left : Option (Grid 12) := box27034_0_gram134_leftRows.map Grid.ofRows
private theorem box27034_0_gram134_left_eq : splitChild? row27034Orientation.signs box27034_0_gram126_right 0 0 0 6 (85065168438236) false = box27034_0_gram134_left := by decide +kernel

private def box27034_0_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram126_right 0 0 0 6 (85065168438236) true).map Grid.toRows)
private def box27034_0_gram134_right : Option (Grid 12) := box27034_0_gram134_rightRows.map Grid.ofRows
private theorem box27034_0_gram134_right_eq : splitChild? row27034Orientation.signs box27034_0_gram126_right 0 0 0 6 (85065168438236) true = box27034_0_gram134_right := by decide +kernel

private theorem box27034_0_gram135_run : box27034_0_gram134_left.bind (run row27034Orientation.signs 0 0x0) = box27034_0_gram134_left :=
  run_from_zero row27034Orientation.signs 0 box27034_0_gram134_left

private def box27034_0_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram134_left 0 0 4 6 (-180338888924004) false).map Grid.toRows)
private def box27034_0_gram135_left : Option (Grid 12) := box27034_0_gram135_leftRows.map Grid.ofRows
private theorem box27034_0_gram135_left_eq : splitChild? row27034Orientation.signs box27034_0_gram134_left 0 0 4 6 (-180338888924004) false = box27034_0_gram135_left := by decide +kernel

private def box27034_0_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram134_left 0 0 4 6 (-180338888924004) true).map Grid.toRows)
private def box27034_0_gram135_right : Option (Grid 12) := box27034_0_gram135_rightRows.map Grid.ofRows
private theorem box27034_0_gram135_right_eq : splitChild? row27034Orientation.signs box27034_0_gram134_left 0 0 4 6 (-180338888924004) true = box27034_0_gram135_right := by decide +kernel

private def box27034_0_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram135_left.bind (run row27034Orientation.signs 3 0xb041b460b496))).map Grid.toRows)
private def box27034_0_gram136_run0 : Option (Grid 12) := box27034_0_gram136_run0Rows.map Grid.ofRows
private theorem box27034_0_gram136_run0_eq : (box27034_0_gram135_left.bind (run row27034Orientation.signs 3 0xb041b460b496)) = box27034_0_gram136_run0 := by decide +kernel

private theorem box27034_0_gram136_run : box27034_0_gram135_left.bind (run row27034Orientation.signs 3 0xb041b460b496) = box27034_0_gram136_run0 :=
  box27034_0_gram136_run0_eq

def box27034_0_gram136 : Tree 12 := .close 3 0xb041b460b496
private theorem box27034_0_gram136_checked : box27034_0_gram136.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram135_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram136_run (by decide +kernel)

private def box27034_0_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram135_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_0_gram137_run0 : Option (Grid 12) := box27034_0_gram137_run0Rows.map Grid.ofRows
private theorem box27034_0_gram137_run0_eq : (box27034_0_gram135_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_0_gram137_run0 := by decide +kernel

private theorem box27034_0_gram137_run : box27034_0_gram135_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_0_gram137_run0 :=
  box27034_0_gram137_run0_eq

def box27034_0_gram137 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_0_gram137_checked : box27034_0_gram137.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram135_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram137_run (by decide +kernel)

def box27034_0_gram135 : Tree 12 := .split 0 0x0 4 6 (-180338888924004) box27034_0_gram136 box27034_0_gram137
private theorem box27034_0_gram135_checked : box27034_0_gram135.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram134_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram135_run box27034_0_gram135_left_eq box27034_0_gram135_right_eq box27034_0_gram136_checked box27034_0_gram137_checked

private def box27034_0_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram134_right.bind (run row27034Orientation.signs 2 0xb310b260))).map Grid.toRows)
private def box27034_0_gram138_run0 : Option (Grid 12) := box27034_0_gram138_run0Rows.map Grid.ofRows
private theorem box27034_0_gram138_run0_eq : (box27034_0_gram134_right.bind (run row27034Orientation.signs 2 0xb310b260)) = box27034_0_gram138_run0 := by decide +kernel

private theorem box27034_0_gram138_run : box27034_0_gram134_right.bind (run row27034Orientation.signs 2 0xb310b260) = box27034_0_gram138_run0 :=
  box27034_0_gram138_run0_eq

private def box27034_0_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram138_run0 0 0 4 6 (-180338888924004) false).map Grid.toRows)
private def box27034_0_gram138_left : Option (Grid 12) := box27034_0_gram138_leftRows.map Grid.ofRows
private theorem box27034_0_gram138_left_eq : splitChild? row27034Orientation.signs box27034_0_gram138_run0 0 0 4 6 (-180338888924004) false = box27034_0_gram138_left := by decide +kernel

private def box27034_0_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram138_run0 0 0 4 6 (-180338888924004) true).map Grid.toRows)
private def box27034_0_gram138_right : Option (Grid 12) := box27034_0_gram138_rightRows.map Grid.ofRows
private theorem box27034_0_gram138_right_eq : splitChild? row27034Orientation.signs box27034_0_gram138_run0 0 0 4 6 (-180338888924004) true = box27034_0_gram138_right := by decide +kernel

private def box27034_0_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram138_left.bind (run row27034Orientation.signs 13 0x906490439062923132109364914321b06340b140639493646340))).map Grid.toRows)
private def box27034_0_gram139_run0 : Option (Grid 12) := box27034_0_gram139_run0Rows.map Grid.ofRows
private theorem box27034_0_gram139_run0_eq : (box27034_0_gram138_left.bind (run row27034Orientation.signs 13 0x906490439062923132109364914321b06340b140639493646340)) = box27034_0_gram139_run0 := by decide +kernel

private theorem box27034_0_gram139_run : box27034_0_gram138_left.bind (run row27034Orientation.signs 13 0x906490439062923132109364914321b06340b140639493646340) = box27034_0_gram139_run0 :=
  box27034_0_gram139_run0_eq

def box27034_0_gram139 : Tree 12 := .close 13 0x906490439062923132109364914321b06340b140639493646340
private theorem box27034_0_gram139_checked : box27034_0_gram139.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram138_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram139_run (by decide +kernel)

private def box27034_0_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram138_right.bind (run row27034Orientation.signs 3 0xb064b4636340))).map Grid.toRows)
private def box27034_0_gram140_run0 : Option (Grid 12) := box27034_0_gram140_run0Rows.map Grid.ofRows
private theorem box27034_0_gram140_run0_eq : (box27034_0_gram138_right.bind (run row27034Orientation.signs 3 0xb064b4636340)) = box27034_0_gram140_run0 := by decide +kernel

private theorem box27034_0_gram140_run : box27034_0_gram138_right.bind (run row27034Orientation.signs 3 0xb064b4636340) = box27034_0_gram140_run0 :=
  box27034_0_gram140_run0_eq

def box27034_0_gram140 : Tree 12 := .close 3 0xb064b4636340
private theorem box27034_0_gram140_checked : box27034_0_gram140.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram138_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram140_run (by decide +kernel)

def box27034_0_gram138 : Tree 12 := .split 2 0xb310b260 4 6 (-180338888924004) box27034_0_gram139 box27034_0_gram140
private theorem box27034_0_gram138_checked : box27034_0_gram138.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram134_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram138_run box27034_0_gram138_left_eq box27034_0_gram138_right_eq box27034_0_gram139_checked box27034_0_gram140_checked

def box27034_0_gram134 : Tree 12 := .split 0 0x0 0 6 (85065168438236) box27034_0_gram135 box27034_0_gram138
private theorem box27034_0_gram134_checked : box27034_0_gram134.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram126_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram134_run box27034_0_gram134_left_eq box27034_0_gram134_right_eq box27034_0_gram135_checked box27034_0_gram138_checked

def box27034_0_gram126 : Tree 12 := .split 2 0xb4966394 0 11 (84448679934301) box27034_0_gram127 box27034_0_gram134
private theorem box27034_0_gram126_checked : box27034_0_gram126.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram125_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram126_run box27034_0_gram126_left_eq box27034_0_gram126_right_eq box27034_0_gram127_checked box27034_0_gram134_checked

private theorem box27034_0_gram141_run : box27034_0_gram125_right.bind (run row27034Orientation.signs 0 0x0) = box27034_0_gram125_right :=
  run_from_zero row27034Orientation.signs 0 box27034_0_gram125_right

private def box27034_0_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram125_right 0 0 0 11 (84448679934301) false).map Grid.toRows)
private def box27034_0_gram141_left : Option (Grid 12) := box27034_0_gram141_leftRows.map Grid.ofRows
private theorem box27034_0_gram141_left_eq : splitChild? row27034Orientation.signs box27034_0_gram125_right 0 0 0 11 (84448679934301) false = box27034_0_gram141_left := by decide +kernel

private def box27034_0_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram125_right 0 0 0 11 (84448679934301) true).map Grid.toRows)
private def box27034_0_gram141_right : Option (Grid 12) := box27034_0_gram141_rightRows.map Grid.ofRows
private theorem box27034_0_gram141_right_eq : splitChild? row27034Orientation.signs box27034_0_gram125_right 0 0 0 11 (84448679934301) true = box27034_0_gram141_right := by decide +kernel

private def box27034_0_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram141_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_0_gram142_run0 : Option (Grid 12) := box27034_0_gram142_run0Rows.map Grid.ofRows
private theorem box27034_0_gram142_run0_eq : (box27034_0_gram141_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_0_gram142_run0 := by decide +kernel

private theorem box27034_0_gram142_run : box27034_0_gram141_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_0_gram142_run0 :=
  box27034_0_gram142_run0_eq

private def box27034_0_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram142_run0 0 0 0 6 (85065168438236) false).map Grid.toRows)
private def box27034_0_gram142_left : Option (Grid 12) := box27034_0_gram142_leftRows.map Grid.ofRows
private theorem box27034_0_gram142_left_eq : splitChild? row27034Orientation.signs box27034_0_gram142_run0 0 0 0 6 (85065168438236) false = box27034_0_gram142_left := by decide +kernel

private def box27034_0_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram142_run0 0 0 0 6 (85065168438236) true).map Grid.toRows)
private def box27034_0_gram142_right : Option (Grid 12) := box27034_0_gram142_rightRows.map Grid.ofRows
private theorem box27034_0_gram142_right_eq : splitChild? row27034Orientation.signs box27034_0_gram142_run0 0 0 0 6 (85065168438236) true = box27034_0_gram142_right := by decide +kernel

private def box27034_0_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram142_left.bind (run row27034Orientation.signs 6 0x4296926464b042b0b460b260))).map Grid.toRows)
private def box27034_0_gram143_run0 : Option (Grid 12) := box27034_0_gram143_run0Rows.map Grid.ofRows
private theorem box27034_0_gram143_run0_eq : (box27034_0_gram142_left.bind (run row27034Orientation.signs 6 0x4296926464b042b0b460b260)) = box27034_0_gram143_run0 := by decide +kernel

private theorem box27034_0_gram143_run : box27034_0_gram142_left.bind (run row27034Orientation.signs 6 0x4296926464b042b0b460b260) = box27034_0_gram143_run0 :=
  box27034_0_gram143_run0_eq

def box27034_0_gram143 : Tree 12 := .close 6 0x4296926464b042b0b460b260
private theorem box27034_0_gram143_checked : box27034_0_gram143.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram142_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram143_run (by decide +kernel)

private def box27034_0_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram142_right.bind (run row27034Orientation.signs 5 0x631090b6b26061406120))).map Grid.toRows)
private def box27034_0_gram144_run0 : Option (Grid 12) := box27034_0_gram144_run0Rows.map Grid.ofRows
private theorem box27034_0_gram144_run0_eq : (box27034_0_gram142_right.bind (run row27034Orientation.signs 5 0x631090b6b26061406120)) = box27034_0_gram144_run0 := by decide +kernel

private theorem box27034_0_gram144_run : box27034_0_gram142_right.bind (run row27034Orientation.signs 5 0x631090b6b26061406120) = box27034_0_gram144_run0 :=
  box27034_0_gram144_run0_eq

private def box27034_0_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram144_run0 0 0 4 6 (-132702028681120) false).map Grid.toRows)
private def box27034_0_gram144_left : Option (Grid 12) := box27034_0_gram144_leftRows.map Grid.ofRows
private theorem box27034_0_gram144_left_eq : splitChild? row27034Orientation.signs box27034_0_gram144_run0 0 0 4 6 (-132702028681120) false = box27034_0_gram144_left := by decide +kernel

private def box27034_0_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram144_run0 0 0 4 6 (-132702028681120) true).map Grid.toRows)
private def box27034_0_gram144_right : Option (Grid 12) := box27034_0_gram144_rightRows.map Grid.ofRows
private theorem box27034_0_gram144_right_eq : splitChild? row27034Orientation.signs box27034_0_gram144_run0 0 0 4 6 (-132702028681120) true = box27034_0_gram144_right := by decide +kernel

private def box27034_0_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram144_left.bind (run row27034Orientation.signs 4 0x4296926442b0b460))).map Grid.toRows)
private def box27034_0_gram145_run0 : Option (Grid 12) := box27034_0_gram145_run0Rows.map Grid.ofRows
private theorem box27034_0_gram145_run0_eq : (box27034_0_gram144_left.bind (run row27034Orientation.signs 4 0x4296926442b0b460)) = box27034_0_gram145_run0 := by decide +kernel

private theorem box27034_0_gram145_run : box27034_0_gram144_left.bind (run row27034Orientation.signs 4 0x4296926442b0b460) = box27034_0_gram145_run0 :=
  box27034_0_gram145_run0_eq

def box27034_0_gram145 : Tree 12 := .close 4 0x4296926442b0b460
private theorem box27034_0_gram145_checked : box27034_0_gram145.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram144_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram145_run (by decide +kernel)

private def box27034_0_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram144_right.bind (run row27034Orientation.signs 6 0x30949364906464b0b4606340))).map Grid.toRows)
private def box27034_0_gram146_run0 : Option (Grid 12) := box27034_0_gram146_run0Rows.map Grid.ofRows
private theorem box27034_0_gram146_run0_eq : (box27034_0_gram144_right.bind (run row27034Orientation.signs 6 0x30949364906464b0b4606340)) = box27034_0_gram146_run0 := by decide +kernel

private theorem box27034_0_gram146_run : box27034_0_gram144_right.bind (run row27034Orientation.signs 6 0x30949364906464b0b4606340) = box27034_0_gram146_run0 :=
  box27034_0_gram146_run0_eq

def box27034_0_gram146 : Tree 12 := .close 6 0x30949364906464b0b4606340
private theorem box27034_0_gram146_checked : box27034_0_gram146.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram144_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram146_run (by decide +kernel)

def box27034_0_gram144 : Tree 12 := .split 5 0x631090b6b26061406120 4 6 (-132702028681120) box27034_0_gram145 box27034_0_gram146
private theorem box27034_0_gram144_checked : box27034_0_gram144.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram142_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram144_run box27034_0_gram144_left_eq box27034_0_gram144_right_eq box27034_0_gram145_checked box27034_0_gram146_checked

def box27034_0_gram142 : Tree 12 := .split 1 0xb410 0 6 (85065168438236) box27034_0_gram143 box27034_0_gram144
private theorem box27034_0_gram142_checked : box27034_0_gram142.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram141_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram142_run box27034_0_gram142_left_eq box27034_0_gram142_right_eq box27034_0_gram143_checked box27034_0_gram144_checked

private def box27034_0_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram141_right.bind (run row27034Orientation.signs 3 0x321021b0b260))).map Grid.toRows)
private def box27034_0_gram147_run0 : Option (Grid 12) := box27034_0_gram147_run0Rows.map Grid.ofRows
private theorem box27034_0_gram147_run0_eq : (box27034_0_gram141_right.bind (run row27034Orientation.signs 3 0x321021b0b260)) = box27034_0_gram147_run0 := by decide +kernel

private theorem box27034_0_gram147_run : box27034_0_gram141_right.bind (run row27034Orientation.signs 3 0x321021b0b260) = box27034_0_gram147_run0 :=
  box27034_0_gram147_run0_eq

private def box27034_0_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram147_run0 0 0 0 6 (85065168438236) false).map Grid.toRows)
private def box27034_0_gram147_left : Option (Grid 12) := box27034_0_gram147_leftRows.map Grid.ofRows
private theorem box27034_0_gram147_left_eq : splitChild? row27034Orientation.signs box27034_0_gram147_run0 0 0 0 6 (85065168438236) false = box27034_0_gram147_left := by decide +kernel

private def box27034_0_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram147_run0 0 0 0 6 (85065168438236) true).map Grid.toRows)
private def box27034_0_gram147_right : Option (Grid 12) := box27034_0_gram147_rightRows.map Grid.ofRows
private theorem box27034_0_gram147_right_eq : splitChild? row27034Orientation.signs box27034_0_gram147_run0 0 0 0 6 (85065168438236) true = box27034_0_gram147_right := by decide +kernel

private def box27034_0_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram147_left.bind (run row27034Orientation.signs 5 0x42b0423121b0b2604260))).map Grid.toRows)
private def box27034_0_gram148_run0 : Option (Grid 12) := box27034_0_gram148_run0Rows.map Grid.ofRows
private theorem box27034_0_gram148_run0_eq : (box27034_0_gram147_left.bind (run row27034Orientation.signs 5 0x42b0423121b0b2604260)) = box27034_0_gram148_run0 := by decide +kernel

private theorem box27034_0_gram148_run : box27034_0_gram147_left.bind (run row27034Orientation.signs 5 0x42b0423121b0b2604260) = box27034_0_gram148_run0 :=
  box27034_0_gram148_run0_eq

private def box27034_0_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram148_run0 0 0 4 6 (-132702028681120) false).map Grid.toRows)
private def box27034_0_gram148_left : Option (Grid 12) := box27034_0_gram148_leftRows.map Grid.ofRows
private theorem box27034_0_gram148_left_eq : splitChild? row27034Orientation.signs box27034_0_gram148_run0 0 0 4 6 (-132702028681120) false = box27034_0_gram148_left := by decide +kernel

private def box27034_0_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram148_run0 0 0 4 6 (-132702028681120) true).map Grid.toRows)
private def box27034_0_gram148_right : Option (Grid 12) := box27034_0_gram148_rightRows.map Grid.ofRows
private theorem box27034_0_gram148_right_eq : splitChild? row27034Orientation.signs box27034_0_gram148_run0 0 0 4 6 (-132702028681120) true = box27034_0_gram148_right := by decide +kernel

private def box27034_0_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram148_left.bind (run row27034Orientation.signs 4 0x642042b6b4964260))).map Grid.toRows)
private def box27034_0_gram149_run0 : Option (Grid 12) := box27034_0_gram149_run0Rows.map Grid.ofRows
private theorem box27034_0_gram149_run0_eq : (box27034_0_gram148_left.bind (run row27034Orientation.signs 4 0x642042b6b4964260)) = box27034_0_gram149_run0 := by decide +kernel

private theorem box27034_0_gram149_run : box27034_0_gram148_left.bind (run row27034Orientation.signs 4 0x642042b6b4964260) = box27034_0_gram149_run0 :=
  box27034_0_gram149_run0_eq

def box27034_0_gram149 : Tree 12 := .close 4 0x642042b6b4964260
private theorem box27034_0_gram149_checked : box27034_0_gram149.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram148_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram149_run (by decide +kernel)

private def box27034_0_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram148_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_0_gram150_run0 : Option (Grid 12) := box27034_0_gram150_run0Rows.map Grid.ofRows
private theorem box27034_0_gram150_run0_eq : (box27034_0_gram148_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_0_gram150_run0 := by decide +kernel

private theorem box27034_0_gram150_run : box27034_0_gram148_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_0_gram150_run0 :=
  box27034_0_gram150_run0_eq

def box27034_0_gram150 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_0_gram150_checked : box27034_0_gram150.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram148_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram150_run (by decide +kernel)

def box27034_0_gram148 : Tree 12 := .split 5 0x42b0423121b0b2604260 4 6 (-132702028681120) box27034_0_gram149 box27034_0_gram150
private theorem box27034_0_gram148_checked : box27034_0_gram148.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram147_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram148_run box27034_0_gram148_left_eq box27034_0_gram148_right_eq box27034_0_gram149_checked box27034_0_gram150_checked

private def box27034_0_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram147_right.bind (run row27034Orientation.signs 5 0xb310631090b661406120))).map Grid.toRows)
private def box27034_0_gram151_run0 : Option (Grid 12) := box27034_0_gram151_run0Rows.map Grid.ofRows
private theorem box27034_0_gram151_run0_eq : (box27034_0_gram147_right.bind (run row27034Orientation.signs 5 0xb310631090b661406120)) = box27034_0_gram151_run0 := by decide +kernel

private theorem box27034_0_gram151_run : box27034_0_gram147_right.bind (run row27034Orientation.signs 5 0xb310631090b661406120) = box27034_0_gram151_run0 :=
  box27034_0_gram151_run0_eq

private def box27034_0_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram151_run0 0 0 4 6 (-132702028681120) false).map Grid.toRows)
private def box27034_0_gram151_left : Option (Grid 12) := box27034_0_gram151_leftRows.map Grid.ofRows
private theorem box27034_0_gram151_left_eq : splitChild? row27034Orientation.signs box27034_0_gram151_run0 0 0 4 6 (-132702028681120) false = box27034_0_gram151_left := by decide +kernel

private def box27034_0_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram151_run0 0 0 4 6 (-132702028681120) true).map Grid.toRows)
private def box27034_0_gram151_right : Option (Grid 12) := box27034_0_gram151_rightRows.map Grid.ofRows
private theorem box27034_0_gram151_right_eq : splitChild? row27034Orientation.signs box27034_0_gram151_run0 0 0 4 6 (-132702028681120) true = box27034_0_gram151_right := by decide +kernel

private def box27034_0_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram151_left.bind (run row27034Orientation.signs 8 0x31909360634091406394936490646340))).map Grid.toRows)
private def box27034_0_gram152_run0 : Option (Grid 12) := box27034_0_gram152_run0Rows.map Grid.ofRows
private theorem box27034_0_gram152_run0_eq : (box27034_0_gram151_left.bind (run row27034Orientation.signs 8 0x31909360634091406394936490646340)) = box27034_0_gram152_run0 := by decide +kernel

private theorem box27034_0_gram152_run : box27034_0_gram151_left.bind (run row27034Orientation.signs 8 0x31909360634091406394936490646340) = box27034_0_gram152_run0 :=
  box27034_0_gram152_run0_eq

def box27034_0_gram152 : Tree 12 := .close 8 0x31909360634091406394936490646340
private theorem box27034_0_gram152_checked : box27034_0_gram152.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram151_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram152_run (by decide +kernel)

private def box27034_0_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram151_right.bind (run row27034Orientation.signs 3 0xb064b4636340))).map Grid.toRows)
private def box27034_0_gram153_run0 : Option (Grid 12) := box27034_0_gram153_run0Rows.map Grid.ofRows
private theorem box27034_0_gram153_run0_eq : (box27034_0_gram151_right.bind (run row27034Orientation.signs 3 0xb064b4636340)) = box27034_0_gram153_run0 := by decide +kernel

private theorem box27034_0_gram153_run : box27034_0_gram151_right.bind (run row27034Orientation.signs 3 0xb064b4636340) = box27034_0_gram153_run0 :=
  box27034_0_gram153_run0_eq

def box27034_0_gram153 : Tree 12 := .close 3 0xb064b4636340
private theorem box27034_0_gram153_checked : box27034_0_gram153.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram151_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram153_run (by decide +kernel)

def box27034_0_gram151 : Tree 12 := .split 5 0xb310631090b661406120 4 6 (-132702028681120) box27034_0_gram152 box27034_0_gram153
private theorem box27034_0_gram151_checked : box27034_0_gram151.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram147_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram151_run box27034_0_gram151_left_eq box27034_0_gram151_right_eq box27034_0_gram152_checked box27034_0_gram153_checked

def box27034_0_gram147 : Tree 12 := .split 3 0x321021b0b260 0 6 (85065168438236) box27034_0_gram148 box27034_0_gram151
private theorem box27034_0_gram147_checked : box27034_0_gram147.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram141_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram147_run box27034_0_gram147_left_eq box27034_0_gram147_right_eq box27034_0_gram148_checked box27034_0_gram151_checked

def box27034_0_gram141 : Tree 12 := .split 0 0x0 0 11 (84448679934301) box27034_0_gram142 box27034_0_gram147
private theorem box27034_0_gram141_checked : box27034_0_gram141.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram125_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram141_run box27034_0_gram141_left_eq box27034_0_gram141_right_eq box27034_0_gram142_checked box27034_0_gram147_checked

def box27034_0_gram125 : Tree 12 := .split 0 0x0 4 6 (-156520458802562) box27034_0_gram126 box27034_0_gram141
private theorem box27034_0_gram125_checked : box27034_0_gram125.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram105_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram125_run box27034_0_gram125_left_eq box27034_0_gram125_right_eq box27034_0_gram126_checked box27034_0_gram141_checked

def box27034_0_gram105 : Tree 12 := .split 0 0x0 0 6 (61246738316794) box27034_0_gram106 box27034_0_gram125
private theorem box27034_0_gram105_checked : box27034_0_gram105.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram87_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram105_run box27034_0_gram105_left_eq box27034_0_gram105_right_eq box27034_0_gram106_checked box27034_0_gram125_checked

def box27034_0_gram87 : Tree 12 := .split 1 0xb496 0 11 (60506952112072) box27034_0_gram88 box27034_0_gram105
private theorem box27034_0_gram87_checked : box27034_0_gram87.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram86_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram87_run box27034_0_gram87_left_eq box27034_0_gram87_right_eq box27034_0_gram88_checked box27034_0_gram105_checked

private theorem box27034_0_gram154_run : box27034_0_gram86_right.bind (run row27034Orientation.signs 0 0x0) = box27034_0_gram86_right :=
  run_from_zero row27034Orientation.signs 0 box27034_0_gram86_right

private def box27034_0_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram86_right 0 0 0 11 (60506952112072) false).map Grid.toRows)
private def box27034_0_gram154_left : Option (Grid 12) := box27034_0_gram154_leftRows.map Grid.ofRows
private theorem box27034_0_gram154_left_eq : splitChild? row27034Orientation.signs box27034_0_gram86_right 0 0 0 11 (60506952112072) false = box27034_0_gram154_left := by decide +kernel

private def box27034_0_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram86_right 0 0 0 11 (60506952112072) true).map Grid.toRows)
private def box27034_0_gram154_right : Option (Grid 12) := box27034_0_gram154_rightRows.map Grid.ofRows
private theorem box27034_0_gram154_right_eq : splitChild? row27034Orientation.signs box27034_0_gram86_right 0 0 0 11 (60506952112072) true = box27034_0_gram154_right := by decide +kernel

private def box27034_0_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram154_left.bind (run row27034Orientation.signs 2 0xb430b310))).map Grid.toRows)
private def box27034_0_gram155_run0 : Option (Grid 12) := box27034_0_gram155_run0Rows.map Grid.ofRows
private theorem box27034_0_gram155_run0_eq : (box27034_0_gram154_left.bind (run row27034Orientation.signs 2 0xb430b310)) = box27034_0_gram155_run0 := by decide +kernel

private theorem box27034_0_gram155_run : box27034_0_gram154_left.bind (run row27034Orientation.signs 2 0xb430b310) = box27034_0_gram155_run0 :=
  box27034_0_gram155_run0_eq

private def box27034_0_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram155_run0 0 0 0 6 (61246738316794) false).map Grid.toRows)
private def box27034_0_gram155_left : Option (Grid 12) := box27034_0_gram155_leftRows.map Grid.ofRows
private theorem box27034_0_gram155_left_eq : splitChild? row27034Orientation.signs box27034_0_gram155_run0 0 0 0 6 (61246738316794) false = box27034_0_gram155_left := by decide +kernel

private def box27034_0_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram155_run0 0 0 0 6 (61246738316794) true).map Grid.toRows)
private def box27034_0_gram155_right : Option (Grid 12) := box27034_0_gram155_rightRows.map Grid.ofRows
private theorem box27034_0_gram155_right_eq : splitChild? row27034Orientation.signs box27034_0_gram155_run0 0 0 0 6 (61246738316794) true = box27034_0_gram155_right := by decide +kernel

private def box27034_0_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram155_left.bind (run row27034Orientation.signs 17 0xb054504154b0b4605460b41050b1b1606140614363406310614365b0634061406320))).map Grid.toRows)
private def box27034_0_gram156_run0 : Option (Grid 12) := box27034_0_gram156_run0Rows.map Grid.ofRows
private theorem box27034_0_gram156_run0_eq : (box27034_0_gram155_left.bind (run row27034Orientation.signs 17 0xb054504154b0b4605460b41050b1b1606140614363406310614365b0634061406320)) = box27034_0_gram156_run0 := by decide +kernel

private theorem box27034_0_gram156_run : box27034_0_gram155_left.bind (run row27034Orientation.signs 17 0xb054504154b0b4605460b41050b1b1606140614363406310614365b0634061406320) = box27034_0_gram156_run0 :=
  box27034_0_gram156_run0_eq

def box27034_0_gram156 : Tree 12 := .close 17 0xb054504154b0b4605460b41050b1b1606140614363406310614365b0634061406320
private theorem box27034_0_gram156_checked : box27034_0_gram156.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram155_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram156_run (by decide +kernel)

private def box27034_0_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram155_right.bind (run row27034Orientation.signs 1 0x6320))).map Grid.toRows)
private def box27034_0_gram157_run0 : Option (Grid 12) := box27034_0_gram157_run0Rows.map Grid.ofRows
private theorem box27034_0_gram157_run0_eq : (box27034_0_gram155_right.bind (run row27034Orientation.signs 1 0x6320)) = box27034_0_gram157_run0 := by decide +kernel

private theorem box27034_0_gram157_run : box27034_0_gram155_right.bind (run row27034Orientation.signs 1 0x6320) = box27034_0_gram157_run0 :=
  box27034_0_gram157_run0_eq

private def box27034_0_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram157_run0 0 0 4 6 (-61246738316794) false).map Grid.toRows)
private def box27034_0_gram157_left : Option (Grid 12) := box27034_0_gram157_leftRows.map Grid.ofRows
private theorem box27034_0_gram157_left_eq : splitChild? row27034Orientation.signs box27034_0_gram157_run0 0 0 4 6 (-61246738316794) false = box27034_0_gram157_left := by decide +kernel

private def box27034_0_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram157_run0 0 0 4 6 (-61246738316794) true).map Grid.toRows)
private def box27034_0_gram157_right : Option (Grid 12) := box27034_0_gram157_rightRows.map Grid.ofRows
private theorem box27034_0_gram157_right_eq : splitChild? row27034Orientation.signs box27034_0_gram157_run0 0 0 4 6 (-61246738316794) true = box27034_0_gram157_right := by decide +kernel

private def box27034_0_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram157_left.bind (run row27034Orientation.signs 19 0x40b5504154b050b1b460b1606140b4636143634063106143631061436310b496614363406140))).map Grid.toRows)
private def box27034_0_gram158_run0 : Option (Grid 12) := box27034_0_gram158_run0Rows.map Grid.ofRows
private theorem box27034_0_gram158_run0_eq : (box27034_0_gram157_left.bind (run row27034Orientation.signs 19 0x40b5504154b050b1b460b1606140b4636143634063106143631061436310b496614363406140)) = box27034_0_gram158_run0 := by decide +kernel

private theorem box27034_0_gram158_run : box27034_0_gram157_left.bind (run row27034Orientation.signs 19 0x40b5504154b050b1b460b1606140b4636143634063106143631061436310b496614363406140) = box27034_0_gram158_run0 :=
  box27034_0_gram158_run0_eq

def box27034_0_gram158 : Tree 12 := .close 19 0x40b5504154b050b1b460b1606140b4636143634063106143631061436310b496614363406140
private theorem box27034_0_gram158_checked : box27034_0_gram158.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram157_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram158_run (by decide +kernel)

private def box27034_0_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram157_right.bind (run row27034Orientation.signs 10 0xb150b14050b45061b460b1606140b46361436340))).map Grid.toRows)
private def box27034_0_gram159_run0 : Option (Grid 12) := box27034_0_gram159_run0Rows.map Grid.ofRows
private theorem box27034_0_gram159_run0_eq : (box27034_0_gram157_right.bind (run row27034Orientation.signs 10 0xb150b14050b45061b460b1606140b46361436340)) = box27034_0_gram159_run0 := by decide +kernel

private theorem box27034_0_gram159_run : box27034_0_gram157_right.bind (run row27034Orientation.signs 10 0xb150b14050b45061b460b1606140b46361436340) = box27034_0_gram159_run0 :=
  box27034_0_gram159_run0_eq

def box27034_0_gram159 : Tree 12 := .close 10 0xb150b14050b45061b460b1606140b46361436340
private theorem box27034_0_gram159_checked : box27034_0_gram159.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram157_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram159_run (by decide +kernel)

def box27034_0_gram157 : Tree 12 := .split 1 0x6320 4 6 (-61246738316794) box27034_0_gram158 box27034_0_gram159
private theorem box27034_0_gram157_checked : box27034_0_gram157.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram155_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram157_run box27034_0_gram157_left_eq box27034_0_gram157_right_eq box27034_0_gram158_checked box27034_0_gram159_checked

def box27034_0_gram155 : Tree 12 := .split 2 0xb430b310 0 6 (61246738316794) box27034_0_gram156 box27034_0_gram157
private theorem box27034_0_gram155_checked : box27034_0_gram155.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram154_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram155_run box27034_0_gram155_left_eq box27034_0_gram155_right_eq box27034_0_gram156_checked box27034_0_gram157_checked

private def box27034_0_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram154_right.bind (run row27034Orientation.signs 2 0xb430b310))).map Grid.toRows)
private def box27034_0_gram160_run0 : Option (Grid 12) := box27034_0_gram160_run0Rows.map Grid.ofRows
private theorem box27034_0_gram160_run0_eq : (box27034_0_gram154_right.bind (run row27034Orientation.signs 2 0xb430b310)) = box27034_0_gram160_run0 := by decide +kernel

private theorem box27034_0_gram160_run : box27034_0_gram154_right.bind (run row27034Orientation.signs 2 0xb430b310) = box27034_0_gram160_run0 :=
  box27034_0_gram160_run0_eq

private def box27034_0_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram160_run0 0 0 0 6 (61246738316794) false).map Grid.toRows)
private def box27034_0_gram160_left : Option (Grid 12) := box27034_0_gram160_leftRows.map Grid.ofRows
private theorem box27034_0_gram160_left_eq : splitChild? row27034Orientation.signs box27034_0_gram160_run0 0 0 0 6 (61246738316794) false = box27034_0_gram160_left := by decide +kernel

private def box27034_0_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram160_run0 0 0 0 6 (61246738316794) true).map Grid.toRows)
private def box27034_0_gram160_right : Option (Grid 12) := box27034_0_gram160_rightRows.map Grid.ofRows
private theorem box27034_0_gram160_right_eq : splitChild? row27034Orientation.signs box27034_0_gram160_run0 0 0 0 6 (61246738316794) true = box27034_0_gram160_right := by decide +kernel

private def box27034_0_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram160_left.bind (run row27034Orientation.signs 17 0xb054b04354b0b460b4635061b3406140b463614363406310614365b061b063406320))).map Grid.toRows)
private def box27034_0_gram161_run0 : Option (Grid 12) := box27034_0_gram161_run0Rows.map Grid.ofRows
private theorem box27034_0_gram161_run0_eq : (box27034_0_gram160_left.bind (run row27034Orientation.signs 17 0xb054b04354b0b460b4635061b3406140b463614363406310614365b061b063406320)) = box27034_0_gram161_run0 := by decide +kernel

private theorem box27034_0_gram161_run : box27034_0_gram160_left.bind (run row27034Orientation.signs 17 0xb054b04354b0b460b4635061b3406140b463614363406310614365b061b063406320) = box27034_0_gram161_run0 :=
  box27034_0_gram161_run0_eq

def box27034_0_gram161 : Tree 12 := .close 17 0xb054b04354b0b460b4635061b3406140b463614363406310614365b061b063406320
private theorem box27034_0_gram161_checked : box27034_0_gram161.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram160_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram161_run (by decide +kernel)

private def box27034_0_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram160_right.bind (run row27034Orientation.signs 1 0x6320))).map Grid.toRows)
private def box27034_0_gram162_run0 : Option (Grid 12) := box27034_0_gram162_run0Rows.map Grid.ofRows
private theorem box27034_0_gram162_run0_eq : (box27034_0_gram160_right.bind (run row27034Orientation.signs 1 0x6320)) = box27034_0_gram162_run0 := by decide +kernel

private theorem box27034_0_gram162_run : box27034_0_gram160_right.bind (run row27034Orientation.signs 1 0x6320) = box27034_0_gram162_run0 :=
  box27034_0_gram162_run0_eq

private def box27034_0_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram162_run0 0 0 4 6 (-61246738316794) false).map Grid.toRows)
private def box27034_0_gram162_left : Option (Grid 12) := box27034_0_gram162_leftRows.map Grid.ofRows
private theorem box27034_0_gram162_left_eq : splitChild? row27034Orientation.signs box27034_0_gram162_run0 0 0 4 6 (-61246738316794) false = box27034_0_gram162_left := by decide +kernel

private def box27034_0_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram162_run0 0 0 4 6 (-61246738316794) true).map Grid.toRows)
private def box27034_0_gram162_right : Option (Grid 12) := box27034_0_gram162_rightRows.map Grid.ofRows
private theorem box27034_0_gram162_right_eq : splitChild? row27034Orientation.signs box27034_0_gram162_run0 0 0 4 6 (-61246738316794) true = box27034_0_gram162_right := by decide +kernel

private def box27034_0_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram162_left.bind (run row27034Orientation.signs 21 0xb054b043504154b0b460b04350b1b460b1606140b4636143634063106143631061436310614363406140))).map Grid.toRows)
private def box27034_0_gram163_run0 : Option (Grid 12) := box27034_0_gram163_run0Rows.map Grid.ofRows
private theorem box27034_0_gram163_run0_eq : (box27034_0_gram162_left.bind (run row27034Orientation.signs 21 0xb054b043504154b0b460b04350b1b460b1606140b4636143634063106143631061436310614363406140)) = box27034_0_gram163_run0 := by decide +kernel

private theorem box27034_0_gram163_run : box27034_0_gram162_left.bind (run row27034Orientation.signs 21 0xb054b043504154b0b460b04350b1b460b1606140b4636143634063106143631061436310614363406140) = box27034_0_gram163_run0 :=
  box27034_0_gram163_run0_eq

def box27034_0_gram163 : Tree 12 := .close 21 0xb054b043504154b0b460b04350b1b460b1606140b4636143634063106143631061436310614363406140
private theorem box27034_0_gram163_checked : box27034_0_gram163.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram162_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram163_run (by decide +kernel)

private def box27034_0_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram162_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_0_gram164_run0 : Option (Grid 12) := box27034_0_gram164_run0Rows.map Grid.ofRows
private theorem box27034_0_gram164_run0_eq : (box27034_0_gram162_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_0_gram164_run0 := by decide +kernel

private theorem box27034_0_gram164_run : box27034_0_gram162_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_0_gram164_run0 :=
  box27034_0_gram164_run0_eq

def box27034_0_gram164 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_0_gram164_checked : box27034_0_gram164.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram162_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram164_run (by decide +kernel)

def box27034_0_gram162 : Tree 12 := .split 1 0x6320 4 6 (-61246738316794) box27034_0_gram163 box27034_0_gram164
private theorem box27034_0_gram162_checked : box27034_0_gram162.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram160_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram162_run box27034_0_gram162_left_eq box27034_0_gram162_right_eq box27034_0_gram163_checked box27034_0_gram164_checked

def box27034_0_gram160 : Tree 12 := .split 2 0xb430b310 0 6 (61246738316794) box27034_0_gram161 box27034_0_gram162
private theorem box27034_0_gram160_checked : box27034_0_gram160.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram154_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram160_run box27034_0_gram160_left_eq box27034_0_gram160_right_eq box27034_0_gram161_checked box27034_0_gram162_checked

def box27034_0_gram154 : Tree 12 := .split 0 0x0 0 11 (60506952112072) box27034_0_gram155 box27034_0_gram160
private theorem box27034_0_gram154_checked : box27034_0_gram154.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram86_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram154_run box27034_0_gram154_left_eq box27034_0_gram154_right_eq box27034_0_gram155_checked box27034_0_gram160_checked

def box27034_0_gram86 : Tree 12 := .split 0 0x0 4 6 (-108883598559678) box27034_0_gram87 box27034_0_gram154
theorem box27034_0_gram86_checked : box27034_0_gram86.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram85_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram86_run box27034_0_gram86_left_eq box27034_0_gram86_right_eq box27034_0_gram87_checked box27034_0_gram154_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
