module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box01.Bounds

/-! # Gram checks for row 27034 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_1_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram89_left.bind (run row27034Orientation.signs 1 0x6320))).map Grid.toRows)
private def box27034_1_gram90_run0 : Option (Grid 12) := box27034_1_gram90_run0Rows.map Grid.ofRows
private theorem box27034_1_gram90_run0_eq : (box27034_1_gram89_left.bind (run row27034Orientation.signs 1 0x6320)) = box27034_1_gram90_run0 := by decide +kernel

private theorem box27034_1_gram90_run : box27034_1_gram89_left.bind (run row27034Orientation.signs 1 0x6320) = box27034_1_gram90_run0 :=
  box27034_1_gram90_run0_eq

private def box27034_1_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram90_run0 0 0 4 6 (-109603744591010) false).map Grid.toRows)
private def box27034_1_gram90_left : Option (Grid 12) := box27034_1_gram90_leftRows.map Grid.ofRows
private theorem box27034_1_gram90_left_eq : splitChild? row27034Orientation.signs box27034_1_gram90_run0 0 0 4 6 (-109603744591010) false = box27034_1_gram90_left := by decide +kernel

private def box27034_1_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram90_run0 0 0 4 6 (-109603744591010) true).map Grid.toRows)
private def box27034_1_gram90_right : Option (Grid 12) := box27034_1_gram90_rightRows.map Grid.ofRows
private theorem box27034_1_gram90_right_eq : splitChild? row27034Orientation.signs box27034_1_gram90_run0 0 0 4 6 (-109603744591010) true = box27034_1_gram90_right := by decide +kernel

private def box27034_1_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram90_left.bind (run row27034Orientation.signs 1 0xb496))).map Grid.toRows)
private def box27034_1_gram91_run0 : Option (Grid 12) := box27034_1_gram91_run0Rows.map Grid.ofRows
private theorem box27034_1_gram91_run0_eq : (box27034_1_gram90_left.bind (run row27034Orientation.signs 1 0xb496)) = box27034_1_gram91_run0 := by decide +kernel

private theorem box27034_1_gram91_run : box27034_1_gram90_left.bind (run row27034Orientation.signs 1 0xb496) = box27034_1_gram91_run0 :=
  box27034_1_gram91_run0_eq

private def box27034_1_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram91_run0 0 0 0 11 (61158944150461) false).map Grid.toRows)
private def box27034_1_gram91_left : Option (Grid 12) := box27034_1_gram91_leftRows.map Grid.ofRows
private theorem box27034_1_gram91_left_eq : splitChild? row27034Orientation.signs box27034_1_gram91_run0 0 0 0 11 (61158944150461) false = box27034_1_gram91_left := by decide +kernel

private def box27034_1_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram91_run0 0 0 0 11 (61158944150461) true).map Grid.toRows)
private def box27034_1_gram91_right : Option (Grid 12) := box27034_1_gram91_rightRows.map Grid.ofRows
private theorem box27034_1_gram91_right_eq : splitChild? row27034Orientation.signs box27034_1_gram91_run0 0 0 0 11 (61158944150461) true = box27034_1_gram91_right := by decide +kernel

private def box27034_1_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram91_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_1_gram92_run0 : Option (Grid 12) := box27034_1_gram92_run0Rows.map Grid.ofRows
private theorem box27034_1_gram92_run0_eq : (box27034_1_gram91_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_1_gram92_run0 := by decide +kernel

private theorem box27034_1_gram92_run : box27034_1_gram91_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_1_gram92_run0 :=
  box27034_1_gram92_run0_eq

private def box27034_1_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram92_run0 0 0 0 6 (62142239410324) false).map Grid.toRows)
private def box27034_1_gram92_left : Option (Grid 12) := box27034_1_gram92_leftRows.map Grid.ofRows
private theorem box27034_1_gram92_left_eq : splitChild? row27034Orientation.signs box27034_1_gram92_run0 0 0 0 6 (62142239410324) false = box27034_1_gram92_left := by decide +kernel

private def box27034_1_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram92_run0 0 0 0 6 (62142239410324) true).map Grid.toRows)
private def box27034_1_gram92_right : Option (Grid 12) := box27034_1_gram92_rightRows.map Grid.ofRows
private theorem box27034_1_gram92_right_eq : splitChild? row27034Orientation.signs box27034_1_gram92_run0 0 0 0 6 (62142239410324) true = box27034_1_gram92_right := by decide +kernel

private def box27034_1_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram92_left.bind (run row27034Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box27034_1_gram93_run0 : Option (Grid 12) := box27034_1_gram93_run0Rows.map Grid.ofRows
private theorem box27034_1_gram93_run0_eq : (box27034_1_gram92_left.bind (run row27034Orientation.signs 1 0x90b6)) = box27034_1_gram93_run0 := by decide +kernel

private theorem box27034_1_gram93_run : box27034_1_gram92_left.bind (run row27034Orientation.signs 1 0x90b6) = box27034_1_gram93_run0 :=
  box27034_1_gram93_run0_eq

private def box27034_1_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram93_run0 0 0 4 6 (-157065249771695) false).map Grid.toRows)
private def box27034_1_gram93_left : Option (Grid 12) := box27034_1_gram93_leftRows.map Grid.ofRows
private theorem box27034_1_gram93_left_eq : splitChild? row27034Orientation.signs box27034_1_gram93_run0 0 0 4 6 (-157065249771695) false = box27034_1_gram93_left := by decide +kernel

private def box27034_1_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram93_run0 0 0 4 6 (-157065249771695) true).map Grid.toRows)
private def box27034_1_gram93_right : Option (Grid 12) := box27034_1_gram93_rightRows.map Grid.ofRows
private theorem box27034_1_gram93_right_eq : splitChild? row27034Orientation.signs box27034_1_gram93_run0 0 0 4 6 (-157065249771695) true = box27034_1_gram93_right := by decide +kernel

private def box27034_1_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram93_left.bind (run row27034Orientation.signs 4 0xb496b940b496b460))).map Grid.toRows)
private def box27034_1_gram94_run0 : Option (Grid 12) := box27034_1_gram94_run0Rows.map Grid.ofRows
private theorem box27034_1_gram94_run0_eq : (box27034_1_gram93_left.bind (run row27034Orientation.signs 4 0xb496b940b496b460)) = box27034_1_gram94_run0 := by decide +kernel

private theorem box27034_1_gram94_run : box27034_1_gram93_left.bind (run row27034Orientation.signs 4 0xb496b940b496b460) = box27034_1_gram94_run0 :=
  box27034_1_gram94_run0_eq

def box27034_1_gram94 : Tree 12 := .close 4 0xb496b940b496b460
private theorem box27034_1_gram94_checked : box27034_1_gram94.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram93_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram94_run (by decide +kernel)

private def box27034_1_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram93_right.bind (run row27034Orientation.signs 6 0xb64064b9b496b96464b0b460))).map Grid.toRows)
private def box27034_1_gram95_run0 : Option (Grid 12) := box27034_1_gram95_run0Rows.map Grid.ofRows
private theorem box27034_1_gram95_run0_eq : (box27034_1_gram93_right.bind (run row27034Orientation.signs 6 0xb64064b9b496b96464b0b460)) = box27034_1_gram95_run0 := by decide +kernel

private theorem box27034_1_gram95_run : box27034_1_gram93_right.bind (run row27034Orientation.signs 6 0xb64064b9b496b96464b0b460) = box27034_1_gram95_run0 :=
  box27034_1_gram95_run0_eq

def box27034_1_gram95 : Tree 12 := .close 6 0xb64064b9b496b96464b0b460
private theorem box27034_1_gram95_checked : box27034_1_gram95.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram93_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram95_run (by decide +kernel)

def box27034_1_gram93 : Tree 12 := .split 1 0x90b6 4 6 (-157065249771695) box27034_1_gram94 box27034_1_gram95
private theorem box27034_1_gram93_checked : box27034_1_gram93.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram92_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram93_run box27034_1_gram93_left_eq box27034_1_gram93_right_eq box27034_1_gram94_checked box27034_1_gram95_checked

private theorem box27034_1_gram96_run : box27034_1_gram92_right.bind (run row27034Orientation.signs 0 0x0) = box27034_1_gram92_right :=
  run_from_zero row27034Orientation.signs 0 box27034_1_gram92_right

private def box27034_1_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram92_right 0 0 4 6 (-157065249771695) false).map Grid.toRows)
private def box27034_1_gram96_left : Option (Grid 12) := box27034_1_gram96_leftRows.map Grid.ofRows
private theorem box27034_1_gram96_left_eq : splitChild? row27034Orientation.signs box27034_1_gram92_right 0 0 4 6 (-157065249771695) false = box27034_1_gram96_left := by decide +kernel

private def box27034_1_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram92_right 0 0 4 6 (-157065249771695) true).map Grid.toRows)
private def box27034_1_gram96_right : Option (Grid 12) := box27034_1_gram96_rightRows.map Grid.ofRows
private theorem box27034_1_gram96_right_eq : splitChild? row27034Orientation.signs box27034_1_gram92_right 0 0 4 6 (-157065249771695) true = box27034_1_gram96_right := by decide +kernel

private def box27034_1_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram96_left.bind (run row27034Orientation.signs 1 0xb496))).map Grid.toRows)
private def box27034_1_gram97_run0 : Option (Grid 12) := box27034_1_gram97_run0Rows.map Grid.ofRows
private theorem box27034_1_gram97_run0_eq : (box27034_1_gram96_left.bind (run row27034Orientation.signs 1 0xb496)) = box27034_1_gram97_run0 := by decide +kernel

private theorem box27034_1_gram97_run : box27034_1_gram96_left.bind (run row27034Orientation.signs 1 0xb496) = box27034_1_gram97_run0 :=
  box27034_1_gram97_run0_eq

private def box27034_1_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram97_run0 0 0 0 11 (37264309016808) false).map Grid.toRows)
private def box27034_1_gram97_left : Option (Grid 12) := box27034_1_gram97_leftRows.map Grid.ofRows
private theorem box27034_1_gram97_left_eq : splitChild? row27034Orientation.signs box27034_1_gram97_run0 0 0 0 11 (37264309016808) false = box27034_1_gram97_left := by decide +kernel

private def box27034_1_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram97_run0 0 0 0 11 (37264309016808) true).map Grid.toRows)
private def box27034_1_gram97_right : Option (Grid 12) := box27034_1_gram97_rightRows.map Grid.ofRows
private theorem box27034_1_gram97_right_eq : splitChild? row27034Orientation.signs box27034_1_gram97_run0 0 0 0 11 (37264309016808) true = box27034_1_gram97_right := by decide +kernel

private def box27034_1_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram97_left.bind (run row27034Orientation.signs 4 0x61b0b140b460b410))).map Grid.toRows)
private def box27034_1_gram98_run0 : Option (Grid 12) := box27034_1_gram98_run0Rows.map Grid.ofRows
private theorem box27034_1_gram98_run0_eq : (box27034_1_gram97_left.bind (run row27034Orientation.signs 4 0x61b0b140b460b410)) = box27034_1_gram98_run0 := by decide +kernel

private theorem box27034_1_gram98_run : box27034_1_gram97_left.bind (run row27034Orientation.signs 4 0x61b0b140b460b410) = box27034_1_gram98_run0 :=
  box27034_1_gram98_run0_eq

private def box27034_1_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram98_run0 0 0 0 6 (85872992000666) false).map Grid.toRows)
private def box27034_1_gram98_left : Option (Grid 12) := box27034_1_gram98_leftRows.map Grid.ofRows
private theorem box27034_1_gram98_left_eq : splitChild? row27034Orientation.signs box27034_1_gram98_run0 0 0 0 6 (85872992000666) false = box27034_1_gram98_left := by decide +kernel

private def box27034_1_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram98_run0 0 0 0 6 (85872992000666) true).map Grid.toRows)
private def box27034_1_gram98_right : Option (Grid 12) := box27034_1_gram98_rightRows.map Grid.ofRows
private theorem box27034_1_gram98_right_eq : splitChild? row27034Orientation.signs box27034_1_gram98_run0 0 0 0 6 (85872992000666) true = box27034_1_gram98_right := by decide +kernel

private def box27034_1_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram98_left.bind (run row27034Orientation.signs 19 0x209692b490b4b96492b364b0b940b340324090b6b496b964936464b042b0b460b26063406310))).map Grid.toRows)
private def box27034_1_gram99_run0 : Option (Grid 12) := box27034_1_gram99_run0Rows.map Grid.ofRows
private theorem box27034_1_gram99_run0_eq : (box27034_1_gram98_left.bind (run row27034Orientation.signs 19 0x209692b490b4b96492b364b0b940b340324090b6b496b964936464b042b0b460b26063406310)) = box27034_1_gram99_run0 := by decide +kernel

private theorem box27034_1_gram99_run : box27034_1_gram98_left.bind (run row27034Orientation.signs 19 0x209692b490b4b96492b364b0b940b340324090b6b496b964936464b042b0b460b26063406310) = box27034_1_gram99_run0 :=
  box27034_1_gram99_run0_eq

def box27034_1_gram99 : Tree 12 := .close 19 0x209692b490b4b96492b364b0b940b340324090b6b496b964936464b042b0b460b26063406310
private theorem box27034_1_gram99_checked : box27034_1_gram99.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram98_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram99_run (by decide +kernel)

private def box27034_1_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram98_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_1_gram100_run0 : Option (Grid 12) := box27034_1_gram100_run0Rows.map Grid.ofRows
private theorem box27034_1_gram100_run0_eq : (box27034_1_gram98_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_1_gram100_run0 := by decide +kernel

private theorem box27034_1_gram100_run : box27034_1_gram98_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_1_gram100_run0 :=
  box27034_1_gram100_run0_eq

private def box27034_1_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram100_run0 0 0 4 6 (-180796002362037) false).map Grid.toRows)
private def box27034_1_gram100_left : Option (Grid 12) := box27034_1_gram100_leftRows.map Grid.ofRows
private theorem box27034_1_gram100_left_eq : splitChild? row27034Orientation.signs box27034_1_gram100_run0 0 0 4 6 (-180796002362037) false = box27034_1_gram100_left := by decide +kernel

private def box27034_1_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram100_run0 0 0 4 6 (-180796002362037) true).map Grid.toRows)
private def box27034_1_gram100_right : Option (Grid 12) := box27034_1_gram100_rightRows.map Grid.ofRows
private theorem box27034_1_gram100_right_eq : splitChild? row27034Orientation.signs box27034_1_gram100_run0 0 0 4 6 (-180796002362037) true = box27034_1_gram100_right := by decide +kernel

private def box27034_1_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram100_left.bind (run row27034Orientation.signs 6 0xb094b964906292b6b496b964))).map Grid.toRows)
private def box27034_1_gram101_run0 : Option (Grid 12) := box27034_1_gram101_run0Rows.map Grid.ofRows
private theorem box27034_1_gram101_run0_eq : (box27034_1_gram100_left.bind (run row27034Orientation.signs 6 0xb094b964906292b6b496b964)) = box27034_1_gram101_run0 := by decide +kernel

private theorem box27034_1_gram101_run : box27034_1_gram100_left.bind (run row27034Orientation.signs 6 0xb094b964906292b6b496b964) = box27034_1_gram101_run0 :=
  box27034_1_gram101_run0_eq

def box27034_1_gram101 : Tree 12 := .close 6 0xb094b964906292b6b496b964
private theorem box27034_1_gram101_checked : box27034_1_gram101.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram100_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram101_run (by decide +kernel)

private def box27034_1_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram100_right.bind (run row27034Orientation.signs 4 0xb294b96442b0b460))).map Grid.toRows)
private def box27034_1_gram102_run0 : Option (Grid 12) := box27034_1_gram102_run0Rows.map Grid.ofRows
private theorem box27034_1_gram102_run0_eq : (box27034_1_gram100_right.bind (run row27034Orientation.signs 4 0xb294b96442b0b460)) = box27034_1_gram102_run0 := by decide +kernel

private theorem box27034_1_gram102_run : box27034_1_gram100_right.bind (run row27034Orientation.signs 4 0xb294b96442b0b460) = box27034_1_gram102_run0 :=
  box27034_1_gram102_run0_eq

def box27034_1_gram102 : Tree 12 := .close 4 0xb294b96442b0b460
private theorem box27034_1_gram102_checked : box27034_1_gram102.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram100_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram102_run (by decide +kernel)

def box27034_1_gram100 : Tree 12 := .split 1 0xb260 4 6 (-180796002362037) box27034_1_gram101 box27034_1_gram102
private theorem box27034_1_gram100_checked : box27034_1_gram100.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram98_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram100_run box27034_1_gram100_left_eq box27034_1_gram100_right_eq box27034_1_gram101_checked box27034_1_gram102_checked

def box27034_1_gram98 : Tree 12 := .split 4 0x61b0b140b460b410 0 6 (85872992000666) box27034_1_gram99 box27034_1_gram100
private theorem box27034_1_gram98_checked : box27034_1_gram98.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram97_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram98_run box27034_1_gram98_left_eq box27034_1_gram98_right_eq box27034_1_gram99_checked box27034_1_gram100_checked

private theorem box27034_1_gram103_run : box27034_1_gram97_right.bind (run row27034Orientation.signs 0 0x0) = box27034_1_gram97_right :=
  run_from_zero row27034Orientation.signs 0 box27034_1_gram97_right

private def box27034_1_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram97_right 0 0 0 6 (85872992000666) false).map Grid.toRows)
private def box27034_1_gram103_left : Option (Grid 12) := box27034_1_gram103_leftRows.map Grid.ofRows
private theorem box27034_1_gram103_left_eq : splitChild? row27034Orientation.signs box27034_1_gram97_right 0 0 0 6 (85872992000666) false = box27034_1_gram103_left := by decide +kernel

private def box27034_1_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram97_right 0 0 0 6 (85872992000666) true).map Grid.toRows)
private def box27034_1_gram103_right : Option (Grid 12) := box27034_1_gram103_rightRows.map Grid.ofRows
private theorem box27034_1_gram103_right_eq : splitChild? row27034Orientation.signs box27034_1_gram97_right 0 0 0 6 (85872992000666) true = box27034_1_gram103_right := by decide +kernel

private def box27034_1_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram103_left.bind (run row27034Orientation.signs 6 0xb964b94090b6b49664b0b460))).map Grid.toRows)
private def box27034_1_gram104_run0 : Option (Grid 12) := box27034_1_gram104_run0Rows.map Grid.ofRows
private theorem box27034_1_gram104_run0_eq : (box27034_1_gram103_left.bind (run row27034Orientation.signs 6 0xb964b94090b6b49664b0b460)) = box27034_1_gram104_run0 := by decide +kernel

private theorem box27034_1_gram104_run : box27034_1_gram103_left.bind (run row27034Orientation.signs 6 0xb964b94090b6b49664b0b460) = box27034_1_gram104_run0 :=
  box27034_1_gram104_run0_eq

def box27034_1_gram104 : Tree 12 := .close 6 0xb964b94090b6b49664b0b460
private theorem box27034_1_gram104_checked : box27034_1_gram104.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram103_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram104_run (by decide +kernel)

private def box27034_1_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram103_right.bind (run row27034Orientation.signs 2 0xb460b260))).map Grid.toRows)
private def box27034_1_gram105_run0 : Option (Grid 12) := box27034_1_gram105_run0Rows.map Grid.ofRows
private theorem box27034_1_gram105_run0_eq : (box27034_1_gram103_right.bind (run row27034Orientation.signs 2 0xb460b260)) = box27034_1_gram105_run0 := by decide +kernel

private theorem box27034_1_gram105_run : box27034_1_gram103_right.bind (run row27034Orientation.signs 2 0xb460b260) = box27034_1_gram105_run0 :=
  box27034_1_gram105_run0_eq

private def box27034_1_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram105_run0 0 0 4 6 (-180796002362037) false).map Grid.toRows)
private def box27034_1_gram105_left : Option (Grid 12) := box27034_1_gram105_leftRows.map Grid.ofRows
private theorem box27034_1_gram105_left_eq : splitChild? row27034Orientation.signs box27034_1_gram105_run0 0 0 4 6 (-180796002362037) false = box27034_1_gram105_left := by decide +kernel

private def box27034_1_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram105_run0 0 0 4 6 (-180796002362037) true).map Grid.toRows)
private def box27034_1_gram105_right : Option (Grid 12) := box27034_1_gram105_rightRows.map Grid.ofRows
private theorem box27034_1_gram105_right_eq : splitChild? row27034Orientation.signs box27034_1_gram105_run0 0 0 4 6 (-180796002362037) true = box27034_1_gram105_right := by decide +kernel

private def box27034_1_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram105_left.bind (run row27034Orientation.signs 6 0xb094906292b690b6b496b964))).map Grid.toRows)
private def box27034_1_gram106_run0 : Option (Grid 12) := box27034_1_gram106_run0Rows.map Grid.ofRows
private theorem box27034_1_gram106_run0_eq : (box27034_1_gram105_left.bind (run row27034Orientation.signs 6 0xb094906292b690b6b496b964)) = box27034_1_gram106_run0 := by decide +kernel

private theorem box27034_1_gram106_run : box27034_1_gram105_left.bind (run row27034Orientation.signs 6 0xb094906292b690b6b496b964) = box27034_1_gram106_run0 :=
  box27034_1_gram106_run0_eq

def box27034_1_gram106 : Tree 12 := .close 6 0xb094906292b690b6b496b964
private theorem box27034_1_gram106_checked : box27034_1_gram106.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram105_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram106_run (by decide +kernel)

private def box27034_1_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram105_right.bind (run row27034Orientation.signs 4 0xb964b94242b0b460))).map Grid.toRows)
private def box27034_1_gram107_run0 : Option (Grid 12) := box27034_1_gram107_run0Rows.map Grid.ofRows
private theorem box27034_1_gram107_run0_eq : (box27034_1_gram105_right.bind (run row27034Orientation.signs 4 0xb964b94242b0b460)) = box27034_1_gram107_run0 := by decide +kernel

private theorem box27034_1_gram107_run : box27034_1_gram105_right.bind (run row27034Orientation.signs 4 0xb964b94242b0b460) = box27034_1_gram107_run0 :=
  box27034_1_gram107_run0_eq

def box27034_1_gram107 : Tree 12 := .close 4 0xb964b94242b0b460
private theorem box27034_1_gram107_checked : box27034_1_gram107.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram105_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram107_run (by decide +kernel)

def box27034_1_gram105 : Tree 12 := .split 2 0xb460b260 4 6 (-180796002362037) box27034_1_gram106 box27034_1_gram107
private theorem box27034_1_gram105_checked : box27034_1_gram105.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram103_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram105_run box27034_1_gram105_left_eq box27034_1_gram105_right_eq box27034_1_gram106_checked box27034_1_gram107_checked

def box27034_1_gram103 : Tree 12 := .split 0 0x0 0 6 (85872992000666) box27034_1_gram104 box27034_1_gram105
private theorem box27034_1_gram103_checked : box27034_1_gram103.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram97_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram103_run box27034_1_gram103_left_eq box27034_1_gram103_right_eq box27034_1_gram104_checked box27034_1_gram105_checked

def box27034_1_gram97 : Tree 12 := .split 1 0xb496 0 11 (37264309016808) box27034_1_gram98 box27034_1_gram103
private theorem box27034_1_gram97_checked : box27034_1_gram97.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram96_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram97_run box27034_1_gram97_left_eq box27034_1_gram97_right_eq box27034_1_gram98_checked box27034_1_gram103_checked

private theorem box27034_1_gram108_run : box27034_1_gram96_right.bind (run row27034Orientation.signs 0 0x0) = box27034_1_gram96_right :=
  run_from_zero row27034Orientation.signs 0 box27034_1_gram96_right

private def box27034_1_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram96_right 0 0 0 11 (37264309016808) false).map Grid.toRows)
private def box27034_1_gram108_left : Option (Grid 12) := box27034_1_gram108_leftRows.map Grid.ofRows
private theorem box27034_1_gram108_left_eq : splitChild? row27034Orientation.signs box27034_1_gram96_right 0 0 0 11 (37264309016808) false = box27034_1_gram108_left := by decide +kernel

private def box27034_1_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram96_right 0 0 0 11 (37264309016808) true).map Grid.toRows)
private def box27034_1_gram108_right : Option (Grid 12) := box27034_1_gram108_rightRows.map Grid.ofRows
private theorem box27034_1_gram108_right_eq : splitChild? row27034Orientation.signs box27034_1_gram96_right 0 0 0 11 (37264309016808) true = box27034_1_gram108_right := by decide +kernel

private def box27034_1_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram108_left.bind (run row27034Orientation.signs 13 0x429692b3b96342b093646340631032b061b0b340b140b460b260))).map Grid.toRows)
private def box27034_1_gram109_run0 : Option (Grid 12) := box27034_1_gram109_run0Rows.map Grid.ofRows
private theorem box27034_1_gram109_run0_eq : (box27034_1_gram108_left.bind (run row27034Orientation.signs 13 0x429692b3b96342b093646340631032b061b0b340b140b460b260)) = box27034_1_gram109_run0 := by decide +kernel

private theorem box27034_1_gram109_run : box27034_1_gram108_left.bind (run row27034Orientation.signs 13 0x429692b3b96342b093646340631032b061b0b340b140b460b260) = box27034_1_gram109_run0 :=
  box27034_1_gram109_run0_eq

def box27034_1_gram109 : Tree 12 := .close 13 0x429692b3b96342b093646340631032b061b0b340b140b460b260
private theorem box27034_1_gram109_checked : box27034_1_gram109.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram108_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram109_run (by decide +kernel)

private def box27034_1_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram108_right.bind (run row27034Orientation.signs 22 0x926492b364b042b032b0b940b34064b990b6b49693b4b96464b0b460b940b34064b990b6b49664b0b460b260))).map Grid.toRows)
private def box27034_1_gram110_run0 : Option (Grid 12) := box27034_1_gram110_run0Rows.map Grid.ofRows
private theorem box27034_1_gram110_run0_eq : (box27034_1_gram108_right.bind (run row27034Orientation.signs 22 0x926492b364b042b032b0b940b34064b990b6b49693b4b96464b0b460b940b34064b990b6b49664b0b460b260)) = box27034_1_gram110_run0 := by decide +kernel

private theorem box27034_1_gram110_run : box27034_1_gram108_right.bind (run row27034Orientation.signs 22 0x926492b364b042b032b0b940b34064b990b6b49693b4b96464b0b460b940b34064b990b6b49664b0b460b260) = box27034_1_gram110_run0 :=
  box27034_1_gram110_run0_eq

def box27034_1_gram110 : Tree 12 := .close 22 0x926492b364b042b032b0b940b34064b990b6b49693b4b96464b0b460b940b34064b990b6b49664b0b460b260
private theorem box27034_1_gram110_checked : box27034_1_gram110.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram108_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram110_run (by decide +kernel)

def box27034_1_gram108 : Tree 12 := .split 0 0x0 0 11 (37264309016808) box27034_1_gram109 box27034_1_gram110
private theorem box27034_1_gram108_checked : box27034_1_gram108.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram96_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram108_run box27034_1_gram108_left_eq box27034_1_gram108_right_eq box27034_1_gram109_checked box27034_1_gram110_checked

def box27034_1_gram96 : Tree 12 := .split 0 0x0 4 6 (-157065249771695) box27034_1_gram97 box27034_1_gram108
private theorem box27034_1_gram96_checked : box27034_1_gram96.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram92_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram96_run box27034_1_gram96_left_eq box27034_1_gram96_right_eq box27034_1_gram97_checked box27034_1_gram108_checked

def box27034_1_gram92 : Tree 12 := .split 1 0xb410 0 6 (62142239410324) box27034_1_gram93 box27034_1_gram96
private theorem box27034_1_gram92_checked : box27034_1_gram92.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram91_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram92_run box27034_1_gram92_left_eq box27034_1_gram92_right_eq box27034_1_gram93_checked box27034_1_gram96_checked

private theorem box27034_1_gram111_run : box27034_1_gram91_right.bind (run row27034Orientation.signs 0 0x0) = box27034_1_gram91_right :=
  run_from_zero row27034Orientation.signs 0 box27034_1_gram91_right

private def box27034_1_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram91_right 0 0 0 6 (62142239410324) false).map Grid.toRows)
private def box27034_1_gram111_left : Option (Grid 12) := box27034_1_gram111_leftRows.map Grid.ofRows
private theorem box27034_1_gram111_left_eq : splitChild? row27034Orientation.signs box27034_1_gram91_right 0 0 0 6 (62142239410324) false = box27034_1_gram111_left := by decide +kernel

private def box27034_1_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram91_right 0 0 0 6 (62142239410324) true).map Grid.toRows)
private def box27034_1_gram111_right : Option (Grid 12) := box27034_1_gram111_rightRows.map Grid.ofRows
private theorem box27034_1_gram111_right_eq : splitChild? row27034Orientation.signs box27034_1_gram91_right 0 0 0 6 (62142239410324) true = box27034_1_gram111_right := by decide +kernel

private def box27034_1_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram111_left.bind (run row27034Orientation.signs 2 0x61406320))).map Grid.toRows)
private def box27034_1_gram112_run0 : Option (Grid 12) := box27034_1_gram112_run0Rows.map Grid.ofRows
private theorem box27034_1_gram112_run0_eq : (box27034_1_gram111_left.bind (run row27034Orientation.signs 2 0x61406320)) = box27034_1_gram112_run0 := by decide +kernel

private theorem box27034_1_gram112_run : box27034_1_gram111_left.bind (run row27034Orientation.signs 2 0x61406320) = box27034_1_gram112_run0 :=
  box27034_1_gram112_run0_eq

private def box27034_1_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram112_run0 0 0 4 6 (-157065249771695) false).map Grid.toRows)
private def box27034_1_gram112_left : Option (Grid 12) := box27034_1_gram112_leftRows.map Grid.ofRows
private theorem box27034_1_gram112_left_eq : splitChild? row27034Orientation.signs box27034_1_gram112_run0 0 0 4 6 (-157065249771695) false = box27034_1_gram112_left := by decide +kernel

private def box27034_1_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram112_run0 0 0 4 6 (-157065249771695) true).map Grid.toRows)
private def box27034_1_gram112_right : Option (Grid 12) := box27034_1_gram112_rightRows.map Grid.ofRows
private theorem box27034_1_gram112_right_eq : splitChild? row27034Orientation.signs box27034_1_gram112_run0 0 0 4 6 (-157065249771695) true = box27034_1_gram112_right := by decide +kernel

private def box27034_1_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram112_left.bind (run row27034Orientation.signs 4 0x90439364b4966394))).map Grid.toRows)
private def box27034_1_gram113_run0 : Option (Grid 12) := box27034_1_gram113_run0Rows.map Grid.ofRows
private theorem box27034_1_gram113_run0_eq : (box27034_1_gram112_left.bind (run row27034Orientation.signs 4 0x90439364b4966394)) = box27034_1_gram113_run0 := by decide +kernel

private theorem box27034_1_gram113_run : box27034_1_gram112_left.bind (run row27034Orientation.signs 4 0x90439364b4966394) = box27034_1_gram113_run0 :=
  box27034_1_gram113_run0_eq

private def box27034_1_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram113_run0 0 0 0 11 (85053579284114) false).map Grid.toRows)
private def box27034_1_gram113_left : Option (Grid 12) := box27034_1_gram113_leftRows.map Grid.ofRows
private theorem box27034_1_gram113_left_eq : splitChild? row27034Orientation.signs box27034_1_gram113_run0 0 0 0 11 (85053579284114) false = box27034_1_gram113_left := by decide +kernel

private def box27034_1_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram113_run0 0 0 0 11 (85053579284114) true).map Grid.toRows)
private def box27034_1_gram113_right : Option (Grid 12) := box27034_1_gram113_rightRows.map Grid.ofRows
private theorem box27034_1_gram113_right_eq : splitChild? row27034Orientation.signs box27034_1_gram113_run0 0 0 0 11 (85053579284114) true = box27034_1_gram113_right := by decide +kernel

private def box27034_1_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram113_left.bind (run row27034Orientation.signs 2 0x90b6b410))).map Grid.toRows)
private def box27034_1_gram114_run0 : Option (Grid 12) := box27034_1_gram114_run0Rows.map Grid.ofRows
private theorem box27034_1_gram114_run0_eq : (box27034_1_gram113_left.bind (run row27034Orientation.signs 2 0x90b6b410)) = box27034_1_gram114_run0 := by decide +kernel

private theorem box27034_1_gram114_run : box27034_1_gram113_left.bind (run row27034Orientation.signs 2 0x90b6b410) = box27034_1_gram114_run0 :=
  box27034_1_gram114_run0_eq

private def box27034_1_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram114_run0 0 0 0 6 (38411486819982) false).map Grid.toRows)
private def box27034_1_gram114_left : Option (Grid 12) := box27034_1_gram114_leftRows.map Grid.ofRows
private theorem box27034_1_gram114_left_eq : splitChild? row27034Orientation.signs box27034_1_gram114_run0 0 0 0 6 (38411486819982) false = box27034_1_gram114_left := by decide +kernel

private def box27034_1_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram114_run0 0 0 0 6 (38411486819982) true).map Grid.toRows)
private def box27034_1_gram114_right : Option (Grid 12) := box27034_1_gram114_rightRows.map Grid.ofRows
private theorem box27034_1_gram114_right_eq : splitChild? row27034Orientation.signs box27034_1_gram114_run0 0 0 0 6 (38411486819982) true = box27034_1_gram114_right := by decide +kernel

private def box27034_1_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram114_left.bind (run row27034Orientation.signs 4 0xb094b96464b0b460))).map Grid.toRows)
private def box27034_1_gram115_run0 : Option (Grid 12) := box27034_1_gram115_run0Rows.map Grid.ofRows
private theorem box27034_1_gram115_run0_eq : (box27034_1_gram114_left.bind (run row27034Orientation.signs 4 0xb094b96464b0b460)) = box27034_1_gram115_run0 := by decide +kernel

private theorem box27034_1_gram115_run : box27034_1_gram114_left.bind (run row27034Orientation.signs 4 0xb094b96464b0b460) = box27034_1_gram115_run0 :=
  box27034_1_gram115_run0_eq

def box27034_1_gram115 : Tree 12 := .close 4 0xb094b96464b0b460
private theorem box27034_1_gram115_checked : box27034_1_gram115.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram114_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram115_run (by decide +kernel)

private def box27034_1_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram114_right.bind (run row27034Orientation.signs 5 0x109690b4b96464b0b460))).map Grid.toRows)
private def box27034_1_gram116_run0 : Option (Grid 12) := box27034_1_gram116_run0Rows.map Grid.ofRows
private theorem box27034_1_gram116_run0_eq : (box27034_1_gram114_right.bind (run row27034Orientation.signs 5 0x109690b4b96464b0b460)) = box27034_1_gram116_run0 := by decide +kernel

private theorem box27034_1_gram116_run : box27034_1_gram114_right.bind (run row27034Orientation.signs 5 0x109690b4b96464b0b460) = box27034_1_gram116_run0 :=
  box27034_1_gram116_run0_eq

def box27034_1_gram116 : Tree 12 := .close 5 0x109690b4b96464b0b460
private theorem box27034_1_gram116_checked : box27034_1_gram116.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram114_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram116_run (by decide +kernel)

def box27034_1_gram114 : Tree 12 := .split 2 0x90b6b410 0 6 (38411486819982) box27034_1_gram115 box27034_1_gram116
private theorem box27034_1_gram114_checked : box27034_1_gram114.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram113_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram114_run box27034_1_gram114_left_eq box27034_1_gram114_right_eq box27034_1_gram115_checked box27034_1_gram116_checked

private theorem box27034_1_gram117_run : box27034_1_gram113_right.bind (run row27034Orientation.signs 0 0x0) = box27034_1_gram113_right :=
  run_from_zero row27034Orientation.signs 0 box27034_1_gram113_right

private def box27034_1_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram113_right 0 0 0 6 (38411486819982) false).map Grid.toRows)
private def box27034_1_gram117_left : Option (Grid 12) := box27034_1_gram117_leftRows.map Grid.ofRows
private theorem box27034_1_gram117_left_eq : splitChild? row27034Orientation.signs box27034_1_gram113_right 0 0 0 6 (38411486819982) false = box27034_1_gram117_left := by decide +kernel

private def box27034_1_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram113_right 0 0 0 6 (38411486819982) true).map Grid.toRows)
private def box27034_1_gram117_right : Option (Grid 12) := box27034_1_gram117_rightRows.map Grid.ofRows
private theorem box27034_1_gram117_right_eq : splitChild? row27034Orientation.signs box27034_1_gram113_right 0 0 0 6 (38411486819982) true = box27034_1_gram117_right := by decide +kernel

private def box27034_1_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram117_left.bind (run row27034Orientation.signs 3 0x65b050b665b0))).map Grid.toRows)
private def box27034_1_gram118_run0 : Option (Grid 12) := box27034_1_gram118_run0Rows.map Grid.ofRows
private theorem box27034_1_gram118_run0_eq : (box27034_1_gram117_left.bind (run row27034Orientation.signs 3 0x65b050b665b0)) = box27034_1_gram118_run0 := by decide +kernel

private theorem box27034_1_gram118_run : box27034_1_gram117_left.bind (run row27034Orientation.signs 3 0x65b050b665b0) = box27034_1_gram118_run0 :=
  box27034_1_gram118_run0_eq

private def box27034_1_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram118_run0 0 0 4 6 (-180796002362037) false).map Grid.toRows)
private def box27034_1_gram118_left : Option (Grid 12) := box27034_1_gram118_leftRows.map Grid.ofRows
private theorem box27034_1_gram118_left_eq : splitChild? row27034Orientation.signs box27034_1_gram118_run0 0 0 4 6 (-180796002362037) false = box27034_1_gram118_left := by decide +kernel

private def box27034_1_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram118_run0 0 0 4 6 (-180796002362037) true).map Grid.toRows)
private def box27034_1_gram118_right : Option (Grid 12) := box27034_1_gram118_rightRows.map Grid.ofRows
private theorem box27034_1_gram118_right_eq : splitChild? row27034Orientation.signs box27034_1_gram118_run0 0 0 4 6 (-180796002362037) true = box27034_1_gram118_right := by decide +kernel

private def box27034_1_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram118_left.bind (run row27034Orientation.signs 3 0x64b0b460b496))).map Grid.toRows)
private def box27034_1_gram119_run0 : Option (Grid 12) := box27034_1_gram119_run0Rows.map Grid.ofRows
private theorem box27034_1_gram119_run0_eq : (box27034_1_gram118_left.bind (run row27034Orientation.signs 3 0x64b0b460b496)) = box27034_1_gram119_run0 := by decide +kernel

private theorem box27034_1_gram119_run : box27034_1_gram118_left.bind (run row27034Orientation.signs 3 0x64b0b460b496) = box27034_1_gram119_run0 :=
  box27034_1_gram119_run0_eq

def box27034_1_gram119 : Tree 12 := .close 3 0x64b0b460b496
private theorem box27034_1_gram119_checked : box27034_1_gram119.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram118_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram119_run (by decide +kernel)

private def box27034_1_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram118_right.bind (run row27034Orientation.signs 3 0x54b0b4605460))).map Grid.toRows)
private def box27034_1_gram120_run0 : Option (Grid 12) := box27034_1_gram120_run0Rows.map Grid.ofRows
private theorem box27034_1_gram120_run0_eq : (box27034_1_gram118_right.bind (run row27034Orientation.signs 3 0x54b0b4605460)) = box27034_1_gram120_run0 := by decide +kernel

private theorem box27034_1_gram120_run : box27034_1_gram118_right.bind (run row27034Orientation.signs 3 0x54b0b4605460) = box27034_1_gram120_run0 :=
  box27034_1_gram120_run0_eq

def box27034_1_gram120 : Tree 12 := .close 3 0x54b0b4605460
private theorem box27034_1_gram120_checked : box27034_1_gram120.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram118_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram120_run (by decide +kernel)

def box27034_1_gram118 : Tree 12 := .split 3 0x65b050b665b0 4 6 (-180796002362037) box27034_1_gram119 box27034_1_gram120
private theorem box27034_1_gram118_checked : box27034_1_gram118.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram117_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram118_run box27034_1_gram118_left_eq box27034_1_gram118_right_eq box27034_1_gram119_checked box27034_1_gram120_checked

private theorem box27034_1_gram121_run : box27034_1_gram117_right.bind (run row27034Orientation.signs 0 0x0) = box27034_1_gram117_right :=
  run_from_zero row27034Orientation.signs 0 box27034_1_gram117_right

private def box27034_1_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram117_right 0 0 4 6 (-180796002362037) false).map Grid.toRows)
private def box27034_1_gram121_left : Option (Grid 12) := box27034_1_gram121_leftRows.map Grid.ofRows
private theorem box27034_1_gram121_left_eq : splitChild? row27034Orientation.signs box27034_1_gram117_right 0 0 4 6 (-180796002362037) false = box27034_1_gram121_left := by decide +kernel

private def box27034_1_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram117_right 0 0 4 6 (-180796002362037) true).map Grid.toRows)
private def box27034_1_gram121_right : Option (Grid 12) := box27034_1_gram121_rightRows.map Grid.ofRows
private theorem box27034_1_gram121_right_eq : splitChild? row27034Orientation.signs box27034_1_gram117_right 0 0 4 6 (-180796002362037) true = box27034_1_gram121_right := by decide +kernel

private def box27034_1_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram121_left.bind (run row27034Orientation.signs 3 0x64b0b460b496))).map Grid.toRows)
private def box27034_1_gram122_run0 : Option (Grid 12) := box27034_1_gram122_run0Rows.map Grid.ofRows
private theorem box27034_1_gram122_run0_eq : (box27034_1_gram121_left.bind (run row27034Orientation.signs 3 0x64b0b460b496)) = box27034_1_gram122_run0 := by decide +kernel

private theorem box27034_1_gram122_run : box27034_1_gram121_left.bind (run row27034Orientation.signs 3 0x64b0b460b496) = box27034_1_gram122_run0 :=
  box27034_1_gram122_run0_eq

def box27034_1_gram122 : Tree 12 := .close 3 0x64b0b460b496
private theorem box27034_1_gram122_checked : box27034_1_gram122.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram121_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram122_run (by decide +kernel)

private def box27034_1_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram121_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_1_gram123_run0 : Option (Grid 12) := box27034_1_gram123_run0Rows.map Grid.ofRows
private theorem box27034_1_gram123_run0_eq : (box27034_1_gram121_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_1_gram123_run0 := by decide +kernel

private theorem box27034_1_gram123_run : box27034_1_gram121_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_1_gram123_run0 :=
  box27034_1_gram123_run0_eq

def box27034_1_gram123 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_1_gram123_checked : box27034_1_gram123.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram121_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram123_run (by decide +kernel)

def box27034_1_gram121 : Tree 12 := .split 0 0x0 4 6 (-180796002362037) box27034_1_gram122 box27034_1_gram123
private theorem box27034_1_gram121_checked : box27034_1_gram121.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram117_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram121_run box27034_1_gram121_left_eq box27034_1_gram121_right_eq box27034_1_gram122_checked box27034_1_gram123_checked

def box27034_1_gram117 : Tree 12 := .split 0 0x0 0 6 (38411486819982) box27034_1_gram118 box27034_1_gram121
private theorem box27034_1_gram117_checked : box27034_1_gram117.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram113_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram117_run box27034_1_gram117_left_eq box27034_1_gram117_right_eq box27034_1_gram118_checked box27034_1_gram121_checked

def box27034_1_gram113 : Tree 12 := .split 4 0x90439364b4966394 0 11 (85053579284114) box27034_1_gram114 box27034_1_gram117
private theorem box27034_1_gram113_checked : box27034_1_gram113.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram112_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram113_run box27034_1_gram113_left_eq box27034_1_gram113_right_eq box27034_1_gram114_checked box27034_1_gram117_checked

private theorem box27034_1_gram124_run : box27034_1_gram112_right.bind (run row27034Orientation.signs 0 0x0) = box27034_1_gram112_right :=
  run_from_zero row27034Orientation.signs 0 box27034_1_gram112_right

private def box27034_1_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram112_right 0 0 0 11 (85053579284114) false).map Grid.toRows)
private def box27034_1_gram124_left : Option (Grid 12) := box27034_1_gram124_leftRows.map Grid.ofRows
private theorem box27034_1_gram124_left_eq : splitChild? row27034Orientation.signs box27034_1_gram112_right 0 0 0 11 (85053579284114) false = box27034_1_gram124_left := by decide +kernel

private def box27034_1_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram112_right 0 0 0 11 (85053579284114) true).map Grid.toRows)
private def box27034_1_gram124_right : Option (Grid 12) := box27034_1_gram124_rightRows.map Grid.ofRows
private theorem box27034_1_gram124_right_eq : splitChild? row27034Orientation.signs box27034_1_gram112_right 0 0 0 11 (85053579284114) true = box27034_1_gram124_right := by decide +kernel

private def box27034_1_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram124_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_1_gram125_run0 : Option (Grid 12) := box27034_1_gram125_run0Rows.map Grid.ofRows
private theorem box27034_1_gram125_run0_eq : (box27034_1_gram124_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_1_gram125_run0 := by decide +kernel

private theorem box27034_1_gram125_run : box27034_1_gram124_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_1_gram125_run0 :=
  box27034_1_gram125_run0_eq

private def box27034_1_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram125_run0 0 0 4 6 (-133334497181353) false).map Grid.toRows)
private def box27034_1_gram125_left : Option (Grid 12) := box27034_1_gram125_leftRows.map Grid.ofRows
private theorem box27034_1_gram125_left_eq : splitChild? row27034Orientation.signs box27034_1_gram125_run0 0 0 4 6 (-133334497181353) false = box27034_1_gram125_left := by decide +kernel

private def box27034_1_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram125_run0 0 0 4 6 (-133334497181353) true).map Grid.toRows)
private def box27034_1_gram125_right : Option (Grid 12) := box27034_1_gram125_rightRows.map Grid.ofRows
private theorem box27034_1_gram125_right_eq : splitChild? row27034Orientation.signs box27034_1_gram125_run0 0 0 4 6 (-133334497181353) true = box27034_1_gram125_right := by decide +kernel

private def box27034_1_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram125_left.bind (run row27034Orientation.signs 2 0xb496b460))).map Grid.toRows)
private def box27034_1_gram126_run0 : Option (Grid 12) := box27034_1_gram126_run0Rows.map Grid.ofRows
private theorem box27034_1_gram126_run0_eq : (box27034_1_gram125_left.bind (run row27034Orientation.signs 2 0xb496b460)) = box27034_1_gram126_run0 := by decide +kernel

private theorem box27034_1_gram126_run : box27034_1_gram125_left.bind (run row27034Orientation.signs 2 0xb496b460) = box27034_1_gram126_run0 :=
  box27034_1_gram126_run0_eq

def box27034_1_gram126 : Tree 12 := .close 2 0xb496b460
private theorem box27034_1_gram126_checked : box27034_1_gram126.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram125_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram126_run (by decide +kernel)

private def box27034_1_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram125_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_1_gram127_run0 : Option (Grid 12) := box27034_1_gram127_run0Rows.map Grid.ofRows
private theorem box27034_1_gram127_run0_eq : (box27034_1_gram125_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_1_gram127_run0 := by decide +kernel

private theorem box27034_1_gram127_run : box27034_1_gram125_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_1_gram127_run0 :=
  box27034_1_gram127_run0_eq

def box27034_1_gram127 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_1_gram127_checked : box27034_1_gram127.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram125_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram127_run (by decide +kernel)

def box27034_1_gram125 : Tree 12 := .split 1 0xb410 4 6 (-133334497181353) box27034_1_gram126 box27034_1_gram127
private theorem box27034_1_gram125_checked : box27034_1_gram125.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram124_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram125_run box27034_1_gram125_left_eq box27034_1_gram125_right_eq box27034_1_gram126_checked box27034_1_gram127_checked

private def box27034_1_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram124_right.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_1_gram128_run0 : Option (Grid 12) := box27034_1_gram128_run0Rows.map Grid.ofRows
private theorem box27034_1_gram128_run0_eq : (box27034_1_gram124_right.bind (run row27034Orientation.signs 1 0xb310)) = box27034_1_gram128_run0 := by decide +kernel

private theorem box27034_1_gram128_run : box27034_1_gram124_right.bind (run row27034Orientation.signs 1 0xb310) = box27034_1_gram128_run0 :=
  box27034_1_gram128_run0_eq

private def box27034_1_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram128_run0 0 0 4 6 (-133334497181353) false).map Grid.toRows)
private def box27034_1_gram128_left : Option (Grid 12) := box27034_1_gram128_leftRows.map Grid.ofRows
private theorem box27034_1_gram128_left_eq : splitChild? row27034Orientation.signs box27034_1_gram128_run0 0 0 4 6 (-133334497181353) false = box27034_1_gram128_left := by decide +kernel

private def box27034_1_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram128_run0 0 0 4 6 (-133334497181353) true).map Grid.toRows)
private def box27034_1_gram128_right : Option (Grid 12) := box27034_1_gram128_rightRows.map Grid.ofRows
private theorem box27034_1_gram128_right_eq : splitChild? row27034Orientation.signs box27034_1_gram128_run0 0 0 4 6 (-133334497181353) true = box27034_1_gram128_right := by decide +kernel

private def box27034_1_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram128_left.bind (run row27034Orientation.signs 3 0x64b0b460b496))).map Grid.toRows)
private def box27034_1_gram129_run0 : Option (Grid 12) := box27034_1_gram129_run0Rows.map Grid.ofRows
private theorem box27034_1_gram129_run0_eq : (box27034_1_gram128_left.bind (run row27034Orientation.signs 3 0x64b0b460b496)) = box27034_1_gram129_run0 := by decide +kernel

private theorem box27034_1_gram129_run : box27034_1_gram128_left.bind (run row27034Orientation.signs 3 0x64b0b460b496) = box27034_1_gram129_run0 :=
  box27034_1_gram129_run0_eq

def box27034_1_gram129 : Tree 12 := .close 3 0x64b0b460b496
private theorem box27034_1_gram129_checked : box27034_1_gram129.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram128_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram129_run (by decide +kernel)

private def box27034_1_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram128_right.bind (run row27034Orientation.signs 6 0x40b6b4636340631061436340))).map Grid.toRows)
private def box27034_1_gram130_run0 : Option (Grid 12) := box27034_1_gram130_run0Rows.map Grid.ofRows
private theorem box27034_1_gram130_run0_eq : (box27034_1_gram128_right.bind (run row27034Orientation.signs 6 0x40b6b4636340631061436340)) = box27034_1_gram130_run0 := by decide +kernel

private theorem box27034_1_gram130_run : box27034_1_gram128_right.bind (run row27034Orientation.signs 6 0x40b6b4636340631061436340) = box27034_1_gram130_run0 :=
  box27034_1_gram130_run0_eq

def box27034_1_gram130 : Tree 12 := .close 6 0x40b6b4636340631061436340
private theorem box27034_1_gram130_checked : box27034_1_gram130.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram128_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram130_run (by decide +kernel)

def box27034_1_gram128 : Tree 12 := .split 1 0xb310 4 6 (-133334497181353) box27034_1_gram129 box27034_1_gram130
private theorem box27034_1_gram128_checked : box27034_1_gram128.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram124_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram128_run box27034_1_gram128_left_eq box27034_1_gram128_right_eq box27034_1_gram129_checked box27034_1_gram130_checked

def box27034_1_gram124 : Tree 12 := .split 0 0x0 0 11 (85053579284114) box27034_1_gram125 box27034_1_gram128
private theorem box27034_1_gram124_checked : box27034_1_gram124.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram112_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram124_run box27034_1_gram124_left_eq box27034_1_gram124_right_eq box27034_1_gram125_checked box27034_1_gram128_checked

def box27034_1_gram112 : Tree 12 := .split 2 0x61406320 4 6 (-157065249771695) box27034_1_gram113 box27034_1_gram124
private theorem box27034_1_gram112_checked : box27034_1_gram112.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram111_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram112_run box27034_1_gram112_left_eq box27034_1_gram112_right_eq box27034_1_gram113_checked box27034_1_gram124_checked

private theorem box27034_1_gram131_run : box27034_1_gram111_right.bind (run row27034Orientation.signs 0 0x0) = box27034_1_gram111_right :=
  run_from_zero row27034Orientation.signs 0 box27034_1_gram111_right

private def box27034_1_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram111_right 0 0 4 6 (-157065249771695) false).map Grid.toRows)
private def box27034_1_gram131_left : Option (Grid 12) := box27034_1_gram131_leftRows.map Grid.ofRows
private theorem box27034_1_gram131_left_eq : splitChild? row27034Orientation.signs box27034_1_gram111_right 0 0 4 6 (-157065249771695) false = box27034_1_gram131_left := by decide +kernel

private def box27034_1_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram111_right 0 0 4 6 (-157065249771695) true).map Grid.toRows)
private def box27034_1_gram131_right : Option (Grid 12) := box27034_1_gram131_rightRows.map Grid.ofRows
private theorem box27034_1_gram131_right_eq : splitChild? row27034Orientation.signs box27034_1_gram111_right 0 0 4 6 (-157065249771695) true = box27034_1_gram131_right := by decide +kernel

private def box27034_1_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram131_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_1_gram132_run0 : Option (Grid 12) := box27034_1_gram132_run0Rows.map Grid.ofRows
private theorem box27034_1_gram132_run0_eq : (box27034_1_gram131_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_1_gram132_run0 := by decide +kernel

private theorem box27034_1_gram132_run : box27034_1_gram131_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_1_gram132_run0 :=
  box27034_1_gram132_run0_eq

private def box27034_1_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram132_run0 0 0 0 11 (85053579284114) false).map Grid.toRows)
private def box27034_1_gram132_left : Option (Grid 12) := box27034_1_gram132_leftRows.map Grid.ofRows
private theorem box27034_1_gram132_left_eq : splitChild? row27034Orientation.signs box27034_1_gram132_run0 0 0 0 11 (85053579284114) false = box27034_1_gram132_left := by decide +kernel

private def box27034_1_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram132_run0 0 0 0 11 (85053579284114) true).map Grid.toRows)
private def box27034_1_gram132_right : Option (Grid 12) := box27034_1_gram132_rightRows.map Grid.ofRows
private theorem box27034_1_gram132_right_eq : splitChild? row27034Orientation.signs box27034_1_gram132_run0 0 0 0 11 (85053579284114) true = box27034_1_gram132_right := by decide +kernel

private def box27034_1_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram132_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_1_gram133_run0 : Option (Grid 12) := box27034_1_gram133_run0Rows.map Grid.ofRows
private theorem box27034_1_gram133_run0_eq : (box27034_1_gram132_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_1_gram133_run0 := by decide +kernel

private theorem box27034_1_gram133_run : box27034_1_gram132_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_1_gram133_run0 :=
  box27034_1_gram133_run0_eq

private def box27034_1_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram133_run0 0 0 0 6 (85872992000666) false).map Grid.toRows)
private def box27034_1_gram133_left : Option (Grid 12) := box27034_1_gram133_leftRows.map Grid.ofRows
private theorem box27034_1_gram133_left_eq : splitChild? row27034Orientation.signs box27034_1_gram133_run0 0 0 0 6 (85872992000666) false = box27034_1_gram133_left := by decide +kernel

private def box27034_1_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram133_run0 0 0 0 6 (85872992000666) true).map Grid.toRows)
private def box27034_1_gram133_right : Option (Grid 12) := box27034_1_gram133_rightRows.map Grid.ofRows
private theorem box27034_1_gram133_right_eq : splitChild? row27034Orientation.signs box27034_1_gram133_run0 0 0 0 6 (85872992000666) true = box27034_1_gram133_right := by decide +kernel

private def box27034_1_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram133_left.bind (run row27034Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box27034_1_gram134_run0 : Option (Grid 12) := box27034_1_gram134_run0Rows.map Grid.ofRows
private theorem box27034_1_gram134_run0_eq : (box27034_1_gram133_left.bind (run row27034Orientation.signs 1 0x90b6)) = box27034_1_gram134_run0 := by decide +kernel

private theorem box27034_1_gram134_run : box27034_1_gram133_left.bind (run row27034Orientation.signs 1 0x90b6) = box27034_1_gram134_run0 :=
  box27034_1_gram134_run0_eq

private def box27034_1_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram134_run0 0 0 4 6 (-180796002362037) false).map Grid.toRows)
private def box27034_1_gram134_left : Option (Grid 12) := box27034_1_gram134_leftRows.map Grid.ofRows
private theorem box27034_1_gram134_left_eq : splitChild? row27034Orientation.signs box27034_1_gram134_run0 0 0 4 6 (-180796002362037) false = box27034_1_gram134_left := by decide +kernel

private def box27034_1_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram134_run0 0 0 4 6 (-180796002362037) true).map Grid.toRows)
private def box27034_1_gram134_right : Option (Grid 12) := box27034_1_gram134_rightRows.map Grid.ofRows
private theorem box27034_1_gram134_right_eq : splitChild? row27034Orientation.signs box27034_1_gram134_run0 0 0 4 6 (-180796002362037) true = box27034_1_gram134_right := by decide +kernel

private def box27034_1_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram134_left.bind (run row27034Orientation.signs 4 0x109690b4b964b460))).map Grid.toRows)
private def box27034_1_gram135_run0 : Option (Grid 12) := box27034_1_gram135_run0Rows.map Grid.ofRows
private theorem box27034_1_gram135_run0_eq : (box27034_1_gram134_left.bind (run row27034Orientation.signs 4 0x109690b4b964b460)) = box27034_1_gram135_run0 := by decide +kernel

private theorem box27034_1_gram135_run : box27034_1_gram134_left.bind (run row27034Orientation.signs 4 0x109690b4b964b460) = box27034_1_gram135_run0 :=
  box27034_1_gram135_run0_eq

def box27034_1_gram135 : Tree 12 := .close 4 0x109690b4b964b460
private theorem box27034_1_gram135_checked : box27034_1_gram135.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram134_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram135_run (by decide +kernel)

private def box27034_1_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram134_right.bind (run row27034Orientation.signs 1 0xb460))).map Grid.toRows)
private def box27034_1_gram136_run0 : Option (Grid 12) := box27034_1_gram136_run0Rows.map Grid.ofRows
private theorem box27034_1_gram136_run0_eq : (box27034_1_gram134_right.bind (run row27034Orientation.signs 1 0xb460)) = box27034_1_gram136_run0 := by decide +kernel

private theorem box27034_1_gram136_run : box27034_1_gram134_right.bind (run row27034Orientation.signs 1 0xb460) = box27034_1_gram136_run0 :=
  box27034_1_gram136_run0_eq

def box27034_1_gram136 : Tree 12 := .close 1 0xb460
private theorem box27034_1_gram136_checked : box27034_1_gram136.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram134_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram136_run (by decide +kernel)

def box27034_1_gram134 : Tree 12 := .split 1 0x90b6 4 6 (-180796002362037) box27034_1_gram135 box27034_1_gram136
private theorem box27034_1_gram134_checked : box27034_1_gram134.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram133_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram134_run box27034_1_gram134_left_eq box27034_1_gram134_right_eq box27034_1_gram135_checked box27034_1_gram136_checked

private def box27034_1_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram133_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_1_gram137_run0 : Option (Grid 12) := box27034_1_gram137_run0Rows.map Grid.ofRows
private theorem box27034_1_gram137_run0_eq : (box27034_1_gram133_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_1_gram137_run0 := by decide +kernel

private theorem box27034_1_gram137_run : box27034_1_gram133_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_1_gram137_run0 :=
  box27034_1_gram137_run0_eq

private def box27034_1_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram137_run0 0 0 4 6 (-180796002362037) false).map Grid.toRows)
private def box27034_1_gram137_left : Option (Grid 12) := box27034_1_gram137_leftRows.map Grid.ofRows
private theorem box27034_1_gram137_left_eq : splitChild? row27034Orientation.signs box27034_1_gram137_run0 0 0 4 6 (-180796002362037) false = box27034_1_gram137_left := by decide +kernel

private def box27034_1_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram137_run0 0 0 4 6 (-180796002362037) true).map Grid.toRows)
private def box27034_1_gram137_right : Option (Grid 12) := box27034_1_gram137_rightRows.map Grid.ofRows
private theorem box27034_1_gram137_right_eq : splitChild? row27034Orientation.signs box27034_1_gram137_run0 0 0 4 6 (-180796002362037) true = box27034_1_gram137_right := by decide +kernel

private def box27034_1_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram137_left.bind (run row27034Orientation.signs 14 0x6094906490439062923132109364914321b0b140b496639493646340))).map Grid.toRows)
private def box27034_1_gram138_run0 : Option (Grid 12) := box27034_1_gram138_run0Rows.map Grid.ofRows
private theorem box27034_1_gram138_run0_eq : (box27034_1_gram137_left.bind (run row27034Orientation.signs 14 0x6094906490439062923132109364914321b0b140b496639493646340)) = box27034_1_gram138_run0 := by decide +kernel

private theorem box27034_1_gram138_run : box27034_1_gram137_left.bind (run row27034Orientation.signs 14 0x6094906490439062923132109364914321b0b140b496639493646340) = box27034_1_gram138_run0 :=
  box27034_1_gram138_run0_eq

def box27034_1_gram138 : Tree 12 := .close 14 0x6094906490439062923132109364914321b0b140b496639493646340
private theorem box27034_1_gram138_checked : box27034_1_gram138.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram137_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram138_run (by decide +kernel)

private def box27034_1_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram137_right.bind (run row27034Orientation.signs 4 0xb964b94242b0b460))).map Grid.toRows)
private def box27034_1_gram139_run0 : Option (Grid 12) := box27034_1_gram139_run0Rows.map Grid.ofRows
private theorem box27034_1_gram139_run0_eq : (box27034_1_gram137_right.bind (run row27034Orientation.signs 4 0xb964b94242b0b460)) = box27034_1_gram139_run0 := by decide +kernel

private theorem box27034_1_gram139_run : box27034_1_gram137_right.bind (run row27034Orientation.signs 4 0xb964b94242b0b460) = box27034_1_gram139_run0 :=
  box27034_1_gram139_run0_eq

def box27034_1_gram139 : Tree 12 := .close 4 0xb964b94242b0b460
private theorem box27034_1_gram139_checked : box27034_1_gram139.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram137_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram139_run (by decide +kernel)

def box27034_1_gram137 : Tree 12 := .split 1 0xb260 4 6 (-180796002362037) box27034_1_gram138 box27034_1_gram139
private theorem box27034_1_gram137_checked : box27034_1_gram137.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram133_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram137_run box27034_1_gram137_left_eq box27034_1_gram137_right_eq box27034_1_gram138_checked box27034_1_gram139_checked

def box27034_1_gram133 : Tree 12 := .split 1 0xb410 0 6 (85872992000666) box27034_1_gram134 box27034_1_gram137
private theorem box27034_1_gram133_checked : box27034_1_gram133.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram132_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram133_run box27034_1_gram133_left_eq box27034_1_gram133_right_eq box27034_1_gram134_checked box27034_1_gram137_checked

private def box27034_1_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram132_right.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_1_gram140_run0 : Option (Grid 12) := box27034_1_gram140_run0Rows.map Grid.ofRows
private theorem box27034_1_gram140_run0_eq : (box27034_1_gram132_right.bind (run row27034Orientation.signs 1 0xb310)) = box27034_1_gram140_run0 := by decide +kernel

private theorem box27034_1_gram140_run : box27034_1_gram132_right.bind (run row27034Orientation.signs 1 0xb310) = box27034_1_gram140_run0 :=
  box27034_1_gram140_run0_eq

private def box27034_1_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram140_run0 0 0 0 6 (85872992000666) false).map Grid.toRows)
private def box27034_1_gram140_left : Option (Grid 12) := box27034_1_gram140_leftRows.map Grid.ofRows
private theorem box27034_1_gram140_left_eq : splitChild? row27034Orientation.signs box27034_1_gram140_run0 0 0 0 6 (85872992000666) false = box27034_1_gram140_left := by decide +kernel

private def box27034_1_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram140_run0 0 0 0 6 (85872992000666) true).map Grid.toRows)
private def box27034_1_gram140_right : Option (Grid 12) := box27034_1_gram140_rightRows.map Grid.ofRows
private theorem box27034_1_gram140_right_eq : splitChild? row27034Orientation.signs box27034_1_gram140_run0 0 0 0 6 (85872992000666) true = box27034_1_gram140_right := by decide +kernel

private theorem box27034_1_gram141_run : box27034_1_gram140_left.bind (run row27034Orientation.signs 0 0x0) = box27034_1_gram140_left :=
  run_from_zero row27034Orientation.signs 0 box27034_1_gram140_left

private def box27034_1_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram140_left 0 0 4 6 (-180796002362037) false).map Grid.toRows)
private def box27034_1_gram141_left : Option (Grid 12) := box27034_1_gram141_leftRows.map Grid.ofRows
private theorem box27034_1_gram141_left_eq : splitChild? row27034Orientation.signs box27034_1_gram140_left 0 0 4 6 (-180796002362037) false = box27034_1_gram141_left := by decide +kernel

private def box27034_1_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram140_left 0 0 4 6 (-180796002362037) true).map Grid.toRows)
private def box27034_1_gram141_right : Option (Grid 12) := box27034_1_gram141_rightRows.map Grid.ofRows
private theorem box27034_1_gram141_right_eq : splitChild? row27034Orientation.signs box27034_1_gram140_left 0 0 4 6 (-180796002362037) true = box27034_1_gram141_right := by decide +kernel

private def box27034_1_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram141_left.bind (run row27034Orientation.signs 3 0xb041b460b496))).map Grid.toRows)
private def box27034_1_gram142_run0 : Option (Grid 12) := box27034_1_gram142_run0Rows.map Grid.ofRows
private theorem box27034_1_gram142_run0_eq : (box27034_1_gram141_left.bind (run row27034Orientation.signs 3 0xb041b460b496)) = box27034_1_gram142_run0 := by decide +kernel

private theorem box27034_1_gram142_run : box27034_1_gram141_left.bind (run row27034Orientation.signs 3 0xb041b460b496) = box27034_1_gram142_run0 :=
  box27034_1_gram142_run0_eq

def box27034_1_gram142 : Tree 12 := .close 3 0xb041b460b496
private theorem box27034_1_gram142_checked : box27034_1_gram142.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram141_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram142_run (by decide +kernel)

private def box27034_1_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram141_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_1_gram143_run0 : Option (Grid 12) := box27034_1_gram143_run0Rows.map Grid.ofRows
private theorem box27034_1_gram143_run0_eq : (box27034_1_gram141_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_1_gram143_run0 := by decide +kernel

private theorem box27034_1_gram143_run : box27034_1_gram141_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_1_gram143_run0 :=
  box27034_1_gram143_run0_eq

def box27034_1_gram143 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_1_gram143_checked : box27034_1_gram143.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram141_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram143_run (by decide +kernel)

def box27034_1_gram141 : Tree 12 := .split 0 0x0 4 6 (-180796002362037) box27034_1_gram142 box27034_1_gram143
private theorem box27034_1_gram141_checked : box27034_1_gram141.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram140_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram141_run box27034_1_gram141_left_eq box27034_1_gram141_right_eq box27034_1_gram142_checked box27034_1_gram143_checked

private def box27034_1_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram140_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_1_gram144_run0 : Option (Grid 12) := box27034_1_gram144_run0Rows.map Grid.ofRows
private theorem box27034_1_gram144_run0_eq : (box27034_1_gram140_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_1_gram144_run0 := by decide +kernel

private theorem box27034_1_gram144_run : box27034_1_gram140_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_1_gram144_run0 :=
  box27034_1_gram144_run0_eq

private def box27034_1_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram144_run0 0 0 4 6 (-180796002362037) false).map Grid.toRows)
private def box27034_1_gram144_left : Option (Grid 12) := box27034_1_gram144_leftRows.map Grid.ofRows
private theorem box27034_1_gram144_left_eq : splitChild? row27034Orientation.signs box27034_1_gram144_run0 0 0 4 6 (-180796002362037) false = box27034_1_gram144_left := by decide +kernel

private def box27034_1_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram144_run0 0 0 4 6 (-180796002362037) true).map Grid.toRows)
private def box27034_1_gram144_right : Option (Grid 12) := box27034_1_gram144_rightRows.map Grid.ofRows
private theorem box27034_1_gram144_right_eq : splitChild? row27034Orientation.signs box27034_1_gram144_run0 0 0 4 6 (-180796002362037) true = box27034_1_gram144_right := by decide +kernel

private def box27034_1_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram144_left.bind (run row27034Orientation.signs 24 0x10949064904391629062923161409130321090b6b9649364b46390639143614361b021b06340b140b496639493646340))).map Grid.toRows)
private def box27034_1_gram145_run0 : Option (Grid 12) := box27034_1_gram145_run0Rows.map Grid.ofRows
private theorem box27034_1_gram145_run0_eq : (box27034_1_gram144_left.bind (run row27034Orientation.signs 24 0x10949064904391629062923161409130321090b6b9649364b46390639143614361b021b06340b140b496639493646340)) = box27034_1_gram145_run0 := by decide +kernel

private theorem box27034_1_gram145_run : box27034_1_gram144_left.bind (run row27034Orientation.signs 24 0x10949064904391629062923161409130321090b6b9649364b46390639143614361b021b06340b140b496639493646340) = box27034_1_gram145_run0 :=
  box27034_1_gram145_run0_eq

def box27034_1_gram145 : Tree 12 := .close 24 0x10949064904391629062923161409130321090b6b9649364b46390639143614361b021b06340b140b496639493646340
private theorem box27034_1_gram145_checked : box27034_1_gram145.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram144_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram145_run (by decide +kernel)

private def box27034_1_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram144_right.bind (run row27034Orientation.signs 3 0xb064b4636340))).map Grid.toRows)
private def box27034_1_gram146_run0 : Option (Grid 12) := box27034_1_gram146_run0Rows.map Grid.ofRows
private theorem box27034_1_gram146_run0_eq : (box27034_1_gram144_right.bind (run row27034Orientation.signs 3 0xb064b4636340)) = box27034_1_gram146_run0 := by decide +kernel

private theorem box27034_1_gram146_run : box27034_1_gram144_right.bind (run row27034Orientation.signs 3 0xb064b4636340) = box27034_1_gram146_run0 :=
  box27034_1_gram146_run0_eq

def box27034_1_gram146 : Tree 12 := .close 3 0xb064b4636340
private theorem box27034_1_gram146_checked : box27034_1_gram146.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram144_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram146_run (by decide +kernel)

def box27034_1_gram144 : Tree 12 := .split 1 0xb260 4 6 (-180796002362037) box27034_1_gram145 box27034_1_gram146
private theorem box27034_1_gram144_checked : box27034_1_gram144.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram140_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram144_run box27034_1_gram144_left_eq box27034_1_gram144_right_eq box27034_1_gram145_checked box27034_1_gram146_checked

def box27034_1_gram140 : Tree 12 := .split 1 0xb310 0 6 (85872992000666) box27034_1_gram141 box27034_1_gram144
private theorem box27034_1_gram140_checked : box27034_1_gram140.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram132_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram140_run box27034_1_gram140_left_eq box27034_1_gram140_right_eq box27034_1_gram141_checked box27034_1_gram144_checked

def box27034_1_gram132 : Tree 12 := .split 2 0xb4966394 0 11 (85053579284114) box27034_1_gram133 box27034_1_gram140
private theorem box27034_1_gram132_checked : box27034_1_gram132.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram131_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram132_run box27034_1_gram132_left_eq box27034_1_gram132_right_eq box27034_1_gram133_checked box27034_1_gram140_checked

private theorem box27034_1_gram147_run : box27034_1_gram131_right.bind (run row27034Orientation.signs 0 0x0) = box27034_1_gram131_right :=
  run_from_zero row27034Orientation.signs 0 box27034_1_gram131_right

private def box27034_1_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram131_right 0 0 0 11 (85053579284114) false).map Grid.toRows)
private def box27034_1_gram147_left : Option (Grid 12) := box27034_1_gram147_leftRows.map Grid.ofRows
private theorem box27034_1_gram147_left_eq : splitChild? row27034Orientation.signs box27034_1_gram131_right 0 0 0 11 (85053579284114) false = box27034_1_gram147_left := by decide +kernel

private def box27034_1_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram131_right 0 0 0 11 (85053579284114) true).map Grid.toRows)
private def box27034_1_gram147_right : Option (Grid 12) := box27034_1_gram147_rightRows.map Grid.ofRows
private theorem box27034_1_gram147_right_eq : splitChild? row27034Orientation.signs box27034_1_gram131_right 0 0 0 11 (85053579284114) true = box27034_1_gram147_right := by decide +kernel

private def box27034_1_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram147_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_1_gram148_run0 : Option (Grid 12) := box27034_1_gram148_run0Rows.map Grid.ofRows
private theorem box27034_1_gram148_run0_eq : (box27034_1_gram147_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_1_gram148_run0 := by decide +kernel

private theorem box27034_1_gram148_run : box27034_1_gram147_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_1_gram148_run0 :=
  box27034_1_gram148_run0_eq

private def box27034_1_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram148_run0 0 0 0 6 (85872992000666) false).map Grid.toRows)
private def box27034_1_gram148_left : Option (Grid 12) := box27034_1_gram148_leftRows.map Grid.ofRows
private theorem box27034_1_gram148_left_eq : splitChild? row27034Orientation.signs box27034_1_gram148_run0 0 0 0 6 (85872992000666) false = box27034_1_gram148_left := by decide +kernel

private def box27034_1_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram148_run0 0 0 0 6 (85872992000666) true).map Grid.toRows)
private def box27034_1_gram148_right : Option (Grid 12) := box27034_1_gram148_rightRows.map Grid.ofRows
private theorem box27034_1_gram148_right_eq : splitChild? row27034Orientation.signs box27034_1_gram148_run0 0 0 0 6 (85872992000666) true = box27034_1_gram148_right := by decide +kernel

private def box27034_1_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram148_left.bind (run row27034Orientation.signs 6 0x4296926464b042b0b460b260))).map Grid.toRows)
private def box27034_1_gram149_run0 : Option (Grid 12) := box27034_1_gram149_run0Rows.map Grid.ofRows
private theorem box27034_1_gram149_run0_eq : (box27034_1_gram148_left.bind (run row27034Orientation.signs 6 0x4296926464b042b0b460b260)) = box27034_1_gram149_run0 := by decide +kernel

private theorem box27034_1_gram149_run : box27034_1_gram148_left.bind (run row27034Orientation.signs 6 0x4296926464b042b0b460b260) = box27034_1_gram149_run0 :=
  box27034_1_gram149_run0_eq

def box27034_1_gram149 : Tree 12 := .close 6 0x4296926464b042b0b460b260
private theorem box27034_1_gram149_checked : box27034_1_gram149.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram148_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram149_run (by decide +kernel)

private def box27034_1_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram148_right.bind (run row27034Orientation.signs 5 0x631090b6b26061406120))).map Grid.toRows)
private def box27034_1_gram150_run0 : Option (Grid 12) := box27034_1_gram150_run0Rows.map Grid.ofRows
private theorem box27034_1_gram150_run0_eq : (box27034_1_gram148_right.bind (run row27034Orientation.signs 5 0x631090b6b26061406120)) = box27034_1_gram150_run0 := by decide +kernel

private theorem box27034_1_gram150_run : box27034_1_gram148_right.bind (run row27034Orientation.signs 5 0x631090b6b26061406120) = box27034_1_gram150_run0 :=
  box27034_1_gram150_run0_eq

private def box27034_1_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram150_run0 0 0 4 6 (-133334497181353) false).map Grid.toRows)
private def box27034_1_gram150_left : Option (Grid 12) := box27034_1_gram150_leftRows.map Grid.ofRows
private theorem box27034_1_gram150_left_eq : splitChild? row27034Orientation.signs box27034_1_gram150_run0 0 0 4 6 (-133334497181353) false = box27034_1_gram150_left := by decide +kernel

private def box27034_1_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram150_run0 0 0 4 6 (-133334497181353) true).map Grid.toRows)
private def box27034_1_gram150_right : Option (Grid 12) := box27034_1_gram150_rightRows.map Grid.ofRows
private theorem box27034_1_gram150_right_eq : splitChild? row27034Orientation.signs box27034_1_gram150_run0 0 0 4 6 (-133334497181353) true = box27034_1_gram150_right := by decide +kernel

private def box27034_1_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram150_left.bind (run row27034Orientation.signs 4 0x4296926442b0b460))).map Grid.toRows)
private def box27034_1_gram151_run0 : Option (Grid 12) := box27034_1_gram151_run0Rows.map Grid.ofRows
private theorem box27034_1_gram151_run0_eq : (box27034_1_gram150_left.bind (run row27034Orientation.signs 4 0x4296926442b0b460)) = box27034_1_gram151_run0 := by decide +kernel

private theorem box27034_1_gram151_run : box27034_1_gram150_left.bind (run row27034Orientation.signs 4 0x4296926442b0b460) = box27034_1_gram151_run0 :=
  box27034_1_gram151_run0_eq

def box27034_1_gram151 : Tree 12 := .close 4 0x4296926442b0b460
private theorem box27034_1_gram151_checked : box27034_1_gram151.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram150_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram151_run (by decide +kernel)

private def box27034_1_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram150_right.bind (run row27034Orientation.signs 6 0x30949364906464b0b4606340))).map Grid.toRows)
private def box27034_1_gram152_run0 : Option (Grid 12) := box27034_1_gram152_run0Rows.map Grid.ofRows
private theorem box27034_1_gram152_run0_eq : (box27034_1_gram150_right.bind (run row27034Orientation.signs 6 0x30949364906464b0b4606340)) = box27034_1_gram152_run0 := by decide +kernel

private theorem box27034_1_gram152_run : box27034_1_gram150_right.bind (run row27034Orientation.signs 6 0x30949364906464b0b4606340) = box27034_1_gram152_run0 :=
  box27034_1_gram152_run0_eq

def box27034_1_gram152 : Tree 12 := .close 6 0x30949364906464b0b4606340
private theorem box27034_1_gram152_checked : box27034_1_gram152.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram150_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram152_run (by decide +kernel)

def box27034_1_gram150 : Tree 12 := .split 5 0x631090b6b26061406120 4 6 (-133334497181353) box27034_1_gram151 box27034_1_gram152
private theorem box27034_1_gram150_checked : box27034_1_gram150.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram148_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram150_run box27034_1_gram150_left_eq box27034_1_gram150_right_eq box27034_1_gram151_checked box27034_1_gram152_checked

def box27034_1_gram148 : Tree 12 := .split 1 0xb410 0 6 (85872992000666) box27034_1_gram149 box27034_1_gram150
private theorem box27034_1_gram148_checked : box27034_1_gram148.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram147_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram148_run box27034_1_gram148_left_eq box27034_1_gram148_right_eq box27034_1_gram149_checked box27034_1_gram150_checked

private def box27034_1_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram147_right.bind (run row27034Orientation.signs 2 0xb140b310))).map Grid.toRows)
private def box27034_1_gram153_run0 : Option (Grid 12) := box27034_1_gram153_run0Rows.map Grid.ofRows
private theorem box27034_1_gram153_run0_eq : (box27034_1_gram147_right.bind (run row27034Orientation.signs 2 0xb140b310)) = box27034_1_gram153_run0 := by decide +kernel

private theorem box27034_1_gram153_run : box27034_1_gram147_right.bind (run row27034Orientation.signs 2 0xb140b310) = box27034_1_gram153_run0 :=
  box27034_1_gram153_run0_eq

private def box27034_1_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram153_run0 0 0 0 6 (85872992000666) false).map Grid.toRows)
private def box27034_1_gram153_left : Option (Grid 12) := box27034_1_gram153_leftRows.map Grid.ofRows
private theorem box27034_1_gram153_left_eq : splitChild? row27034Orientation.signs box27034_1_gram153_run0 0 0 0 6 (85872992000666) false = box27034_1_gram153_left := by decide +kernel

private def box27034_1_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram153_run0 0 0 0 6 (85872992000666) true).map Grid.toRows)
private def box27034_1_gram153_right : Option (Grid 12) := box27034_1_gram153_rightRows.map Grid.ofRows
private theorem box27034_1_gram153_right_eq : splitChild? row27034Orientation.signs box27034_1_gram153_run0 0 0 0 6 (85872992000666) true = box27034_1_gram153_right := by decide +kernel

private def box27034_1_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram153_left.bind (run row27034Orientation.signs 5 0x42b0423121b0b2604260))).map Grid.toRows)
private def box27034_1_gram154_run0 : Option (Grid 12) := box27034_1_gram154_run0Rows.map Grid.ofRows
private theorem box27034_1_gram154_run0_eq : (box27034_1_gram153_left.bind (run row27034Orientation.signs 5 0x42b0423121b0b2604260)) = box27034_1_gram154_run0 := by decide +kernel

private theorem box27034_1_gram154_run : box27034_1_gram153_left.bind (run row27034Orientation.signs 5 0x42b0423121b0b2604260) = box27034_1_gram154_run0 :=
  box27034_1_gram154_run0_eq

private def box27034_1_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram154_run0 0 0 4 6 (-133334497181353) false).map Grid.toRows)
private def box27034_1_gram154_left : Option (Grid 12) := box27034_1_gram154_leftRows.map Grid.ofRows
private theorem box27034_1_gram154_left_eq : splitChild? row27034Orientation.signs box27034_1_gram154_run0 0 0 4 6 (-133334497181353) false = box27034_1_gram154_left := by decide +kernel

private def box27034_1_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram154_run0 0 0 4 6 (-133334497181353) true).map Grid.toRows)
private def box27034_1_gram154_right : Option (Grid 12) := box27034_1_gram154_rightRows.map Grid.ofRows
private theorem box27034_1_gram154_right_eq : splitChild? row27034Orientation.signs box27034_1_gram154_run0 0 0 4 6 (-133334497181353) true = box27034_1_gram154_right := by decide +kernel

private def box27034_1_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram154_left.bind (run row27034Orientation.signs 4 0x642042b6b4964260))).map Grid.toRows)
private def box27034_1_gram155_run0 : Option (Grid 12) := box27034_1_gram155_run0Rows.map Grid.ofRows
private theorem box27034_1_gram155_run0_eq : (box27034_1_gram154_left.bind (run row27034Orientation.signs 4 0x642042b6b4964260)) = box27034_1_gram155_run0 := by decide +kernel

private theorem box27034_1_gram155_run : box27034_1_gram154_left.bind (run row27034Orientation.signs 4 0x642042b6b4964260) = box27034_1_gram155_run0 :=
  box27034_1_gram155_run0_eq

def box27034_1_gram155 : Tree 12 := .close 4 0x642042b6b4964260
private theorem box27034_1_gram155_checked : box27034_1_gram155.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram154_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram155_run (by decide +kernel)

private def box27034_1_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram154_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_1_gram156_run0 : Option (Grid 12) := box27034_1_gram156_run0Rows.map Grid.ofRows
private theorem box27034_1_gram156_run0_eq : (box27034_1_gram154_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_1_gram156_run0 := by decide +kernel

private theorem box27034_1_gram156_run : box27034_1_gram154_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_1_gram156_run0 :=
  box27034_1_gram156_run0_eq

def box27034_1_gram156 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_1_gram156_checked : box27034_1_gram156.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram154_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram156_run (by decide +kernel)

def box27034_1_gram154 : Tree 12 := .split 5 0x42b0423121b0b2604260 4 6 (-133334497181353) box27034_1_gram155 box27034_1_gram156
private theorem box27034_1_gram154_checked : box27034_1_gram154.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram153_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram154_run box27034_1_gram154_left_eq box27034_1_gram154_right_eq box27034_1_gram155_checked box27034_1_gram156_checked

private def box27034_1_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram153_right.bind (run row27034Orientation.signs 3 0x631061406120))).map Grid.toRows)
private def box27034_1_gram157_run0 : Option (Grid 12) := box27034_1_gram157_run0Rows.map Grid.ofRows
private theorem box27034_1_gram157_run0_eq : (box27034_1_gram153_right.bind (run row27034Orientation.signs 3 0x631061406120)) = box27034_1_gram157_run0 := by decide +kernel

private theorem box27034_1_gram157_run : box27034_1_gram153_right.bind (run row27034Orientation.signs 3 0x631061406120) = box27034_1_gram157_run0 :=
  box27034_1_gram157_run0_eq

private def box27034_1_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram157_run0 0 0 4 6 (-133334497181353) false).map Grid.toRows)
private def box27034_1_gram157_left : Option (Grid 12) := box27034_1_gram157_leftRows.map Grid.ofRows
private theorem box27034_1_gram157_left_eq : splitChild? row27034Orientation.signs box27034_1_gram157_run0 0 0 4 6 (-133334497181353) false = box27034_1_gram157_left := by decide +kernel

private def box27034_1_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram157_run0 0 0 4 6 (-133334497181353) true).map Grid.toRows)
private def box27034_1_gram157_right : Option (Grid 12) := box27034_1_gram157_rightRows.map Grid.ofRows
private theorem box27034_1_gram157_right_eq : splitChild? row27034Orientation.signs box27034_1_gram157_run0 0 0 4 6 (-133334497181353) true = box27034_1_gram157_right := by decide +kernel

private def box27034_1_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram157_left.bind (run row27034Orientation.signs 5 0xb064b4636340b4966394))).map Grid.toRows)
private def box27034_1_gram158_run0 : Option (Grid 12) := box27034_1_gram158_run0Rows.map Grid.ofRows
private theorem box27034_1_gram158_run0_eq : (box27034_1_gram157_left.bind (run row27034Orientation.signs 5 0xb064b4636340b4966394)) = box27034_1_gram158_run0 := by decide +kernel

private theorem box27034_1_gram158_run : box27034_1_gram157_left.bind (run row27034Orientation.signs 5 0xb064b4636340b4966394) = box27034_1_gram158_run0 :=
  box27034_1_gram158_run0_eq

def box27034_1_gram158 : Tree 12 := .close 5 0xb064b4636340b4966394
private theorem box27034_1_gram158_checked : box27034_1_gram158.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram157_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram158_run (by decide +kernel)

private def box27034_1_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram157_right.bind (run row27034Orientation.signs 3 0xb064b4636340))).map Grid.toRows)
private def box27034_1_gram159_run0 : Option (Grid 12) := box27034_1_gram159_run0Rows.map Grid.ofRows
private theorem box27034_1_gram159_run0_eq : (box27034_1_gram157_right.bind (run row27034Orientation.signs 3 0xb064b4636340)) = box27034_1_gram159_run0 := by decide +kernel

private theorem box27034_1_gram159_run : box27034_1_gram157_right.bind (run row27034Orientation.signs 3 0xb064b4636340) = box27034_1_gram159_run0 :=
  box27034_1_gram159_run0_eq

def box27034_1_gram159 : Tree 12 := .close 3 0xb064b4636340
private theorem box27034_1_gram159_checked : box27034_1_gram159.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram157_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram159_run (by decide +kernel)

def box27034_1_gram157 : Tree 12 := .split 3 0x631061406120 4 6 (-133334497181353) box27034_1_gram158 box27034_1_gram159
private theorem box27034_1_gram157_checked : box27034_1_gram157.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram153_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram157_run box27034_1_gram157_left_eq box27034_1_gram157_right_eq box27034_1_gram158_checked box27034_1_gram159_checked

def box27034_1_gram153 : Tree 12 := .split 2 0xb140b310 0 6 (85872992000666) box27034_1_gram154 box27034_1_gram157
private theorem box27034_1_gram153_checked : box27034_1_gram153.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram147_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram153_run box27034_1_gram153_left_eq box27034_1_gram153_right_eq box27034_1_gram154_checked box27034_1_gram157_checked

def box27034_1_gram147 : Tree 12 := .split 0 0x0 0 11 (85053579284114) box27034_1_gram148 box27034_1_gram153
private theorem box27034_1_gram147_checked : box27034_1_gram147.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram131_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram147_run box27034_1_gram147_left_eq box27034_1_gram147_right_eq box27034_1_gram148_checked box27034_1_gram153_checked

def box27034_1_gram131 : Tree 12 := .split 0 0x0 4 6 (-157065249771695) box27034_1_gram132 box27034_1_gram147
private theorem box27034_1_gram131_checked : box27034_1_gram131.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram111_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram131_run box27034_1_gram131_left_eq box27034_1_gram131_right_eq box27034_1_gram132_checked box27034_1_gram147_checked

def box27034_1_gram111 : Tree 12 := .split 0 0x0 0 6 (62142239410324) box27034_1_gram112 box27034_1_gram131
private theorem box27034_1_gram111_checked : box27034_1_gram111.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram91_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram111_run box27034_1_gram111_left_eq box27034_1_gram111_right_eq box27034_1_gram112_checked box27034_1_gram131_checked

def box27034_1_gram91 : Tree 12 := .split 1 0xb496 0 11 (61158944150461) box27034_1_gram92 box27034_1_gram111
private theorem box27034_1_gram91_checked : box27034_1_gram91.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram90_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram91_run box27034_1_gram91_left_eq box27034_1_gram91_right_eq box27034_1_gram92_checked box27034_1_gram111_checked

private def box27034_1_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram90_right.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_1_gram160_run0 : Option (Grid 12) := box27034_1_gram160_run0Rows.map Grid.ofRows
private theorem box27034_1_gram160_run0_eq : (box27034_1_gram90_right.bind (run row27034Orientation.signs 1 0x6140)) = box27034_1_gram160_run0 := by decide +kernel

private theorem box27034_1_gram160_run : box27034_1_gram90_right.bind (run row27034Orientation.signs 1 0x6140) = box27034_1_gram160_run0 :=
  box27034_1_gram160_run0_eq

private def box27034_1_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram160_run0 0 0 0 11 (61158944150461) false).map Grid.toRows)
private def box27034_1_gram160_left : Option (Grid 12) := box27034_1_gram160_leftRows.map Grid.ofRows
private theorem box27034_1_gram160_left_eq : splitChild? row27034Orientation.signs box27034_1_gram160_run0 0 0 0 11 (61158944150461) false = box27034_1_gram160_left := by decide +kernel

private def box27034_1_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram160_run0 0 0 0 11 (61158944150461) true).map Grid.toRows)
private def box27034_1_gram160_right : Option (Grid 12) := box27034_1_gram160_rightRows.map Grid.ofRows
private theorem box27034_1_gram160_right_eq : splitChild? row27034Orientation.signs box27034_1_gram160_run0 0 0 0 11 (61158944150461) true = box27034_1_gram160_right := by decide +kernel

private def box27034_1_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram160_left.bind (run row27034Orientation.signs 3 0xb430b410b310))).map Grid.toRows)
private def box27034_1_gram161_run0 : Option (Grid 12) := box27034_1_gram161_run0Rows.map Grid.ofRows
private theorem box27034_1_gram161_run0_eq : (box27034_1_gram160_left.bind (run row27034Orientation.signs 3 0xb430b410b310)) = box27034_1_gram161_run0 := by decide +kernel

private theorem box27034_1_gram161_run : box27034_1_gram160_left.bind (run row27034Orientation.signs 3 0xb430b410b310) = box27034_1_gram161_run0 :=
  box27034_1_gram161_run0_eq

private def box27034_1_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram161_run0 0 0 4 6 (-62142239410325) false).map Grid.toRows)
private def box27034_1_gram161_left : Option (Grid 12) := box27034_1_gram161_leftRows.map Grid.ofRows
private theorem box27034_1_gram161_left_eq : splitChild? row27034Orientation.signs box27034_1_gram161_run0 0 0 4 6 (-62142239410325) false = box27034_1_gram161_left := by decide +kernel

private def box27034_1_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram161_run0 0 0 4 6 (-62142239410325) true).map Grid.toRows)
private def box27034_1_gram161_right : Option (Grid 12) := box27034_1_gram161_rightRows.map Grid.ofRows
private theorem box27034_1_gram161_right_eq : splitChild? row27034Orientation.signs box27034_1_gram161_run0 0 0 4 6 (-62142239410325) true = box27034_1_gram161_right := by decide +kernel

private def box27034_1_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram161_left.bind (run row27034Orientation.signs 3 0x429661436340))).map Grid.toRows)
private def box27034_1_gram162_run0 : Option (Grid 12) := box27034_1_gram162_run0Rows.map Grid.ofRows
private theorem box27034_1_gram162_run0_eq : (box27034_1_gram161_left.bind (run row27034Orientation.signs 3 0x429661436340)) = box27034_1_gram162_run0 := by decide +kernel

private theorem box27034_1_gram162_run : box27034_1_gram161_left.bind (run row27034Orientation.signs 3 0x429661436340) = box27034_1_gram162_run0 :=
  box27034_1_gram162_run0_eq

private def box27034_1_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram162_run0 0 0 0 6 (62142239410324) false).map Grid.toRows)
private def box27034_1_gram162_left : Option (Grid 12) := box27034_1_gram162_leftRows.map Grid.ofRows
private theorem box27034_1_gram162_left_eq : splitChild? row27034Orientation.signs box27034_1_gram162_run0 0 0 0 6 (62142239410324) false = box27034_1_gram162_left := by decide +kernel

private def box27034_1_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram162_run0 0 0 0 6 (62142239410324) true).map Grid.toRows)
private def box27034_1_gram162_right : Option (Grid 12) := box27034_1_gram162_rightRows.map Grid.ofRows
private theorem box27034_1_gram162_right_eq : splitChild? row27034Orientation.signs box27034_1_gram162_run0 0 0 0 6 (62142239410324) true = box27034_1_gram162_right := by decide +kernel

private def box27034_1_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram162_left.bind (run row27034Orientation.signs 7 0xb051b160614050b46143b4606310))).map Grid.toRows)
private def box27034_1_gram163_run0 : Option (Grid 12) := box27034_1_gram163_run0Rows.map Grid.ofRows
private theorem box27034_1_gram163_run0_eq : (box27034_1_gram162_left.bind (run row27034Orientation.signs 7 0xb051b160614050b46143b4606310)) = box27034_1_gram163_run0 := by decide +kernel

private theorem box27034_1_gram163_run : box27034_1_gram162_left.bind (run row27034Orientation.signs 7 0xb051b160614050b46143b4606310) = box27034_1_gram163_run0 :=
  box27034_1_gram163_run0_eq

def box27034_1_gram163 : Tree 12 := .close 7 0xb051b160614050b46143b4606310
private theorem box27034_1_gram163_checked : box27034_1_gram163.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram162_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram163_run (by decide +kernel)

private def box27034_1_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram162_right.bind (run row27034Orientation.signs 2 0x93646340))).map Grid.toRows)
private def box27034_1_gram164_run0 : Option (Grid 12) := box27034_1_gram164_run0Rows.map Grid.ofRows
private theorem box27034_1_gram164_run0_eq : (box27034_1_gram162_right.bind (run row27034Orientation.signs 2 0x93646340)) = box27034_1_gram164_run0 := by decide +kernel

private theorem box27034_1_gram164_run : box27034_1_gram162_right.bind (run row27034Orientation.signs 2 0x93646340) = box27034_1_gram164_run0 :=
  box27034_1_gram164_run0_eq

private def box27034_1_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram164_run0 0 0 0 11 (37264309016808) false).map Grid.toRows)
private def box27034_1_gram164_left : Option (Grid 12) := box27034_1_gram164_leftRows.map Grid.ofRows
private theorem box27034_1_gram164_left_eq : splitChild? row27034Orientation.signs box27034_1_gram164_run0 0 0 0 11 (37264309016808) false = box27034_1_gram164_left := by decide +kernel

private def box27034_1_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram164_run0 0 0 0 11 (37264309016808) true).map Grid.toRows)
private def box27034_1_gram164_right : Option (Grid 12) := box27034_1_gram164_rightRows.map Grid.ofRows
private theorem box27034_1_gram164_right_eq : splitChild? row27034Orientation.signs box27034_1_gram164_run0 0 0 0 11 (37264309016808) true = box27034_1_gram164_right := by decide +kernel

private def box27034_1_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram164_left.bind (run row27034Orientation.signs 10 0x6420429692b332b0b340b96442b0b460b260b410))).map Grid.toRows)
private def box27034_1_gram165_run0 : Option (Grid 12) := box27034_1_gram165_run0Rows.map Grid.ofRows
private theorem box27034_1_gram165_run0_eq : (box27034_1_gram164_left.bind (run row27034Orientation.signs 10 0x6420429692b332b0b340b96442b0b460b260b410)) = box27034_1_gram165_run0 := by decide +kernel

private theorem box27034_1_gram165_run : box27034_1_gram164_left.bind (run row27034Orientation.signs 10 0x6420429692b332b0b340b96442b0b460b260b410) = box27034_1_gram165_run0 :=
  box27034_1_gram165_run0_eq

def box27034_1_gram165 : Tree 12 := .close 10 0x6420429692b332b0b340b96442b0b460b260b410
private theorem box27034_1_gram165_checked : box27034_1_gram165.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram164_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram165_run (by decide +kernel)

private def box27034_1_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram164_right.bind (run row27034Orientation.signs 1 0xb430))).map Grid.toRows)
private def box27034_1_gram166_run0 : Option (Grid 12) := box27034_1_gram166_run0Rows.map Grid.ofRows
private theorem box27034_1_gram166_run0_eq : (box27034_1_gram164_right.bind (run row27034Orientation.signs 1 0xb430)) = box27034_1_gram166_run0 := by decide +kernel

private theorem box27034_1_gram166_run : box27034_1_gram164_right.bind (run row27034Orientation.signs 1 0xb430) = box27034_1_gram166_run0 :=
  box27034_1_gram166_run0_eq

private def box27034_1_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram166_run0 0 0 0 6 (85872992000666) false).map Grid.toRows)
private def box27034_1_gram166_left : Option (Grid 12) := box27034_1_gram166_leftRows.map Grid.ofRows
private theorem box27034_1_gram166_left_eq : splitChild? row27034Orientation.signs box27034_1_gram166_run0 0 0 0 6 (85872992000666) false = box27034_1_gram166_left := by decide +kernel

private def box27034_1_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram166_run0 0 0 0 6 (85872992000666) true).map Grid.toRows)
private def box27034_1_gram166_right : Option (Grid 12) := box27034_1_gram166_rightRows.map Grid.ofRows
private theorem box27034_1_gram166_right_eq : splitChild? row27034Orientation.signs box27034_1_gram166_run0 0 0 0 6 (85872992000666) true = box27034_1_gram166_right := by decide +kernel

private def box27034_1_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram166_left.bind (run row27034Orientation.signs 9 0xb4606420b4964296926464b042b0b460b260))).map Grid.toRows)
private def box27034_1_gram167_run0 : Option (Grid 12) := box27034_1_gram167_run0Rows.map Grid.ofRows
private theorem box27034_1_gram167_run0_eq : (box27034_1_gram166_left.bind (run row27034Orientation.signs 9 0xb4606420b4964296926464b042b0b460b260)) = box27034_1_gram167_run0 := by decide +kernel

private theorem box27034_1_gram167_run : box27034_1_gram166_left.bind (run row27034Orientation.signs 9 0xb4606420b4964296926464b042b0b460b260) = box27034_1_gram167_run0 :=
  box27034_1_gram167_run0_eq

def box27034_1_gram167 : Tree 12 := .close 9 0xb4606420b4964296926464b042b0b460b260
private theorem box27034_1_gram167_checked : box27034_1_gram167.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram166_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram167_run (by decide +kernel)

private def box27034_1_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram166_right.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260))).map Grid.toRows)
private def box27034_1_gram168_run0 : Option (Grid 12) := box27034_1_gram168_run0Rows.map Grid.ofRows
private theorem box27034_1_gram168_run0_eq : (box27034_1_gram166_right.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260)) = box27034_1_gram168_run0 := by decide +kernel

private theorem box27034_1_gram168_run : box27034_1_gram166_right.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260) = box27034_1_gram168_run0 :=
  box27034_1_gram168_run0_eq

def box27034_1_gram168 : Tree 12 := .close 5 0x4296926442b0b460b260
private theorem box27034_1_gram168_checked : box27034_1_gram168.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram166_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram168_run (by decide +kernel)

def box27034_1_gram166 : Tree 12 := .split 1 0xb430 0 6 (85872992000666) box27034_1_gram167 box27034_1_gram168
private theorem box27034_1_gram166_checked : box27034_1_gram166.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram164_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram166_run box27034_1_gram166_left_eq box27034_1_gram166_right_eq box27034_1_gram167_checked box27034_1_gram168_checked

def box27034_1_gram164 : Tree 12 := .split 2 0x93646340 0 11 (37264309016808) box27034_1_gram165 box27034_1_gram166
private theorem box27034_1_gram164_checked : box27034_1_gram164.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram162_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram164_run box27034_1_gram164_left_eq box27034_1_gram164_right_eq box27034_1_gram165_checked box27034_1_gram166_checked

def box27034_1_gram162 : Tree 12 := .split 3 0x429661436340 0 6 (62142239410324) box27034_1_gram163 box27034_1_gram164
private theorem box27034_1_gram162_checked : box27034_1_gram162.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram161_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram162_run box27034_1_gram162_left_eq box27034_1_gram162_right_eq box27034_1_gram163_checked box27034_1_gram164_checked

private def box27034_1_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram161_right.bind (run row27034Orientation.signs 2 0x61436340))).map Grid.toRows)
private def box27034_1_gram169_run0 : Option (Grid 12) := box27034_1_gram169_run0Rows.map Grid.ofRows
private theorem box27034_1_gram169_run0_eq : (box27034_1_gram161_right.bind (run row27034Orientation.signs 2 0x61436340)) = box27034_1_gram169_run0 := by decide +kernel

private theorem box27034_1_gram169_run : box27034_1_gram161_right.bind (run row27034Orientation.signs 2 0x61436340) = box27034_1_gram169_run0 :=
  box27034_1_gram169_run0_eq

private def box27034_1_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram169_run0 0 0 0 6 (62142239410324) false).map Grid.toRows)
private def box27034_1_gram169_left : Option (Grid 12) := box27034_1_gram169_leftRows.map Grid.ofRows
private theorem box27034_1_gram169_left_eq : splitChild? row27034Orientation.signs box27034_1_gram169_run0 0 0 0 6 (62142239410324) false = box27034_1_gram169_left := by decide +kernel

private def box27034_1_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram169_run0 0 0 0 6 (62142239410324) true).map Grid.toRows)
private def box27034_1_gram169_right : Option (Grid 12) := box27034_1_gram169_rightRows.map Grid.ofRows
private theorem box27034_1_gram169_right_eq : splitChild? row27034Orientation.signs box27034_1_gram169_run0 0 0 0 6 (62142239410324) true = box27034_1_gram169_right := by decide +kernel

private def box27034_1_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram169_left.bind (run row27034Orientation.signs 10 0xb45154b0b4605460b160b4635061634061406310))).map Grid.toRows)
private def box27034_1_gram170_run0 : Option (Grid 12) := box27034_1_gram170_run0Rows.map Grid.ofRows
private theorem box27034_1_gram170_run0_eq : (box27034_1_gram169_left.bind (run row27034Orientation.signs 10 0xb45154b0b4605460b160b4635061634061406310)) = box27034_1_gram170_run0 := by decide +kernel

private theorem box27034_1_gram170_run : box27034_1_gram169_left.bind (run row27034Orientation.signs 10 0xb45154b0b4605460b160b4635061634061406310) = box27034_1_gram170_run0 :=
  box27034_1_gram170_run0_eq

def box27034_1_gram170 : Tree 12 := .close 10 0xb45154b0b4605460b160b4635061634061406310
private theorem box27034_1_gram170_checked : box27034_1_gram170.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram169_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram170_run (by decide +kernel)

private def box27034_1_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram169_right.bind (run row27034Orientation.signs 10 0xb150b14050b45061b460b1606140b46361436340))).map Grid.toRows)
private def box27034_1_gram171_run0 : Option (Grid 12) := box27034_1_gram171_run0Rows.map Grid.ofRows
private theorem box27034_1_gram171_run0_eq : (box27034_1_gram169_right.bind (run row27034Orientation.signs 10 0xb150b14050b45061b460b1606140b46361436340)) = box27034_1_gram171_run0 := by decide +kernel

private theorem box27034_1_gram171_run : box27034_1_gram169_right.bind (run row27034Orientation.signs 10 0xb150b14050b45061b460b1606140b46361436340) = box27034_1_gram171_run0 :=
  box27034_1_gram171_run0_eq

def box27034_1_gram171 : Tree 12 := .close 10 0xb150b14050b45061b460b1606140b46361436340
private theorem box27034_1_gram171_checked : box27034_1_gram171.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram169_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram171_run (by decide +kernel)

def box27034_1_gram169 : Tree 12 := .split 2 0x61436340 0 6 (62142239410324) box27034_1_gram170 box27034_1_gram171
private theorem box27034_1_gram169_checked : box27034_1_gram169.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram161_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram169_run box27034_1_gram169_left_eq box27034_1_gram169_right_eq box27034_1_gram170_checked box27034_1_gram171_checked

def box27034_1_gram161 : Tree 12 := .split 3 0xb430b410b310 4 6 (-62142239410325) box27034_1_gram162 box27034_1_gram169
private theorem box27034_1_gram161_checked : box27034_1_gram161.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram160_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram161_run box27034_1_gram161_left_eq box27034_1_gram161_right_eq box27034_1_gram162_checked box27034_1_gram169_checked

private def box27034_1_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram160_right.bind (run row27034Orientation.signs 2 0xb430b310))).map Grid.toRows)
private def box27034_1_gram172_run0 : Option (Grid 12) := box27034_1_gram172_run0Rows.map Grid.ofRows
private theorem box27034_1_gram172_run0_eq : (box27034_1_gram160_right.bind (run row27034Orientation.signs 2 0xb430b310)) = box27034_1_gram172_run0 := by decide +kernel

private theorem box27034_1_gram172_run : box27034_1_gram160_right.bind (run row27034Orientation.signs 2 0xb430b310) = box27034_1_gram172_run0 :=
  box27034_1_gram172_run0_eq

private def box27034_1_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram172_run0 0 0 4 6 (-62142239410325) false).map Grid.toRows)
private def box27034_1_gram172_left : Option (Grid 12) := box27034_1_gram172_leftRows.map Grid.ofRows
private theorem box27034_1_gram172_left_eq : splitChild? row27034Orientation.signs box27034_1_gram172_run0 0 0 4 6 (-62142239410325) false = box27034_1_gram172_left := by decide +kernel

private def box27034_1_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram172_run0 0 0 4 6 (-62142239410325) true).map Grid.toRows)
private def box27034_1_gram172_right : Option (Grid 12) := box27034_1_gram172_rightRows.map Grid.ofRows
private theorem box27034_1_gram172_right_eq : splitChild? row27034Orientation.signs box27034_1_gram172_run0 0 0 4 6 (-62142239410325) true = box27034_1_gram172_right := by decide +kernel

private def box27034_1_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram172_left.bind (run row27034Orientation.signs 2 0x61436340))).map Grid.toRows)
private def box27034_1_gram173_run0 : Option (Grid 12) := box27034_1_gram173_run0Rows.map Grid.ofRows
private theorem box27034_1_gram173_run0_eq : (box27034_1_gram172_left.bind (run row27034Orientation.signs 2 0x61436340)) = box27034_1_gram173_run0 := by decide +kernel

private theorem box27034_1_gram173_run : box27034_1_gram172_left.bind (run row27034Orientation.signs 2 0x61436340) = box27034_1_gram173_run0 :=
  box27034_1_gram173_run0_eq

private def box27034_1_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram173_run0 0 0 0 6 (62142239410324) false).map Grid.toRows)
private def box27034_1_gram173_left : Option (Grid 12) := box27034_1_gram173_leftRows.map Grid.ofRows
private theorem box27034_1_gram173_left_eq : splitChild? row27034Orientation.signs box27034_1_gram173_run0 0 0 0 6 (62142239410324) false = box27034_1_gram173_left := by decide +kernel

private def box27034_1_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram173_run0 0 0 0 6 (62142239410324) true).map Grid.toRows)
private def box27034_1_gram173_right : Option (Grid 12) := box27034_1_gram173_rightRows.map Grid.ofRows
private theorem box27034_1_gram173_right_eq : splitChild? row27034Orientation.signs box27034_1_gram173_run0 0 0 0 6 (62142239410324) true = box27034_1_gram173_right := by decide +kernel

private def box27034_1_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram173_left.bind (run row27034Orientation.signs 13 0xb054b04354b0b460b4635061634061406310614365b063406310))).map Grid.toRows)
private def box27034_1_gram174_run0 : Option (Grid 12) := box27034_1_gram174_run0Rows.map Grid.ofRows
private theorem box27034_1_gram174_run0_eq : (box27034_1_gram173_left.bind (run row27034Orientation.signs 13 0xb054b04354b0b460b4635061634061406310614365b063406310)) = box27034_1_gram174_run0 := by decide +kernel

private theorem box27034_1_gram174_run : box27034_1_gram173_left.bind (run row27034Orientation.signs 13 0xb054b04354b0b460b4635061634061406310614365b063406310) = box27034_1_gram174_run0 :=
  box27034_1_gram174_run0_eq

def box27034_1_gram174 : Tree 12 := .close 13 0xb054b04354b0b460b4635061634061406310614365b063406310
private theorem box27034_1_gram174_checked : box27034_1_gram174.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram173_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram174_run (by decide +kernel)

private def box27034_1_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram173_right.bind (run row27034Orientation.signs 1 0x6340))).map Grid.toRows)
private def box27034_1_gram175_run0 : Option (Grid 12) := box27034_1_gram175_run0Rows.map Grid.ofRows
private theorem box27034_1_gram175_run0_eq : (box27034_1_gram173_right.bind (run row27034Orientation.signs 1 0x6340)) = box27034_1_gram175_run0 := by decide +kernel

private theorem box27034_1_gram175_run : box27034_1_gram173_right.bind (run row27034Orientation.signs 1 0x6340) = box27034_1_gram175_run0 :=
  box27034_1_gram175_run0_eq

private def box27034_1_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram175_run0 0 0 0 11 (85053579284114) false).map Grid.toRows)
private def box27034_1_gram175_left : Option (Grid 12) := box27034_1_gram175_leftRows.map Grid.ofRows
private theorem box27034_1_gram175_left_eq : splitChild? row27034Orientation.signs box27034_1_gram175_run0 0 0 0 11 (85053579284114) false = box27034_1_gram175_left := by decide +kernel

private def box27034_1_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram175_run0 0 0 0 11 (85053579284114) true).map Grid.toRows)
private def box27034_1_gram175_right : Option (Grid 12) := box27034_1_gram175_rightRows.map Grid.ofRows
private theorem box27034_1_gram175_right_eq : splitChild? row27034Orientation.signs box27034_1_gram175_run0 0 0 0 11 (85053579284114) true = box27034_1_gram175_right := by decide +kernel

private def box27034_1_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram175_left.bind (run row27034Orientation.signs 24 0x50b450b1b45154b0b460b1606140b4635463614363406310614363106143631061436320321065b061b021b0b260b130))).map Grid.toRows)
private def box27034_1_gram176_run0 : Option (Grid 12) := box27034_1_gram176_run0Rows.map Grid.ofRows
private theorem box27034_1_gram176_run0_eq : (box27034_1_gram175_left.bind (run row27034Orientation.signs 24 0x50b450b1b45154b0b460b1606140b4635463614363406310614363106143631061436320321065b061b021b0b260b130)) = box27034_1_gram176_run0 := by decide +kernel

private theorem box27034_1_gram176_run : box27034_1_gram175_left.bind (run row27034Orientation.signs 24 0x50b450b1b45154b0b460b1606140b4635463614363406310614363106143631061436320321065b061b021b0b260b130) = box27034_1_gram176_run0 :=
  box27034_1_gram176_run0_eq

def box27034_1_gram176 : Tree 12 := .close 24 0x50b450b1b45154b0b460b1606140b4635463614363406310614363106143631061436320321065b061b021b0b260b130
private theorem box27034_1_gram176_checked : box27034_1_gram176.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram175_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram176_run (by decide +kernel)

private def box27034_1_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram175_right.bind (run row27034Orientation.signs 13 0xb064b4636340631061436320321061b021b0b260b430b130b310))).map Grid.toRows)
private def box27034_1_gram177_run0 : Option (Grid 12) := box27034_1_gram177_run0Rows.map Grid.ofRows
private theorem box27034_1_gram177_run0_eq : (box27034_1_gram175_right.bind (run row27034Orientation.signs 13 0xb064b4636340631061436320321061b021b0b260b430b130b310)) = box27034_1_gram177_run0 := by decide +kernel

private theorem box27034_1_gram177_run : box27034_1_gram175_right.bind (run row27034Orientation.signs 13 0xb064b4636340631061436320321061b021b0b260b430b130b310) = box27034_1_gram177_run0 :=
  box27034_1_gram177_run0_eq

def box27034_1_gram177 : Tree 12 := .close 13 0xb064b4636340631061436320321061b021b0b260b430b130b310
private theorem box27034_1_gram177_checked : box27034_1_gram177.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram175_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram177_run (by decide +kernel)

def box27034_1_gram175 : Tree 12 := .split 1 0x6340 0 11 (85053579284114) box27034_1_gram176 box27034_1_gram177
private theorem box27034_1_gram175_checked : box27034_1_gram175.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram173_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram175_run box27034_1_gram175_left_eq box27034_1_gram175_right_eq box27034_1_gram176_checked box27034_1_gram177_checked

def box27034_1_gram173 : Tree 12 := .split 2 0x61436340 0 6 (62142239410324) box27034_1_gram174 box27034_1_gram175
private theorem box27034_1_gram173_checked : box27034_1_gram173.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram172_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram173_run box27034_1_gram173_left_eq box27034_1_gram173_right_eq box27034_1_gram174_checked box27034_1_gram175_checked

private def box27034_1_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram172_right.bind (run row27034Orientation.signs 2 0x61436340))).map Grid.toRows)
private def box27034_1_gram178_run0 : Option (Grid 12) := box27034_1_gram178_run0Rows.map Grid.ofRows
private theorem box27034_1_gram178_run0_eq : (box27034_1_gram172_right.bind (run row27034Orientation.signs 2 0x61436340)) = box27034_1_gram178_run0 := by decide +kernel

private theorem box27034_1_gram178_run : box27034_1_gram172_right.bind (run row27034Orientation.signs 2 0x61436340) = box27034_1_gram178_run0 :=
  box27034_1_gram178_run0_eq

private def box27034_1_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram178_run0 0 0 0 6 (62142239410324) false).map Grid.toRows)
private def box27034_1_gram178_left : Option (Grid 12) := box27034_1_gram178_leftRows.map Grid.ofRows
private theorem box27034_1_gram178_left_eq : splitChild? row27034Orientation.signs box27034_1_gram178_run0 0 0 0 6 (62142239410324) false = box27034_1_gram178_left := by decide +kernel

private def box27034_1_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram178_run0 0 0 0 6 (62142239410324) true).map Grid.toRows)
private def box27034_1_gram178_right : Option (Grid 12) := box27034_1_gram178_rightRows.map Grid.ofRows
private theorem box27034_1_gram178_right_eq : splitChild? row27034Orientation.signs box27034_1_gram178_run0 0 0 0 6 (62142239410324) true = box27034_1_gram178_right := by decide +kernel

private def box27034_1_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram178_left.bind (run row27034Orientation.signs 4 0x41b0b460b1606140))).map Grid.toRows)
private def box27034_1_gram179_run0 : Option (Grid 12) := box27034_1_gram179_run0Rows.map Grid.ofRows
private theorem box27034_1_gram179_run0_eq : (box27034_1_gram178_left.bind (run row27034Orientation.signs 4 0x41b0b460b1606140)) = box27034_1_gram179_run0 := by decide +kernel

private theorem box27034_1_gram179_run : box27034_1_gram178_left.bind (run row27034Orientation.signs 4 0x41b0b460b1606140) = box27034_1_gram179_run0 :=
  box27034_1_gram179_run0_eq

def box27034_1_gram179 : Tree 12 := .close 4 0x41b0b460b1606140
private theorem box27034_1_gram179_checked : box27034_1_gram179.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram178_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram179_run (by decide +kernel)

private def box27034_1_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram178_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_1_gram180_run0 : Option (Grid 12) := box27034_1_gram180_run0Rows.map Grid.ofRows
private theorem box27034_1_gram180_run0_eq : (box27034_1_gram178_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_1_gram180_run0 := by decide +kernel

private theorem box27034_1_gram180_run : box27034_1_gram178_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_1_gram180_run0 :=
  box27034_1_gram180_run0_eq

def box27034_1_gram180 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_1_gram180_checked : box27034_1_gram180.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram178_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram180_run (by decide +kernel)

def box27034_1_gram178 : Tree 12 := .split 2 0x61436340 0 6 (62142239410324) box27034_1_gram179 box27034_1_gram180
private theorem box27034_1_gram178_checked : box27034_1_gram178.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram172_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram178_run box27034_1_gram178_left_eq box27034_1_gram178_right_eq box27034_1_gram179_checked box27034_1_gram180_checked

def box27034_1_gram172 : Tree 12 := .split 2 0xb430b310 4 6 (-62142239410325) box27034_1_gram173 box27034_1_gram178
private theorem box27034_1_gram172_checked : box27034_1_gram172.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram160_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram172_run box27034_1_gram172_left_eq box27034_1_gram172_right_eq box27034_1_gram173_checked box27034_1_gram178_checked

def box27034_1_gram160 : Tree 12 := .split 1 0x6140 0 11 (61158944150461) box27034_1_gram161 box27034_1_gram172
private theorem box27034_1_gram160_checked : box27034_1_gram160.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram90_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram160_run box27034_1_gram160_left_eq box27034_1_gram160_right_eq box27034_1_gram161_checked box27034_1_gram172_checked

def box27034_1_gram90 : Tree 12 := .split 1 0x6320 4 6 (-109603744591010) box27034_1_gram91 box27034_1_gram160
theorem box27034_1_gram90_checked : box27034_1_gram90.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram89_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram90_run box27034_1_gram90_left_eq box27034_1_gram90_right_eq box27034_1_gram91_checked box27034_1_gram160_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
