module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box21.Bounds

/-! # Gram checks for row 19941 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_21_gram305_run : box19941_21_gram181_right.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram181_right :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram181_right

private def box19941_21_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram181_right 0 0 1 11 (70675871172963) false).map Grid.toRows)
private def box19941_21_gram305_left : Option (Grid 12) := box19941_21_gram305_leftRows.map Grid.ofRows
private theorem box19941_21_gram305_left_eq : splitChild? row19941Orientation.signs box19941_21_gram181_right 0 0 1 11 (70675871172963) false = box19941_21_gram305_left := by decide +kernel

private def box19941_21_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram181_right 0 0 1 11 (70675871172963) true).map Grid.toRows)
private def box19941_21_gram305_right : Option (Grid 12) := box19941_21_gram305_rightRows.map Grid.ofRows
private theorem box19941_21_gram305_right_eq : splitChild? row19941Orientation.signs box19941_21_gram181_right 0 0 1 11 (70675871172963) true = box19941_21_gram305_right := by decide +kernel

private theorem box19941_21_gram306_run : box19941_21_gram305_left.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram305_left :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram305_left

private def box19941_21_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram305_left 0 0 3 11 (-70675871172964) false).map Grid.toRows)
private def box19941_21_gram306_left : Option (Grid 12) := box19941_21_gram306_leftRows.map Grid.ofRows
private theorem box19941_21_gram306_left_eq : splitChild? row19941Orientation.signs box19941_21_gram305_left 0 0 3 11 (-70675871172964) false = box19941_21_gram306_left := by decide +kernel

private def box19941_21_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram305_left 0 0 3 11 (-70675871172964) true).map Grid.toRows)
private def box19941_21_gram306_right : Option (Grid 12) := box19941_21_gram306_rightRows.map Grid.ofRows
private theorem box19941_21_gram306_right_eq : splitChild? row19941Orientation.signs box19941_21_gram305_left 0 0 3 11 (-70675871172964) true = box19941_21_gram306_right := by decide +kernel

private theorem box19941_21_gram307_run : box19941_21_gram306_left.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram306_left :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram306_left

private def box19941_21_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram306_left 0 0 4 11 (162126409134170) false).map Grid.toRows)
private def box19941_21_gram307_left : Option (Grid 12) := box19941_21_gram307_leftRows.map Grid.ofRows
private theorem box19941_21_gram307_left_eq : splitChild? row19941Orientation.signs box19941_21_gram306_left 0 0 4 11 (162126409134170) false = box19941_21_gram307_left := by decide +kernel

private def box19941_21_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram306_left 0 0 4 11 (162126409134170) true).map Grid.toRows)
private def box19941_21_gram307_right : Option (Grid 12) := box19941_21_gram307_rightRows.map Grid.ofRows
private theorem box19941_21_gram307_right_eq : splitChild? row19941Orientation.signs box19941_21_gram306_left 0 0 4 11 (162126409134170) true = box19941_21_gram307_right := by decide +kernel

private theorem box19941_21_gram308_run : box19941_21_gram307_left.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram307_left :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram307_left

private def box19941_21_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram307_left 0 0 1 11 (47813236682661) false).map Grid.toRows)
private def box19941_21_gram308_left : Option (Grid 12) := box19941_21_gram308_leftRows.map Grid.ofRows
private theorem box19941_21_gram308_left_eq : splitChild? row19941Orientation.signs box19941_21_gram307_left 0 0 1 11 (47813236682661) false = box19941_21_gram308_left := by decide +kernel

private def box19941_21_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram307_left 0 0 1 11 (47813236682661) true).map Grid.toRows)
private def box19941_21_gram308_right : Option (Grid 12) := box19941_21_gram308_rightRows.map Grid.ofRows
private theorem box19941_21_gram308_right_eq : splitChild? row19941Orientation.signs box19941_21_gram307_left 0 0 1 11 (47813236682661) true = box19941_21_gram308_right := by decide +kernel

private def box19941_21_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram308_left.bind (run row19941Orientation.signs 21 0xb052b2533240b310b05242b5b253b3104310b210b0525041432143b0b21040b1b03142b5b05254b1b231))).map Grid.toRows)
private def box19941_21_gram309_run0 : Option (Grid 12) := box19941_21_gram309_run0Rows.map Grid.ofRows
private theorem box19941_21_gram309_run0_eq : (box19941_21_gram308_left.bind (run row19941Orientation.signs 21 0xb052b2533240b310b05242b5b253b3104310b210b0525041432143b0b21040b1b03142b5b05254b1b231)) = box19941_21_gram309_run0 := by decide +kernel

private theorem box19941_21_gram309_run : box19941_21_gram308_left.bind (run row19941Orientation.signs 21 0xb052b2533240b310b05242b5b253b3104310b210b0525041432143b0b21040b1b03142b5b05254b1b231) = box19941_21_gram309_run0 :=
  box19941_21_gram309_run0_eq

private def box19941_21_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram309_run0 0 0 4 11 (139263774643868) false).map Grid.toRows)
private def box19941_21_gram309_left : Option (Grid 12) := box19941_21_gram309_leftRows.map Grid.ofRows
private theorem box19941_21_gram309_left_eq : splitChild? row19941Orientation.signs box19941_21_gram309_run0 0 0 4 11 (139263774643868) false = box19941_21_gram309_left := by decide +kernel

private def box19941_21_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram309_run0 0 0 4 11 (139263774643868) true).map Grid.toRows)
private def box19941_21_gram309_right : Option (Grid 12) := box19941_21_gram309_rightRows.map Grid.ofRows
private theorem box19941_21_gram309_right_eq : splitChild? row19941Orientation.signs box19941_21_gram309_run0 0 0 4 11 (139263774643868) true = box19941_21_gram309_right := by decide +kernel

private def box19941_21_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram309_left.bind (run row19941Orientation.signs 11 0x43b554b3536265323240632042b554b3605243b1b310))).map Grid.toRows)
private def box19941_21_gram310_run0 : Option (Grid 12) := box19941_21_gram310_run0Rows.map Grid.ofRows
private theorem box19941_21_gram310_run0_eq : (box19941_21_gram309_left.bind (run row19941Orientation.signs 11 0x43b554b3536265323240632042b554b3605243b1b310)) = box19941_21_gram310_run0 := by decide +kernel

private theorem box19941_21_gram310_run : box19941_21_gram309_left.bind (run row19941Orientation.signs 11 0x43b554b3536265323240632042b554b3605243b1b310) = box19941_21_gram310_run0 :=
  box19941_21_gram310_run0_eq

def box19941_21_gram310 : Tree 12 := .close 11 0x43b554b3536265323240632042b554b3605243b1b310
private theorem box19941_21_gram310_checked : box19941_21_gram310.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram309_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram310_run (by decide +kernel)

private def box19941_21_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram309_right.bind (run row19941Orientation.signs 7 0x304143b554b354b143b140b1b310))).map Grid.toRows)
private def box19941_21_gram311_run0 : Option (Grid 12) := box19941_21_gram311_run0Rows.map Grid.ofRows
private theorem box19941_21_gram311_run0_eq : (box19941_21_gram309_right.bind (run row19941Orientation.signs 7 0x304143b554b354b143b140b1b310)) = box19941_21_gram311_run0 := by decide +kernel

private theorem box19941_21_gram311_run : box19941_21_gram309_right.bind (run row19941Orientation.signs 7 0x304143b554b354b143b140b1b310) = box19941_21_gram311_run0 :=
  box19941_21_gram311_run0_eq

def box19941_21_gram311 : Tree 12 := .close 7 0x304143b554b354b143b140b1b310
private theorem box19941_21_gram311_checked : box19941_21_gram311.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram309_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram311_run (by decide +kernel)

def box19941_21_gram309 : Tree 12 := .split 21 0xb052b2533240b310b05242b5b253b3104310b210b0525041432143b0b21040b1b03142b5b05254b1b231 4 11 (139263774643868) box19941_21_gram310 box19941_21_gram311
private theorem box19941_21_gram309_checked : box19941_21_gram309.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram308_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram309_run box19941_21_gram309_left_eq box19941_21_gram309_right_eq box19941_21_gram310_checked box19941_21_gram311_checked

private def box19941_21_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram308_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_21_gram312_run0 : Option (Grid 12) := box19941_21_gram312_run0Rows.map Grid.ofRows
private theorem box19941_21_gram312_run0_eq : (box19941_21_gram308_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_21_gram312_run0 := by decide +kernel

private theorem box19941_21_gram312_run : box19941_21_gram308_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_21_gram312_run0 :=
  box19941_21_gram312_run0_eq

private def box19941_21_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram312_run0 0 0 3 11 (-93538505663266) false).map Grid.toRows)
private def box19941_21_gram312_left : Option (Grid 12) := box19941_21_gram312_leftRows.map Grid.ofRows
private theorem box19941_21_gram312_left_eq : splitChild? row19941Orientation.signs box19941_21_gram312_run0 0 0 3 11 (-93538505663266) false = box19941_21_gram312_left := by decide +kernel

private def box19941_21_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram312_run0 0 0 3 11 (-93538505663266) true).map Grid.toRows)
private def box19941_21_gram312_right : Option (Grid 12) := box19941_21_gram312_rightRows.map Grid.ofRows
private theorem box19941_21_gram312_right_eq : splitChild? row19941Orientation.signs box19941_21_gram312_run0 0 0 3 11 (-93538505663266) true = box19941_21_gram312_right := by decide +kernel

private def box19941_21_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram312_left.bind (run row19941Orientation.signs 2 0x74bab731))).map Grid.toRows)
private def box19941_21_gram313_run0 : Option (Grid 12) := box19941_21_gram313_run0Rows.map Grid.ofRows
private theorem box19941_21_gram313_run0_eq : (box19941_21_gram312_left.bind (run row19941Orientation.signs 2 0x74bab731)) = box19941_21_gram313_run0 := by decide +kernel

private theorem box19941_21_gram313_run : box19941_21_gram312_left.bind (run row19941Orientation.signs 2 0x74bab731) = box19941_21_gram313_run0 :=
  box19941_21_gram313_run0_eq

private def box19941_21_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram313_run0 0 0 4 11 (139263774643868) false).map Grid.toRows)
private def box19941_21_gram313_left : Option (Grid 12) := box19941_21_gram313_leftRows.map Grid.ofRows
private theorem box19941_21_gram313_left_eq : splitChild? row19941Orientation.signs box19941_21_gram313_run0 0 0 4 11 (139263774643868) false = box19941_21_gram313_left := by decide +kernel

private def box19941_21_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram313_run0 0 0 4 11 (139263774643868) true).map Grid.toRows)
private def box19941_21_gram313_right : Option (Grid 12) := box19941_21_gram313_rightRows.map Grid.ofRows
private theorem box19941_21_gram313_right_eq : splitChild? row19941Orientation.signs box19941_21_gram313_run0 0 0 4 11 (139263774643868) true = box19941_21_gram313_right := by decide +kernel

private def box19941_21_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram313_left.bind (run row19941Orientation.signs 8 0x71b575b475a4a5b174b1b7a1a1b454b1))).map Grid.toRows)
private def box19941_21_gram314_run0 : Option (Grid 12) := box19941_21_gram314_run0Rows.map Grid.ofRows
private theorem box19941_21_gram314_run0_eq : (box19941_21_gram313_left.bind (run row19941Orientation.signs 8 0x71b575b475a4a5b174b1b7a1a1b454b1)) = box19941_21_gram314_run0 := by decide +kernel

private theorem box19941_21_gram314_run : box19941_21_gram313_left.bind (run row19941Orientation.signs 8 0x71b575b475a4a5b174b1b7a1a1b454b1) = box19941_21_gram314_run0 :=
  box19941_21_gram314_run0_eq

def box19941_21_gram314 : Tree 12 := .close 8 0x71b575b475a4a5b174b1b7a1a1b454b1
private theorem box19941_21_gram314_checked : box19941_21_gram314.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram313_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram314_run (by decide +kernel)

private def box19941_21_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram313_right.bind (run row19941Orientation.signs 8 0x807487b370b3b07370b1b7a1a1b484b0))).map Grid.toRows)
private def box19941_21_gram315_run0 : Option (Grid 12) := box19941_21_gram315_run0Rows.map Grid.ofRows
private theorem box19941_21_gram315_run0_eq : (box19941_21_gram313_right.bind (run row19941Orientation.signs 8 0x807487b370b3b07370b1b7a1a1b484b0)) = box19941_21_gram315_run0 := by decide +kernel

private theorem box19941_21_gram315_run : box19941_21_gram313_right.bind (run row19941Orientation.signs 8 0x807487b370b3b07370b1b7a1a1b484b0) = box19941_21_gram315_run0 :=
  box19941_21_gram315_run0_eq

def box19941_21_gram315 : Tree 12 := .close 8 0x807487b370b3b07370b1b7a1a1b484b0
private theorem box19941_21_gram315_checked : box19941_21_gram315.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram313_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram315_run (by decide +kernel)

def box19941_21_gram313 : Tree 12 := .split 2 0x74bab731 4 11 (139263774643868) box19941_21_gram314 box19941_21_gram315
private theorem box19941_21_gram313_checked : box19941_21_gram313.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram312_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram313_run box19941_21_gram313_left_eq box19941_21_gram313_right_eq box19941_21_gram314_checked box19941_21_gram315_checked

private def box19941_21_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram312_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_21_gram316_run0 : Option (Grid 12) := box19941_21_gram316_run0Rows.map Grid.ofRows
private theorem box19941_21_gram316_run0_eq : (box19941_21_gram312_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_21_gram316_run0 := by decide +kernel

private theorem box19941_21_gram316_run : box19941_21_gram312_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_21_gram316_run0 :=
  box19941_21_gram316_run0_eq

def box19941_21_gram316 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_21_gram316_checked : box19941_21_gram316.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram312_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram316_run (by decide +kernel)

def box19941_21_gram312 : Tree 12 := .split 1 0xb051 3 11 (-93538505663266) box19941_21_gram313 box19941_21_gram316
private theorem box19941_21_gram312_checked : box19941_21_gram312.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram308_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram312_run box19941_21_gram312_left_eq box19941_21_gram312_right_eq box19941_21_gram313_checked box19941_21_gram316_checked

def box19941_21_gram308 : Tree 12 := .split 0 0x0 1 11 (47813236682661) box19941_21_gram309 box19941_21_gram312
private theorem box19941_21_gram308_checked : box19941_21_gram308.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram307_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram308_run box19941_21_gram308_left_eq box19941_21_gram308_right_eq box19941_21_gram309_checked box19941_21_gram312_checked

private theorem box19941_21_gram317_run : box19941_21_gram307_right.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram307_right :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram307_right

private def box19941_21_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram307_right 0 0 4 11 (184989043624472) false).map Grid.toRows)
private def box19941_21_gram317_left : Option (Grid 12) := box19941_21_gram317_leftRows.map Grid.ofRows
private theorem box19941_21_gram317_left_eq : splitChild? row19941Orientation.signs box19941_21_gram307_right 0 0 4 11 (184989043624472) false = box19941_21_gram317_left := by decide +kernel

private def box19941_21_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram307_right 0 0 4 11 (184989043624472) true).map Grid.toRows)
private def box19941_21_gram317_right : Option (Grid 12) := box19941_21_gram317_rightRows.map Grid.ofRows
private theorem box19941_21_gram317_right_eq : splitChild? row19941Orientation.signs box19941_21_gram307_right 0 0 4 11 (184989043624472) true = box19941_21_gram317_right := by decide +kernel

private theorem box19941_21_gram318_run : box19941_21_gram317_left.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram317_left :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram317_left

private def box19941_21_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram317_left 0 0 3 11 (-93538505663266) false).map Grid.toRows)
private def box19941_21_gram318_left : Option (Grid 12) := box19941_21_gram318_leftRows.map Grid.ofRows
private theorem box19941_21_gram318_left_eq : splitChild? row19941Orientation.signs box19941_21_gram317_left 0 0 3 11 (-93538505663266) false = box19941_21_gram318_left := by decide +kernel

private def box19941_21_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram317_left 0 0 3 11 (-93538505663266) true).map Grid.toRows)
private def box19941_21_gram318_right : Option (Grid 12) := box19941_21_gram318_rightRows.map Grid.ofRows
private theorem box19941_21_gram318_right_eq : splitChild? row19941Orientation.signs box19941_21_gram317_left 0 0 3 11 (-93538505663266) true = box19941_21_gram318_right := by decide +kernel

private theorem box19941_21_gram319_run : box19941_21_gram318_left.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram318_left :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram318_left

private def box19941_21_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram318_left 0 0 1 11 (50837928868813) false).map Grid.toRows)
private def box19941_21_gram319_left : Option (Grid 12) := box19941_21_gram319_leftRows.map Grid.ofRows
private theorem box19941_21_gram319_left_eq : splitChild? row19941Orientation.signs box19941_21_gram318_left 0 0 1 11 (50837928868813) false = box19941_21_gram319_left := by decide +kernel

private def box19941_21_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram318_left 0 0 1 11 (50837928868813) true).map Grid.toRows)
private def box19941_21_gram319_right : Option (Grid 12) := box19941_21_gram319_rightRows.map Grid.ofRows
private theorem box19941_21_gram319_right_eq : splitChild? row19941Orientation.signs box19941_21_gram318_left 0 0 1 11 (50837928868813) true = box19941_21_gram319_right := by decide +kernel

private def box19941_21_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram319_left.bind (run row19941Orientation.signs 3 0x10b3b041b031))).map Grid.toRows)
private def box19941_21_gram320_run0 : Option (Grid 12) := box19941_21_gram320_run0Rows.map Grid.ofRows
private theorem box19941_21_gram320_run0_eq : (box19941_21_gram319_left.bind (run row19941Orientation.signs 3 0x10b3b041b031)) = box19941_21_gram320_run0 := by decide +kernel

private theorem box19941_21_gram320_run : box19941_21_gram319_left.bind (run row19941Orientation.signs 3 0x10b3b041b031) = box19941_21_gram320_run0 :=
  box19941_21_gram320_run0_eq

def box19941_21_gram320 : Tree 12 := .close 3 0x10b3b041b031
private theorem box19941_21_gram320_checked : box19941_21_gram320.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram319_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram320_run (by decide +kernel)

private def box19941_21_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram319_right.bind (run row19941Orientation.signs 9 0x807487b370b3b7a174ba84b9a1b4b051b731))).map Grid.toRows)
private def box19941_21_gram321_run0 : Option (Grid 12) := box19941_21_gram321_run0Rows.map Grid.ofRows
private theorem box19941_21_gram321_run0_eq : (box19941_21_gram319_right.bind (run row19941Orientation.signs 9 0x807487b370b3b7a174ba84b9a1b4b051b731)) = box19941_21_gram321_run0 := by decide +kernel

private theorem box19941_21_gram321_run : box19941_21_gram319_right.bind (run row19941Orientation.signs 9 0x807487b370b3b7a174ba84b9a1b4b051b731) = box19941_21_gram321_run0 :=
  box19941_21_gram321_run0_eq

def box19941_21_gram321 : Tree 12 := .close 9 0x807487b370b3b7a174ba84b9a1b4b051b731
private theorem box19941_21_gram321_checked : box19941_21_gram321.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram319_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram321_run (by decide +kernel)

def box19941_21_gram319 : Tree 12 := .split 0 0x0 1 11 (50837928868813) box19941_21_gram320 box19941_21_gram321
private theorem box19941_21_gram319_checked : box19941_21_gram319.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram318_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram319_run box19941_21_gram319_left_eq box19941_21_gram319_right_eq box19941_21_gram320_checked box19941_21_gram321_checked

private def box19941_21_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram318_right.bind (run row19941Orientation.signs 3 0x52b3b253b231))).map Grid.toRows)
private def box19941_21_gram322_run0 : Option (Grid 12) := box19941_21_gram322_run0Rows.map Grid.ofRows
private theorem box19941_21_gram322_run0_eq : (box19941_21_gram318_right.bind (run row19941Orientation.signs 3 0x52b3b253b231)) = box19941_21_gram322_run0 := by decide +kernel

private theorem box19941_21_gram322_run : box19941_21_gram318_right.bind (run row19941Orientation.signs 3 0x52b3b253b231) = box19941_21_gram322_run0 :=
  box19941_21_gram322_run0_eq

def box19941_21_gram322 : Tree 12 := .close 3 0x52b3b253b231
private theorem box19941_21_gram322_checked : box19941_21_gram322.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram318_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram322_run (by decide +kernel)

def box19941_21_gram318 : Tree 12 := .split 0 0x0 3 11 (-93538505663266) box19941_21_gram319 box19941_21_gram322
private theorem box19941_21_gram318_checked : box19941_21_gram318.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram317_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram318_run box19941_21_gram318_left_eq box19941_21_gram318_right_eq box19941_21_gram319_checked box19941_21_gram322_checked

private def box19941_21_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram317_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_21_gram323_run0 : Option (Grid 12) := box19941_21_gram323_run0Rows.map Grid.ofRows
private theorem box19941_21_gram323_run0_eq : (box19941_21_gram317_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_21_gram323_run0 := by decide +kernel

private theorem box19941_21_gram323_run : box19941_21_gram317_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_21_gram323_run0 :=
  box19941_21_gram323_run0_eq

def box19941_21_gram323 : Tree 12 := .close 1 0xb084
private theorem box19941_21_gram323_checked : box19941_21_gram323.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram317_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram323_run (by decide +kernel)

def box19941_21_gram317 : Tree 12 := .split 0 0x0 4 11 (184989043624472) box19941_21_gram318 box19941_21_gram323
private theorem box19941_21_gram317_checked : box19941_21_gram317.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram307_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram317_run box19941_21_gram317_left_eq box19941_21_gram317_right_eq box19941_21_gram318_checked box19941_21_gram323_checked

def box19941_21_gram307 : Tree 12 := .split 0 0x0 4 11 (162126409134170) box19941_21_gram308 box19941_21_gram317
private theorem box19941_21_gram307_checked : box19941_21_gram307.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram306_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram307_run box19941_21_gram307_left_eq box19941_21_gram307_right_eq box19941_21_gram308_checked box19941_21_gram317_checked

private def box19941_21_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram306_right.bind (run row19941Orientation.signs 2 0xb253b231))).map Grid.toRows)
private def box19941_21_gram324_run0 : Option (Grid 12) := box19941_21_gram324_run0Rows.map Grid.ofRows
private theorem box19941_21_gram324_run0_eq : (box19941_21_gram306_right.bind (run row19941Orientation.signs 2 0xb253b231)) = box19941_21_gram324_run0 := by decide +kernel

private theorem box19941_21_gram324_run : box19941_21_gram306_right.bind (run row19941Orientation.signs 2 0xb253b231) = box19941_21_gram324_run0 :=
  box19941_21_gram324_run0_eq

def box19941_21_gram324 : Tree 12 := .close 2 0xb253b231
private theorem box19941_21_gram324_checked : box19941_21_gram324.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram306_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram324_run (by decide +kernel)

def box19941_21_gram306 : Tree 12 := .split 0 0x0 3 11 (-70675871172964) box19941_21_gram307 box19941_21_gram324
private theorem box19941_21_gram306_checked : box19941_21_gram306.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram305_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram306_run box19941_21_gram306_left_eq box19941_21_gram306_right_eq box19941_21_gram307_checked box19941_21_gram324_checked

private theorem box19941_21_gram325_run : box19941_21_gram305_right.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram305_right :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram305_right

private def box19941_21_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram305_right 0 0 3 11 (-70675871172964) false).map Grid.toRows)
private def box19941_21_gram325_left : Option (Grid 12) := box19941_21_gram325_leftRows.map Grid.ofRows
private theorem box19941_21_gram325_left_eq : splitChild? row19941Orientation.signs box19941_21_gram305_right 0 0 3 11 (-70675871172964) false = box19941_21_gram325_left := by decide +kernel

private def box19941_21_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram305_right 0 0 3 11 (-70675871172964) true).map Grid.toRows)
private def box19941_21_gram325_right : Option (Grid 12) := box19941_21_gram325_rightRows.map Grid.ofRows
private theorem box19941_21_gram325_right_eq : splitChild? row19941Orientation.signs box19941_21_gram305_right 0 0 3 11 (-70675871172964) true = box19941_21_gram325_right := by decide +kernel

private theorem box19941_21_gram326_run : box19941_21_gram325_left.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram325_left :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram325_left

private def box19941_21_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram325_left 0 0 4 11 (162126409134170) false).map Grid.toRows)
private def box19941_21_gram326_left : Option (Grid 12) := box19941_21_gram326_leftRows.map Grid.ofRows
private theorem box19941_21_gram326_left_eq : splitChild? row19941Orientation.signs box19941_21_gram325_left 0 0 4 11 (162126409134170) false = box19941_21_gram326_left := by decide +kernel

private def box19941_21_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram325_left 0 0 4 11 (162126409134170) true).map Grid.toRows)
private def box19941_21_gram326_right : Option (Grid 12) := box19941_21_gram326_rightRows.map Grid.ofRows
private theorem box19941_21_gram326_right_eq : splitChild? row19941Orientation.signs box19941_21_gram325_left 0 0 4 11 (162126409134170) true = box19941_21_gram326_right := by decide +kernel

private theorem box19941_21_gram327_run : box19941_21_gram326_left.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram326_left :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram326_left

private def box19941_21_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram326_left 0 0 1 11 (93538505663265) false).map Grid.toRows)
private def box19941_21_gram327_left : Option (Grid 12) := box19941_21_gram327_leftRows.map Grid.ofRows
private theorem box19941_21_gram327_left_eq : splitChild? row19941Orientation.signs box19941_21_gram326_left 0 0 1 11 (93538505663265) false = box19941_21_gram327_left := by decide +kernel

private def box19941_21_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram326_left 0 0 1 11 (93538505663265) true).map Grid.toRows)
private def box19941_21_gram327_right : Option (Grid 12) := box19941_21_gram327_rightRows.map Grid.ofRows
private theorem box19941_21_gram327_right_eq : splitChild? row19941Orientation.signs box19941_21_gram326_left 0 0 1 11 (93538505663265) true = box19941_21_gram327_right := by decide +kernel

private def box19941_21_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram327_left.bind (run row19941Orientation.signs 2 0xa1b4b251))).map Grid.toRows)
private def box19941_21_gram328_run0 : Option (Grid 12) := box19941_21_gram328_run0Rows.map Grid.ofRows
private theorem box19941_21_gram328_run0_eq : (box19941_21_gram327_left.bind (run row19941Orientation.signs 2 0xa1b4b251)) = box19941_21_gram328_run0 := by decide +kernel

private theorem box19941_21_gram328_run : box19941_21_gram327_left.bind (run row19941Orientation.signs 2 0xa1b4b251) = box19941_21_gram328_run0 :=
  box19941_21_gram328_run0_eq

private def box19941_21_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram328_run0 0 0 3 11 (-93538505663266) false).map Grid.toRows)
private def box19941_21_gram328_left : Option (Grid 12) := box19941_21_gram328_leftRows.map Grid.ofRows
private theorem box19941_21_gram328_left_eq : splitChild? row19941Orientation.signs box19941_21_gram328_run0 0 0 3 11 (-93538505663266) false = box19941_21_gram328_left := by decide +kernel

private def box19941_21_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram328_run0 0 0 3 11 (-93538505663266) true).map Grid.toRows)
private def box19941_21_gram328_right : Option (Grid 12) := box19941_21_gram328_rightRows.map Grid.ofRows
private theorem box19941_21_gram328_right_eq : splitChild? row19941Orientation.signs box19941_21_gram328_run0 0 0 3 11 (-93538505663266) true = box19941_21_gram328_right := by decide +kernel

private def box19941_21_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram328_left.bind (run row19941Orientation.signs 8 0xb1a771b4b7a474b1b7a1b74174bab731))).map Grid.toRows)
private def box19941_21_gram329_run0 : Option (Grid 12) := box19941_21_gram329_run0Rows.map Grid.ofRows
private theorem box19941_21_gram329_run0_eq : (box19941_21_gram328_left.bind (run row19941Orientation.signs 8 0xb1a771b4b7a474b1b7a1b74174bab731)) = box19941_21_gram329_run0 := by decide +kernel

private theorem box19941_21_gram329_run : box19941_21_gram328_left.bind (run row19941Orientation.signs 8 0xb1a771b4b7a474b1b7a1b74174bab731) = box19941_21_gram329_run0 :=
  box19941_21_gram329_run0_eq

def box19941_21_gram329 : Tree 12 := .close 8 0xb1a771b4b7a474b1b7a1b74174bab731
private theorem box19941_21_gram329_checked : box19941_21_gram329.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram328_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram329_run (by decide +kernel)

private def box19941_21_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram328_right.bind (run row19941Orientation.signs 5 0x312021b3b253215353b1))).map Grid.toRows)
private def box19941_21_gram330_run0 : Option (Grid 12) := box19941_21_gram330_run0Rows.map Grid.ofRows
private theorem box19941_21_gram330_run0_eq : (box19941_21_gram328_right.bind (run row19941Orientation.signs 5 0x312021b3b253215353b1)) = box19941_21_gram330_run0 := by decide +kernel

private theorem box19941_21_gram330_run : box19941_21_gram328_right.bind (run row19941Orientation.signs 5 0x312021b3b253215353b1) = box19941_21_gram330_run0 :=
  box19941_21_gram330_run0_eq

def box19941_21_gram330 : Tree 12 := .close 5 0x312021b3b253215353b1
private theorem box19941_21_gram330_checked : box19941_21_gram330.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram328_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram330_run (by decide +kernel)

def box19941_21_gram328 : Tree 12 := .split 2 0xa1b4b251 3 11 (-93538505663266) box19941_21_gram329 box19941_21_gram330
private theorem box19941_21_gram328_checked : box19941_21_gram328.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram327_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram328_run box19941_21_gram328_left_eq box19941_21_gram328_right_eq box19941_21_gram329_checked box19941_21_gram330_checked

private def box19941_21_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram327_right.bind (run row19941Orientation.signs 32 0x9621213061209210321060b9219691749074916290626152653263916081867192719761726187419041612084b981b961b9b6a7b7a46194b974a674917472536032b74174ba64b993b8649797b4b7a4b974b671b74174bab74174bab74174bab051b731))).map Grid.toRows)
private def box19941_21_gram331_run0 : Option (Grid 12) := box19941_21_gram331_run0Rows.map Grid.ofRows
private theorem box19941_21_gram331_run0_eq : (box19941_21_gram327_right.bind (run row19941Orientation.signs 32 0x9621213061209210321060b9219691749074916290626152653263916081867192719761726187419041612084b981b961b9b6a7b7a46194b974a674917472536032b74174ba64b993b8649797b4b7a4b974b671b74174bab74174bab74174bab051b731)) = box19941_21_gram331_run0 := by decide +kernel

private def box19941_21_gram331_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram331_run0.bind (run row19941Orientation.signs 18 0x9621213061209210321060b9219691749074916290626152653263916081867192719761))).map Grid.toRows)
private def box19941_21_gram331_run32 : Option (Grid 12) := box19941_21_gram331_run32Rows.map Grid.ofRows
private theorem box19941_21_gram331_run32_eq : (box19941_21_gram331_run0.bind (run row19941Orientation.signs 18 0x9621213061209210321060b9219691749074916290626152653263916081867192719761)) = box19941_21_gram331_run32 := by decide +kernel

private theorem box19941_21_gram331_run : box19941_21_gram327_right.bind (run row19941Orientation.signs 50 0x9621213061209210321060b9219691749074916290626152653263916081867192719761726187419041612084b981b961b9b6a7b7a46194b974a674917472536032b74174ba64b993b8649797b4b7a4b974b671b74174bab74174bab74174bab051b731) = box19941_21_gram331_run32 :=
  run_from_eq row19941Orientation.signs 32 18 0x9621213061209210321060b9219691749074916290626152653263916081867192719761726187419041612084b981b961b9b6a7b7a46194b974a674917472536032b74174ba64b993b8649797b4b7a4b974b671b74174bab74174bab74174bab051b731 box19941_21_gram331_run0_eq (box19941_21_gram331_run32_eq)

def box19941_21_gram331 : Tree 12 := .close 50 0x9621213061209210321060b9219691749074916290626152653263916081867192719761726187419041612084b981b961b9b6a7b7a46194b974a674917472536032b74174ba64b993b8649797b4b7a4b974b671b74174bab74174bab74174bab051b731
private theorem box19941_21_gram331_checked : box19941_21_gram331.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram327_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram331_run (by decide +kernel)

def box19941_21_gram327 : Tree 12 := .split 0 0x0 1 11 (93538505663265) box19941_21_gram328 box19941_21_gram331
private theorem box19941_21_gram327_checked : box19941_21_gram327.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram326_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram327_run box19941_21_gram327_left_eq box19941_21_gram327_right_eq box19941_21_gram328_checked box19941_21_gram331_checked

private theorem box19941_21_gram332_run : box19941_21_gram326_right.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram326_right :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram326_right

private def box19941_21_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram326_right 0 0 1 11 (93538505663265) false).map Grid.toRows)
private def box19941_21_gram332_left : Option (Grid 12) := box19941_21_gram332_leftRows.map Grid.ofRows
private theorem box19941_21_gram332_left_eq : splitChild? row19941Orientation.signs box19941_21_gram326_right 0 0 1 11 (93538505663265) false = box19941_21_gram332_left := by decide +kernel

private def box19941_21_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram326_right 0 0 1 11 (93538505663265) true).map Grid.toRows)
private def box19941_21_gram332_right : Option (Grid 12) := box19941_21_gram332_rightRows.map Grid.ofRows
private theorem box19941_21_gram332_right_eq : splitChild? row19941Orientation.signs box19941_21_gram326_right 0 0 1 11 (93538505663265) true = box19941_21_gram332_right := by decide +kernel

private def box19941_21_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram332_left.bind (run row19941Orientation.signs 1 0xb251))).map Grid.toRows)
private def box19941_21_gram333_run0 : Option (Grid 12) := box19941_21_gram333_run0Rows.map Grid.ofRows
private theorem box19941_21_gram333_run0_eq : (box19941_21_gram332_left.bind (run row19941Orientation.signs 1 0xb251)) = box19941_21_gram333_run0 := by decide +kernel

private theorem box19941_21_gram333_run : box19941_21_gram332_left.bind (run row19941Orientation.signs 1 0xb251) = box19941_21_gram333_run0 :=
  box19941_21_gram333_run0_eq

private def box19941_21_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram333_run0 0 0 4 11 (184989043624472) false).map Grid.toRows)
private def box19941_21_gram333_left : Option (Grid 12) := box19941_21_gram333_leftRows.map Grid.ofRows
private theorem box19941_21_gram333_left_eq : splitChild? row19941Orientation.signs box19941_21_gram333_run0 0 0 4 11 (184989043624472) false = box19941_21_gram333_left := by decide +kernel

private def box19941_21_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram333_run0 0 0 4 11 (184989043624472) true).map Grid.toRows)
private def box19941_21_gram333_right : Option (Grid 12) := box19941_21_gram333_rightRows.map Grid.ofRows
private theorem box19941_21_gram333_right_eq : splitChild? row19941Orientation.signs box19941_21_gram333_run0 0 0 4 11 (184989043624472) true = box19941_21_gram333_right := by decide +kernel

private def box19941_21_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram333_left.bind (run row19941Orientation.signs 2 0xa1b491b4))).map Grid.toRows)
private def box19941_21_gram334_run0 : Option (Grid 12) := box19941_21_gram334_run0Rows.map Grid.ofRows
private theorem box19941_21_gram334_run0_eq : (box19941_21_gram333_left.bind (run row19941Orientation.signs 2 0xa1b491b4)) = box19941_21_gram334_run0 := by decide +kernel

private theorem box19941_21_gram334_run : box19941_21_gram333_left.bind (run row19941Orientation.signs 2 0xa1b491b4) = box19941_21_gram334_run0 :=
  box19941_21_gram334_run0_eq

private def box19941_21_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram334_run0 0 0 3 11 (-93538505663266) false).map Grid.toRows)
private def box19941_21_gram334_left : Option (Grid 12) := box19941_21_gram334_leftRows.map Grid.ofRows
private theorem box19941_21_gram334_left_eq : splitChild? row19941Orientation.signs box19941_21_gram334_run0 0 0 3 11 (-93538505663266) false = box19941_21_gram334_left := by decide +kernel

private def box19941_21_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram334_run0 0 0 3 11 (-93538505663266) true).map Grid.toRows)
private def box19941_21_gram334_right : Option (Grid 12) := box19941_21_gram334_rightRows.map Grid.ofRows
private theorem box19941_21_gram334_right_eq : splitChild? row19941Orientation.signs box19941_21_gram334_run0 0 0 3 11 (-93538505663266) true = box19941_21_gram334_right := by decide +kernel

private def box19941_21_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram334_left.bind (run row19941Orientation.signs 6 0xb974b741974174ba71bab731))).map Grid.toRows)
private def box19941_21_gram335_run0 : Option (Grid 12) := box19941_21_gram335_run0Rows.map Grid.ofRows
private theorem box19941_21_gram335_run0_eq : (box19941_21_gram334_left.bind (run row19941Orientation.signs 6 0xb974b741974174ba71bab731)) = box19941_21_gram335_run0 := by decide +kernel

private theorem box19941_21_gram335_run : box19941_21_gram334_left.bind (run row19941Orientation.signs 6 0xb974b741974174ba71bab731) = box19941_21_gram335_run0 :=
  box19941_21_gram335_run0_eq

def box19941_21_gram335 : Tree 12 := .close 6 0xb974b741974174ba71bab731
private theorem box19941_21_gram335_checked : box19941_21_gram335.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram334_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram335_run (by decide +kernel)

private def box19941_21_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram334_right.bind (run row19941Orientation.signs 5 0x312021b3b253215353b1))).map Grid.toRows)
private def box19941_21_gram336_run0 : Option (Grid 12) := box19941_21_gram336_run0Rows.map Grid.ofRows
private theorem box19941_21_gram336_run0_eq : (box19941_21_gram334_right.bind (run row19941Orientation.signs 5 0x312021b3b253215353b1)) = box19941_21_gram336_run0 := by decide +kernel

private theorem box19941_21_gram336_run : box19941_21_gram334_right.bind (run row19941Orientation.signs 5 0x312021b3b253215353b1) = box19941_21_gram336_run0 :=
  box19941_21_gram336_run0_eq

def box19941_21_gram336 : Tree 12 := .close 5 0x312021b3b253215353b1
private theorem box19941_21_gram336_checked : box19941_21_gram336.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram334_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram336_run (by decide +kernel)

def box19941_21_gram334 : Tree 12 := .split 2 0xa1b491b4 3 11 (-93538505663266) box19941_21_gram335 box19941_21_gram336
private theorem box19941_21_gram334_checked : box19941_21_gram334.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram333_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram334_run box19941_21_gram334_left_eq box19941_21_gram334_right_eq box19941_21_gram335_checked box19941_21_gram336_checked

private def box19941_21_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram333_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_21_gram337_run0 : Option (Grid 12) := box19941_21_gram337_run0Rows.map Grid.ofRows
private theorem box19941_21_gram337_run0_eq : (box19941_21_gram333_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_21_gram337_run0 := by decide +kernel

private theorem box19941_21_gram337_run : box19941_21_gram333_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_21_gram337_run0 :=
  box19941_21_gram337_run0_eq

def box19941_21_gram337 : Tree 12 := .close 1 0xb084
private theorem box19941_21_gram337_checked : box19941_21_gram337.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram333_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram337_run (by decide +kernel)

def box19941_21_gram333 : Tree 12 := .split 1 0xb251 4 11 (184989043624472) box19941_21_gram334 box19941_21_gram337
private theorem box19941_21_gram333_checked : box19941_21_gram333.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram332_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram333_run box19941_21_gram333_left_eq box19941_21_gram333_right_eq box19941_21_gram334_checked box19941_21_gram337_checked

private def box19941_21_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram332_right.bind (run row19941Orientation.signs 22 0x74baa1b4b7a4708454b184b0b480874074bab7a4405174bab7a454b184b0b48074ba405154b1b251b051b731))).map Grid.toRows)
private def box19941_21_gram338_run0 : Option (Grid 12) := box19941_21_gram338_run0Rows.map Grid.ofRows
private theorem box19941_21_gram338_run0_eq : (box19941_21_gram332_right.bind (run row19941Orientation.signs 22 0x74baa1b4b7a4708454b184b0b480874074bab7a4405174bab7a454b184b0b48074ba405154b1b251b051b731)) = box19941_21_gram338_run0 := by decide +kernel

private theorem box19941_21_gram338_run : box19941_21_gram332_right.bind (run row19941Orientation.signs 22 0x74baa1b4b7a4708454b184b0b480874074bab7a4405174bab7a454b184b0b48074ba405154b1b251b051b731) = box19941_21_gram338_run0 :=
  box19941_21_gram338_run0_eq

private def box19941_21_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram338_run0 0 0 3 11 (-93538505663266) false).map Grid.toRows)
private def box19941_21_gram338_left : Option (Grid 12) := box19941_21_gram338_leftRows.map Grid.ofRows
private theorem box19941_21_gram338_left_eq : splitChild? row19941Orientation.signs box19941_21_gram338_run0 0 0 3 11 (-93538505663266) false = box19941_21_gram338_left := by decide +kernel

private def box19941_21_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram338_run0 0 0 3 11 (-93538505663266) true).map Grid.toRows)
private def box19941_21_gram338_right : Option (Grid 12) := box19941_21_gram338_rightRows.map Grid.ofRows
private theorem box19941_21_gram338_right_eq : splitChild? row19941Orientation.signs box19941_21_gram338_run0 0 0 3 11 (-93538505663266) true = box19941_21_gram338_right := by decide +kernel

private def box19941_21_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram338_left.bind (run row19941Orientation.signs 4 0x74ba74b9b7a1b731))).map Grid.toRows)
private def box19941_21_gram339_run0 : Option (Grid 12) := box19941_21_gram339_run0Rows.map Grid.ofRows
private theorem box19941_21_gram339_run0_eq : (box19941_21_gram338_left.bind (run row19941Orientation.signs 4 0x74ba74b9b7a1b731)) = box19941_21_gram339_run0 := by decide +kernel

private theorem box19941_21_gram339_run : box19941_21_gram338_left.bind (run row19941Orientation.signs 4 0x74ba74b9b7a1b731) = box19941_21_gram339_run0 :=
  box19941_21_gram339_run0_eq

def box19941_21_gram339 : Tree 12 := .close 4 0x74ba74b9b7a1b731
private theorem box19941_21_gram339_checked : box19941_21_gram339.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram338_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram339_run (by decide +kernel)

private def box19941_21_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram338_right.bind (run row19941Orientation.signs 32 0xb974b7a1b741974174bab741b721b4802130321074ba21b5b7a472b3b073b2537253536265327541b48021306320321074ba21b591b4b7a47084b073b2534051))).map Grid.toRows)
private def box19941_21_gram340_run0 : Option (Grid 12) := box19941_21_gram340_run0Rows.map Grid.ofRows
private theorem box19941_21_gram340_run0_eq : (box19941_21_gram338_right.bind (run row19941Orientation.signs 32 0xb974b7a1b741974174bab741b721b4802130321074ba21b5b7a472b3b073b2537253536265327541b48021306320321074ba21b591b4b7a47084b073b2534051)) = box19941_21_gram340_run0 := by decide +kernel

private theorem box19941_21_gram340_run : box19941_21_gram338_right.bind (run row19941Orientation.signs 32 0xb974b7a1b741974174bab741b721b4802130321074ba21b5b7a472b3b073b2537253536265327541b48021306320321074ba21b591b4b7a47084b073b2534051) = box19941_21_gram340_run0 :=
  box19941_21_gram340_run0_eq

def box19941_21_gram340 : Tree 12 := .close 32 0xb974b7a1b741974174bab741b721b4802130321074ba21b5b7a472b3b073b2537253536265327541b48021306320321074ba21b591b4b7a47084b073b2534051
private theorem box19941_21_gram340_checked : box19941_21_gram340.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram338_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram340_run (by decide +kernel)

def box19941_21_gram338 : Tree 12 := .split 22 0x74baa1b4b7a4708454b184b0b480874074bab7a4405174bab7a454b184b0b48074ba405154b1b251b051b731 3 11 (-93538505663266) box19941_21_gram339 box19941_21_gram340
private theorem box19941_21_gram338_checked : box19941_21_gram338.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram332_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram338_run box19941_21_gram338_left_eq box19941_21_gram338_right_eq box19941_21_gram339_checked box19941_21_gram340_checked

def box19941_21_gram332 : Tree 12 := .split 0 0x0 1 11 (93538505663265) box19941_21_gram333 box19941_21_gram338
private theorem box19941_21_gram332_checked : box19941_21_gram332.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram326_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram332_run box19941_21_gram332_left_eq box19941_21_gram332_right_eq box19941_21_gram333_checked box19941_21_gram338_checked

def box19941_21_gram326 : Tree 12 := .split 0 0x0 4 11 (162126409134170) box19941_21_gram327 box19941_21_gram332
private theorem box19941_21_gram326_checked : box19941_21_gram326.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram325_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram326_run box19941_21_gram326_left_eq box19941_21_gram326_right_eq box19941_21_gram327_checked box19941_21_gram332_checked

private def box19941_21_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram325_right.bind (run row19941Orientation.signs 5 0xb2312130321021b5b253))).map Grid.toRows)
private def box19941_21_gram341_run0 : Option (Grid 12) := box19941_21_gram341_run0Rows.map Grid.ofRows
private theorem box19941_21_gram341_run0_eq : (box19941_21_gram325_right.bind (run row19941Orientation.signs 5 0xb2312130321021b5b253)) = box19941_21_gram341_run0 := by decide +kernel

private theorem box19941_21_gram341_run : box19941_21_gram325_right.bind (run row19941Orientation.signs 5 0xb2312130321021b5b253) = box19941_21_gram341_run0 :=
  box19941_21_gram341_run0_eq

def box19941_21_gram341 : Tree 12 := .close 5 0xb2312130321021b5b253
private theorem box19941_21_gram341_checked : box19941_21_gram341.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram325_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram341_run (by decide +kernel)

def box19941_21_gram325 : Tree 12 := .split 0 0x0 3 11 (-70675871172964) box19941_21_gram326 box19941_21_gram341
private theorem box19941_21_gram325_checked : box19941_21_gram325.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram305_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram325_run box19941_21_gram325_left_eq box19941_21_gram325_right_eq box19941_21_gram326_checked box19941_21_gram341_checked

def box19941_21_gram305 : Tree 12 := .split 0 0x0 1 11 (70675871172963) box19941_21_gram306 box19941_21_gram325
theorem box19941_21_gram305_checked : box19941_21_gram305.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram181_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram305_run box19941_21_gram305_left_eq box19941_21_gram305_right_eq box19941_21_gram306_checked box19941_21_gram325_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
