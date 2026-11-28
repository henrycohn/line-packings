module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.Bounds

/-! # Gram checks for row 19941 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_28_gram401_run : box19941_28_gram201_right.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram201_right :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram201_right

private def box19941_28_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram201_right 0 0 3 11 (-73869947641293) false).map Grid.toRows)
private def box19941_28_gram401_left : Option (Grid 12) := box19941_28_gram401_leftRows.map Grid.ofRows
private theorem box19941_28_gram401_left_eq : splitChild? row19941Orientation.signs box19941_28_gram201_right 0 0 3 11 (-73869947641293) false = box19941_28_gram401_left := by decide +kernel

private def box19941_28_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram201_right 0 0 3 11 (-73869947641293) true).map Grid.toRows)
private def box19941_28_gram401_right : Option (Grid 12) := box19941_28_gram401_rightRows.map Grid.ofRows
private theorem box19941_28_gram401_right_eq : splitChild? row19941Orientation.signs box19941_28_gram201_right 0 0 3 11 (-73869947641293) true = box19941_28_gram401_right := by decide +kernel

private theorem box19941_28_gram402_run : box19941_28_gram401_left.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram401_left :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram401_left

private def box19941_28_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram401_left 0 0 4 11 (164053118406456) false).map Grid.toRows)
private def box19941_28_gram402_left : Option (Grid 12) := box19941_28_gram402_leftRows.map Grid.ofRows
private theorem box19941_28_gram402_left_eq : splitChild? row19941Orientation.signs box19941_28_gram401_left 0 0 4 11 (164053118406456) false = box19941_28_gram402_left := by decide +kernel

private def box19941_28_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram401_left 0 0 4 11 (164053118406456) true).map Grid.toRows)
private def box19941_28_gram402_right : Option (Grid 12) := box19941_28_gram402_rightRows.map Grid.ofRows
private theorem box19941_28_gram402_right_eq : splitChild? row19941Orientation.signs box19941_28_gram401_left 0 0 4 11 (164053118406456) true = box19941_28_gram402_right := by decide +kernel

private theorem box19941_28_gram403_run : box19941_28_gram402_left.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram402_left :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram402_left

private def box19941_28_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram402_left 0 0 1 11 (73869947641292) false).map Grid.toRows)
private def box19941_28_gram403_left : Option (Grid 12) := box19941_28_gram403_leftRows.map Grid.ofRows
private theorem box19941_28_gram403_left_eq : splitChild? row19941Orientation.signs box19941_28_gram402_left 0 0 1 11 (73869947641292) false = box19941_28_gram403_left := by decide +kernel

private def box19941_28_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram402_left 0 0 1 11 (73869947641292) true).map Grid.toRows)
private def box19941_28_gram403_right : Option (Grid 12) := box19941_28_gram403_rightRows.map Grid.ofRows
private theorem box19941_28_gram403_right_eq : splitChild? row19941Orientation.signs box19941_28_gram402_left 0 0 1 11 (73869947641292) true = box19941_28_gram403_right := by decide +kernel

private theorem box19941_28_gram404_run : box19941_28_gram403_left.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram403_left :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram403_left

private def box19941_28_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram403_left 0 0 1 11 (51324154950001) false).map Grid.toRows)
private def box19941_28_gram404_left : Option (Grid 12) := box19941_28_gram404_leftRows.map Grid.ofRows
private theorem box19941_28_gram404_left_eq : splitChild? row19941Orientation.signs box19941_28_gram403_left 0 0 1 11 (51324154950001) false = box19941_28_gram404_left := by decide +kernel

private def box19941_28_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram403_left 0 0 1 11 (51324154950001) true).map Grid.toRows)
private def box19941_28_gram404_right : Option (Grid 12) := box19941_28_gram404_rightRows.map Grid.ofRows
private theorem box19941_28_gram404_right_eq : splitChild? row19941Orientation.signs box19941_28_gram403_left 0 0 1 11 (51324154950001) true = box19941_28_gram404_right := by decide +kernel

private def box19941_28_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram404_left.bind (run row19941Orientation.signs 14 0x432142b56520b210b0526052504143b0b21040b1b031b05254b1b251))).map Grid.toRows)
private def box19941_28_gram405_run0 : Option (Grid 12) := box19941_28_gram405_run0Rows.map Grid.ofRows
private theorem box19941_28_gram405_run0_eq : (box19941_28_gram404_left.bind (run row19941Orientation.signs 14 0x432142b56520b210b0526052504143b0b21040b1b031b05254b1b251)) = box19941_28_gram405_run0 := by decide +kernel

private theorem box19941_28_gram405_run : box19941_28_gram404_left.bind (run row19941Orientation.signs 14 0x432142b56520b210b0526052504143b0b21040b1b031b05254b1b251) = box19941_28_gram405_run0 :=
  box19941_28_gram405_run0_eq

private def box19941_28_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram405_run0 0 0 3 11 (-96415740332584) false).map Grid.toRows)
private def box19941_28_gram405_left : Option (Grid 12) := box19941_28_gram405_leftRows.map Grid.ofRows
private theorem box19941_28_gram405_left_eq : splitChild? row19941Orientation.signs box19941_28_gram405_run0 0 0 3 11 (-96415740332584) false = box19941_28_gram405_left := by decide +kernel

private def box19941_28_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram405_run0 0 0 3 11 (-96415740332584) true).map Grid.toRows)
private def box19941_28_gram405_right : Option (Grid 12) := box19941_28_gram405_rightRows.map Grid.ofRows
private theorem box19941_28_gram405_right_eq : splitChild? row19941Orientation.signs box19941_28_gram405_run0 0 0 3 11 (-96415740332584) true = box19941_28_gram405_right := by decide +kernel

private theorem box19941_28_gram406_run : box19941_28_gram405_left.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram405_left :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram405_left

private def box19941_28_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram405_left 0 0 4 11 (141507325715165) false).map Grid.toRows)
private def box19941_28_gram406_left : Option (Grid 12) := box19941_28_gram406_leftRows.map Grid.ofRows
private theorem box19941_28_gram406_left_eq : splitChild? row19941Orientation.signs box19941_28_gram405_left 0 0 4 11 (141507325715165) false = box19941_28_gram406_left := by decide +kernel

private def box19941_28_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram405_left 0 0 4 11 (141507325715165) true).map Grid.toRows)
private def box19941_28_gram406_right : Option (Grid 12) := box19941_28_gram406_rightRows.map Grid.ofRows
private theorem box19941_28_gram406_right_eq : splitChild? row19941Orientation.signs box19941_28_gram405_left 0 0 4 11 (141507325715165) true = box19941_28_gram406_right := by decide +kernel

private def box19941_28_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram406_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_28_gram407_run0 : Option (Grid 12) := box19941_28_gram407_run0Rows.map Grid.ofRows
private theorem box19941_28_gram407_run0_eq : (box19941_28_gram406_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_28_gram407_run0 := by decide +kernel

private theorem box19941_28_gram407_run : box19941_28_gram406_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_28_gram407_run0 :=
  box19941_28_gram407_run0_eq

private def box19941_28_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram407_run0 0 0 1 11 (40051258604355) false).map Grid.toRows)
private def box19941_28_gram407_left : Option (Grid 12) := box19941_28_gram407_leftRows.map Grid.ofRows
private theorem box19941_28_gram407_left_eq : splitChild? row19941Orientation.signs box19941_28_gram407_run0 0 0 1 11 (40051258604355) false = box19941_28_gram407_left := by decide +kernel

private def box19941_28_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram407_run0 0 0 1 11 (40051258604355) true).map Grid.toRows)
private def box19941_28_gram407_right : Option (Grid 12) := box19941_28_gram407_rightRows.map Grid.ofRows
private theorem box19941_28_gram407_right_eq : splitChild? row19941Orientation.signs box19941_28_gram407_run0 0 0 1 11 (40051258604355) true = box19941_28_gram407_right := by decide +kernel

private def box19941_28_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram407_left.bind (run row19941Orientation.signs 7 0xb45353626532324042b554b143b1))).map Grid.toRows)
private def box19941_28_gram408_run0 : Option (Grid 12) := box19941_28_gram408_run0Rows.map Grid.ofRows
private theorem box19941_28_gram408_run0_eq : (box19941_28_gram407_left.bind (run row19941Orientation.signs 7 0xb45353626532324042b554b143b1)) = box19941_28_gram408_run0 := by decide +kernel

private theorem box19941_28_gram408_run : box19941_28_gram407_left.bind (run row19941Orientation.signs 7 0xb45353626532324042b554b143b1) = box19941_28_gram408_run0 :=
  box19941_28_gram408_run0_eq

def box19941_28_gram408 : Tree 12 := .close 7 0xb45353626532324042b554b143b1
private theorem box19941_28_gram408_checked : box19941_28_gram408.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram407_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram408_run (by decide +kernel)

private def box19941_28_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram407_right.bind (run row19941Orientation.signs 8 0x10b5b073b730b31070b150b1b7a1b051))).map Grid.toRows)
private def box19941_28_gram409_run0 : Option (Grid 12) := box19941_28_gram409_run0Rows.map Grid.ofRows
private theorem box19941_28_gram409_run0_eq : (box19941_28_gram407_right.bind (run row19941Orientation.signs 8 0x10b5b073b730b31070b150b1b7a1b051)) = box19941_28_gram409_run0 := by decide +kernel

private theorem box19941_28_gram409_run : box19941_28_gram407_right.bind (run row19941Orientation.signs 8 0x10b5b073b730b31070b150b1b7a1b051) = box19941_28_gram409_run0 :=
  box19941_28_gram409_run0_eq

def box19941_28_gram409 : Tree 12 := .close 8 0x10b5b073b730b31070b150b1b7a1b051
private theorem box19941_28_gram409_checked : box19941_28_gram409.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram407_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram409_run (by decide +kernel)

def box19941_28_gram407 : Tree 12 := .split 1 0xa1b4 1 11 (40051258604355) box19941_28_gram408 box19941_28_gram409
private theorem box19941_28_gram407_checked : box19941_28_gram407.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram406_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram407_run box19941_28_gram407_left_eq box19941_28_gram407_right_eq box19941_28_gram408_checked box19941_28_gram409_checked

private def box19941_28_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram406_right.bind (run row19941Orientation.signs 19 0xa175a5b475b4a1b474b354b371b3b45353627532653274b1b7a13240431042b5a1b454b140b1))).map Grid.toRows)
private def box19941_28_gram410_run0 : Option (Grid 12) := box19941_28_gram410_run0Rows.map Grid.ofRows
private theorem box19941_28_gram410_run0_eq : (box19941_28_gram406_right.bind (run row19941Orientation.signs 19 0xa175a5b475b4a1b474b354b371b3b45353627532653274b1b7a13240431042b5a1b454b140b1)) = box19941_28_gram410_run0 := by decide +kernel

private theorem box19941_28_gram410_run : box19941_28_gram406_right.bind (run row19941Orientation.signs 19 0xa175a5b475b4a1b474b354b371b3b45353627532653274b1b7a13240431042b5a1b454b140b1) = box19941_28_gram410_run0 :=
  box19941_28_gram410_run0_eq

def box19941_28_gram410 : Tree 12 := .close 19 0xa175a5b475b4a1b474b354b371b3b45353627532653274b1b7a13240431042b5a1b454b140b1
private theorem box19941_28_gram410_checked : box19941_28_gram410.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram406_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram410_run (by decide +kernel)

def box19941_28_gram406 : Tree 12 := .split 0 0x0 4 11 (141507325715165) box19941_28_gram407 box19941_28_gram410
private theorem box19941_28_gram406_checked : box19941_28_gram406.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram405_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram406_run box19941_28_gram406_left_eq box19941_28_gram406_right_eq box19941_28_gram407_checked box19941_28_gram410_checked

private def box19941_28_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram405_right.bind (run row19941Orientation.signs 4 0x43b554b3b45343b1))).map Grid.toRows)
private def box19941_28_gram411_run0 : Option (Grid 12) := box19941_28_gram411_run0Rows.map Grid.ofRows
private theorem box19941_28_gram411_run0_eq : (box19941_28_gram405_right.bind (run row19941Orientation.signs 4 0x43b554b3b45343b1)) = box19941_28_gram411_run0 := by decide +kernel

private theorem box19941_28_gram411_run : box19941_28_gram405_right.bind (run row19941Orientation.signs 4 0x43b554b3b45343b1) = box19941_28_gram411_run0 :=
  box19941_28_gram411_run0_eq

def box19941_28_gram411 : Tree 12 := .close 4 0x43b554b3b45343b1
private theorem box19941_28_gram411_checked : box19941_28_gram411.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram405_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram411_run (by decide +kernel)

def box19941_28_gram405 : Tree 12 := .split 14 0x432142b56520b210b0526052504143b0b21040b1b031b05254b1b251 3 11 (-96415740332584) box19941_28_gram406 box19941_28_gram411
private theorem box19941_28_gram405_checked : box19941_28_gram405.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram404_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram405_run box19941_28_gram405_left_eq box19941_28_gram405_right_eq box19941_28_gram406_checked box19941_28_gram411_checked

private def box19941_28_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram404_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_28_gram412_run0 : Option (Grid 12) := box19941_28_gram412_run0Rows.map Grid.ofRows
private theorem box19941_28_gram412_run0_eq : (box19941_28_gram404_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_28_gram412_run0 := by decide +kernel

private theorem box19941_28_gram412_run : box19941_28_gram404_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_28_gram412_run0 :=
  box19941_28_gram412_run0_eq

private def box19941_28_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram412_run0 0 0 3 11 (-96415740332584) false).map Grid.toRows)
private def box19941_28_gram412_left : Option (Grid 12) := box19941_28_gram412_leftRows.map Grid.ofRows
private theorem box19941_28_gram412_left_eq : splitChild? row19941Orientation.signs box19941_28_gram412_run0 0 0 3 11 (-96415740332584) false = box19941_28_gram412_left := by decide +kernel

private def box19941_28_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram412_run0 0 0 3 11 (-96415740332584) true).map Grid.toRows)
private def box19941_28_gram412_right : Option (Grid 12) := box19941_28_gram412_rightRows.map Grid.ofRows
private theorem box19941_28_gram412_right_eq : splitChild? row19941Orientation.signs box19941_28_gram412_run0 0 0 3 11 (-96415740332584) true = box19941_28_gram412_right := by decide +kernel

private def box19941_28_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram412_left.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_28_gram413_run0 : Option (Grid 12) := box19941_28_gram413_run0Rows.map Grid.ofRows
private theorem box19941_28_gram413_run0_eq : (box19941_28_gram412_left.bind (run row19941Orientation.signs 1 0xb731)) = box19941_28_gram413_run0 := by decide +kernel

private theorem box19941_28_gram413_run : box19941_28_gram412_left.bind (run row19941Orientation.signs 1 0xb731) = box19941_28_gram413_run0 :=
  box19941_28_gram413_run0_eq

private def box19941_28_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram413_run0 0 0 4 11 (141507325715165) false).map Grid.toRows)
private def box19941_28_gram413_left : Option (Grid 12) := box19941_28_gram413_leftRows.map Grid.ofRows
private theorem box19941_28_gram413_left_eq : splitChild? row19941Orientation.signs box19941_28_gram413_run0 0 0 4 11 (141507325715165) false = box19941_28_gram413_left := by decide +kernel

private def box19941_28_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram413_run0 0 0 4 11 (141507325715165) true).map Grid.toRows)
private def box19941_28_gram413_right : Option (Grid 12) := box19941_28_gram413_rightRows.map Grid.ofRows
private theorem box19941_28_gram413_right_eq : splitChild? row19941Orientation.signs box19941_28_gram413_run0 0 0 4 11 (141507325715165) true = box19941_28_gram413_right := by decide +kernel

private theorem box19941_28_gram414_run : box19941_28_gram413_left.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram413_left :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram413_left

private def box19941_28_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram413_left 0 0 1 11 (62597051295646) false).map Grid.toRows)
private def box19941_28_gram414_left : Option (Grid 12) := box19941_28_gram414_leftRows.map Grid.ofRows
private theorem box19941_28_gram414_left_eq : splitChild? row19941Orientation.signs box19941_28_gram413_left 0 0 1 11 (62597051295646) false = box19941_28_gram414_left := by decide +kernel

private def box19941_28_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram413_left 0 0 1 11 (62597051295646) true).map Grid.toRows)
private def box19941_28_gram414_right : Option (Grid 12) := box19941_28_gram414_rightRows.map Grid.ofRows
private theorem box19941_28_gram414_right_eq : splitChild? row19941Orientation.signs box19941_28_gram413_left 0 0 1 11 (62597051295646) true = box19941_28_gram414_right := by decide +kernel

private def box19941_28_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram414_left.bind (run row19941Orientation.signs 6 0x70b370b1b7a1a1b4b051b731))).map Grid.toRows)
private def box19941_28_gram415_run0 : Option (Grid 12) := box19941_28_gram415_run0Rows.map Grid.ofRows
private theorem box19941_28_gram415_run0_eq : (box19941_28_gram414_left.bind (run row19941Orientation.signs 6 0x70b370b1b7a1a1b4b051b731)) = box19941_28_gram415_run0 := by decide +kernel

private theorem box19941_28_gram415_run : box19941_28_gram414_left.bind (run row19941Orientation.signs 6 0x70b370b1b7a1a1b4b051b731) = box19941_28_gram415_run0 :=
  box19941_28_gram415_run0_eq

def box19941_28_gram415 : Tree 12 := .close 6 0x70b370b1b7a1a1b4b051b731
private theorem box19941_28_gram415_checked : box19941_28_gram415.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram414_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram415_run (by decide +kernel)

private def box19941_28_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram414_right.bind (run row19941Orientation.signs 6 0xa7b1b7a1b74174baa1b4b731))).map Grid.toRows)
private def box19941_28_gram416_run0 : Option (Grid 12) := box19941_28_gram416_run0Rows.map Grid.ofRows
private theorem box19941_28_gram416_run0_eq : (box19941_28_gram414_right.bind (run row19941Orientation.signs 6 0xa7b1b7a1b74174baa1b4b731)) = box19941_28_gram416_run0 := by decide +kernel

private theorem box19941_28_gram416_run : box19941_28_gram414_right.bind (run row19941Orientation.signs 6 0xa7b1b7a1b74174baa1b4b731) = box19941_28_gram416_run0 :=
  box19941_28_gram416_run0_eq

def box19941_28_gram416 : Tree 12 := .close 6 0xa7b1b7a1b74174baa1b4b731
private theorem box19941_28_gram416_checked : box19941_28_gram416.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram414_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram416_run (by decide +kernel)

def box19941_28_gram414 : Tree 12 := .split 0 0x0 1 11 (62597051295646) box19941_28_gram415 box19941_28_gram416
private theorem box19941_28_gram414_checked : box19941_28_gram414.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram413_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram414_run box19941_28_gram414_left_eq box19941_28_gram414_right_eq box19941_28_gram415_checked box19941_28_gram416_checked

private def box19941_28_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram413_right.bind (run row19941Orientation.signs 2 0x74baa1b4))).map Grid.toRows)
private def box19941_28_gram417_run0 : Option (Grid 12) := box19941_28_gram417_run0Rows.map Grid.ofRows
private theorem box19941_28_gram417_run0_eq : (box19941_28_gram413_right.bind (run row19941Orientation.signs 2 0x74baa1b4)) = box19941_28_gram417_run0 := by decide +kernel

private theorem box19941_28_gram417_run : box19941_28_gram413_right.bind (run row19941Orientation.signs 2 0x74baa1b4) = box19941_28_gram417_run0 :=
  box19941_28_gram417_run0_eq

private def box19941_28_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram417_run0 0 0 1 11 (62597051295646) false).map Grid.toRows)
private def box19941_28_gram417_left : Option (Grid 12) := box19941_28_gram417_leftRows.map Grid.ofRows
private theorem box19941_28_gram417_left_eq : splitChild? row19941Orientation.signs box19941_28_gram417_run0 0 0 1 11 (62597051295646) false = box19941_28_gram417_left := by decide +kernel

private def box19941_28_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram417_run0 0 0 1 11 (62597051295646) true).map Grid.toRows)
private def box19941_28_gram417_right : Option (Grid 12) := box19941_28_gram417_rightRows.map Grid.ofRows
private theorem box19941_28_gram417_right_eq : splitChild? row19941Orientation.signs box19941_28_gram417_run0 0 0 1 11 (62597051295646) true = box19941_28_gram417_right := by decide +kernel

private def box19941_28_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram417_left.bind (run row19941Orientation.signs 4 0x70b370b1b7a1b051))).map Grid.toRows)
private def box19941_28_gram418_run0 : Option (Grid 12) := box19941_28_gram418_run0Rows.map Grid.ofRows
private theorem box19941_28_gram418_run0_eq : (box19941_28_gram417_left.bind (run row19941Orientation.signs 4 0x70b370b1b7a1b051)) = box19941_28_gram418_run0 := by decide +kernel

private theorem box19941_28_gram418_run : box19941_28_gram417_left.bind (run row19941Orientation.signs 4 0x70b370b1b7a1b051) = box19941_28_gram418_run0 :=
  box19941_28_gram418_run0_eq

def box19941_28_gram418 : Tree 12 := .close 4 0x70b370b1b7a1b051
private theorem box19941_28_gram418_checked : box19941_28_gram418.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram417_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram418_run (by decide +kernel)

private def box19941_28_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram417_right.bind (run row19941Orientation.signs 4 0xa7b1b7a1b741b731))).map Grid.toRows)
private def box19941_28_gram419_run0 : Option (Grid 12) := box19941_28_gram419_run0Rows.map Grid.ofRows
private theorem box19941_28_gram419_run0_eq : (box19941_28_gram417_right.bind (run row19941Orientation.signs 4 0xa7b1b7a1b741b731)) = box19941_28_gram419_run0 := by decide +kernel

private theorem box19941_28_gram419_run : box19941_28_gram417_right.bind (run row19941Orientation.signs 4 0xa7b1b7a1b741b731) = box19941_28_gram419_run0 :=
  box19941_28_gram419_run0_eq

def box19941_28_gram419 : Tree 12 := .close 4 0xa7b1b7a1b741b731
private theorem box19941_28_gram419_checked : box19941_28_gram419.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram417_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram419_run (by decide +kernel)

def box19941_28_gram417 : Tree 12 := .split 2 0x74baa1b4 1 11 (62597051295646) box19941_28_gram418 box19941_28_gram419
private theorem box19941_28_gram417_checked : box19941_28_gram417.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram413_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram417_run box19941_28_gram417_left_eq box19941_28_gram417_right_eq box19941_28_gram418_checked box19941_28_gram419_checked

def box19941_28_gram413 : Tree 12 := .split 1 0xb731 4 11 (141507325715165) box19941_28_gram414 box19941_28_gram417
private theorem box19941_28_gram413_checked : box19941_28_gram413.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram412_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram413_run box19941_28_gram413_left_eq box19941_28_gram413_right_eq box19941_28_gram414_checked box19941_28_gram417_checked

private def box19941_28_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram412_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_28_gram420_run0 : Option (Grid 12) := box19941_28_gram420_run0Rows.map Grid.ofRows
private theorem box19941_28_gram420_run0_eq : (box19941_28_gram412_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_28_gram420_run0 := by decide +kernel

private theorem box19941_28_gram420_run : box19941_28_gram412_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_28_gram420_run0 :=
  box19941_28_gram420_run0_eq

def box19941_28_gram420 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_28_gram420_checked : box19941_28_gram420.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram412_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram420_run (by decide +kernel)

def box19941_28_gram412 : Tree 12 := .split 1 0xb051 3 11 (-96415740332584) box19941_28_gram413 box19941_28_gram420
private theorem box19941_28_gram412_checked : box19941_28_gram412.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram404_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram412_run box19941_28_gram412_left_eq box19941_28_gram412_right_eq box19941_28_gram413_checked box19941_28_gram420_checked

def box19941_28_gram404 : Tree 12 := .split 0 0x0 1 11 (51324154950001) box19941_28_gram405 box19941_28_gram412
private theorem box19941_28_gram404_checked : box19941_28_gram404.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram403_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram404_run box19941_28_gram404_left_eq box19941_28_gram404_right_eq box19941_28_gram405_checked box19941_28_gram412_checked

private theorem box19941_28_gram421_run : box19941_28_gram403_right.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram403_right :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram403_right

private def box19941_28_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram403_right 0 0 1 11 (96415740332583) false).map Grid.toRows)
private def box19941_28_gram421_left : Option (Grid 12) := box19941_28_gram421_leftRows.map Grid.ofRows
private theorem box19941_28_gram421_left_eq : splitChild? row19941Orientation.signs box19941_28_gram403_right 0 0 1 11 (96415740332583) false = box19941_28_gram421_left := by decide +kernel

private def box19941_28_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram403_right 0 0 1 11 (96415740332583) true).map Grid.toRows)
private def box19941_28_gram421_right : Option (Grid 12) := box19941_28_gram421_rightRows.map Grid.ofRows
private theorem box19941_28_gram421_right_eq : splitChild? row19941Orientation.signs box19941_28_gram403_right 0 0 1 11 (96415740332583) true = box19941_28_gram421_right := by decide +kernel

private def box19941_28_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram421_left.bind (run row19941Orientation.signs 2 0xa1b4b051))).map Grid.toRows)
private def box19941_28_gram422_run0 : Option (Grid 12) := box19941_28_gram422_run0Rows.map Grid.ofRows
private theorem box19941_28_gram422_run0_eq : (box19941_28_gram421_left.bind (run row19941Orientation.signs 2 0xa1b4b051)) = box19941_28_gram422_run0 := by decide +kernel

private theorem box19941_28_gram422_run : box19941_28_gram421_left.bind (run row19941Orientation.signs 2 0xa1b4b051) = box19941_28_gram422_run0 :=
  box19941_28_gram422_run0_eq

private def box19941_28_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram422_run0 0 0 3 11 (-96415740332584) false).map Grid.toRows)
private def box19941_28_gram422_left : Option (Grid 12) := box19941_28_gram422_leftRows.map Grid.ofRows
private theorem box19941_28_gram422_left_eq : splitChild? row19941Orientation.signs box19941_28_gram422_run0 0 0 3 11 (-96415740332584) false = box19941_28_gram422_left := by decide +kernel

private def box19941_28_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram422_run0 0 0 3 11 (-96415740332584) true).map Grid.toRows)
private def box19941_28_gram422_right : Option (Grid 12) := box19941_28_gram422_rightRows.map Grid.ofRows
private theorem box19941_28_gram422_right_eq : splitChild? row19941Orientation.signs box19941_28_gram422_run0 0 0 3 11 (-96415740332584) true = box19941_28_gram422_right := by decide +kernel

private def box19941_28_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram422_left.bind (run row19941Orientation.signs 9 0x74b1b471b74174ba71bab7a1b74174bab731))).map Grid.toRows)
private def box19941_28_gram423_run0 : Option (Grid 12) := box19941_28_gram423_run0Rows.map Grid.ofRows
private theorem box19941_28_gram423_run0_eq : (box19941_28_gram422_left.bind (run row19941Orientation.signs 9 0x74b1b471b74174ba71bab7a1b74174bab731)) = box19941_28_gram423_run0 := by decide +kernel

private theorem box19941_28_gram423_run : box19941_28_gram422_left.bind (run row19941Orientation.signs 9 0x74b1b471b74174ba71bab7a1b74174bab731) = box19941_28_gram423_run0 :=
  box19941_28_gram423_run0_eq

def box19941_28_gram423 : Tree 12 := .close 9 0x74b1b471b74174ba71bab7a1b74174bab731
private theorem box19941_28_gram423_checked : box19941_28_gram423.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram422_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram423_run (by decide +kernel)

private def box19941_28_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram422_right.bind (run row19941Orientation.signs 1 0xb083))).map Grid.toRows)
private def box19941_28_gram424_run0 : Option (Grid 12) := box19941_28_gram424_run0Rows.map Grid.ofRows
private theorem box19941_28_gram424_run0_eq : (box19941_28_gram422_right.bind (run row19941Orientation.signs 1 0xb083)) = box19941_28_gram424_run0 := by decide +kernel

private theorem box19941_28_gram424_run : box19941_28_gram422_right.bind (run row19941Orientation.signs 1 0xb083) = box19941_28_gram424_run0 :=
  box19941_28_gram424_run0_eq

private def box19941_28_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram424_run0 0 0 4 11 (141507325715165) false).map Grid.toRows)
private def box19941_28_gram424_left : Option (Grid 12) := box19941_28_gram424_leftRows.map Grid.ofRows
private theorem box19941_28_gram424_left_eq : splitChild? row19941Orientation.signs box19941_28_gram424_run0 0 0 4 11 (141507325715165) false = box19941_28_gram424_left := by decide +kernel

private def box19941_28_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram424_run0 0 0 4 11 (141507325715165) true).map Grid.toRows)
private def box19941_28_gram424_right : Option (Grid 12) := box19941_28_gram424_rightRows.map Grid.ofRows
private theorem box19941_28_gram424_right_eq : splitChild? row19941Orientation.signs box19941_28_gram424_run0 0 0 4 11 (141507325715165) true = box19941_28_gram424_right := by decide +kernel

private theorem box19941_28_gram425_run : box19941_28_gram424_left.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram424_left :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram424_left

private def box19941_28_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram424_left 0 0 1 11 (85142843986937) false).map Grid.toRows)
private def box19941_28_gram425_left : Option (Grid 12) := box19941_28_gram425_leftRows.map Grid.ofRows
private theorem box19941_28_gram425_left_eq : splitChild? row19941Orientation.signs box19941_28_gram424_left 0 0 1 11 (85142843986937) false = box19941_28_gram425_left := by decide +kernel

private def box19941_28_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram424_left 0 0 1 11 (85142843986937) true).map Grid.toRows)
private def box19941_28_gram425_right : Option (Grid 12) := box19941_28_gram425_rightRows.map Grid.ofRows
private theorem box19941_28_gram425_right_eq : splitChild? row19941Orientation.signs box19941_28_gram424_left 0 0 1 11 (85142843986937) true = box19941_28_gram425_right := by decide +kernel

private def box19941_28_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram425_left.bind (run row19941Orientation.signs 2 0x30b1b031))).map Grid.toRows)
private def box19941_28_gram426_run0 : Option (Grid 12) := box19941_28_gram426_run0Rows.map Grid.ofRows
private theorem box19941_28_gram426_run0_eq : (box19941_28_gram425_left.bind (run row19941Orientation.signs 2 0x30b1b031)) = box19941_28_gram426_run0 := by decide +kernel

private theorem box19941_28_gram426_run : box19941_28_gram425_left.bind (run row19941Orientation.signs 2 0x30b1b031) = box19941_28_gram426_run0 :=
  box19941_28_gram426_run0_eq

def box19941_28_gram426 : Tree 12 := .close 2 0x30b1b031
private theorem box19941_28_gram426_checked : box19941_28_gram426.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram425_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram426_run (by decide +kernel)

private def box19941_28_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram425_right.bind (run row19941Orientation.signs 7 0xb2312130321021b5b25353b1b251))).map Grid.toRows)
private def box19941_28_gram427_run0 : Option (Grid 12) := box19941_28_gram427_run0Rows.map Grid.ofRows
private theorem box19941_28_gram427_run0_eq : (box19941_28_gram425_right.bind (run row19941Orientation.signs 7 0xb2312130321021b5b25353b1b251)) = box19941_28_gram427_run0 := by decide +kernel

private theorem box19941_28_gram427_run : box19941_28_gram425_right.bind (run row19941Orientation.signs 7 0xb2312130321021b5b25353b1b251) = box19941_28_gram427_run0 :=
  box19941_28_gram427_run0_eq

def box19941_28_gram427 : Tree 12 := .close 7 0xb2312130321021b5b25353b1b251
private theorem box19941_28_gram427_checked : box19941_28_gram427.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram425_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram427_run (by decide +kernel)

def box19941_28_gram425 : Tree 12 := .split 0 0x0 1 11 (85142843986937) box19941_28_gram426 box19941_28_gram427
private theorem box19941_28_gram425_checked : box19941_28_gram425.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram424_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram425_run box19941_28_gram425_left_eq box19941_28_gram425_right_eq box19941_28_gram426_checked box19941_28_gram427_checked

private theorem box19941_28_gram428_run : box19941_28_gram424_right.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram424_right :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram424_right

private def box19941_28_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram424_right 0 0 1 11 (85142843986937) false).map Grid.toRows)
private def box19941_28_gram428_left : Option (Grid 12) := box19941_28_gram428_leftRows.map Grid.ofRows
private theorem box19941_28_gram428_left_eq : splitChild? row19941Orientation.signs box19941_28_gram424_right 0 0 1 11 (85142843986937) false = box19941_28_gram428_left := by decide +kernel

private def box19941_28_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram424_right 0 0 1 11 (85142843986937) true).map Grid.toRows)
private def box19941_28_gram428_right : Option (Grid 12) := box19941_28_gram428_rightRows.map Grid.ofRows
private theorem box19941_28_gram428_right_eq : splitChild? row19941Orientation.signs box19941_28_gram424_right 0 0 1 11 (85142843986937) true = box19941_28_gram428_right := by decide +kernel

private def box19941_28_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram428_left.bind (run row19941Orientation.signs 2 0x30b1b031))).map Grid.toRows)
private def box19941_28_gram429_run0 : Option (Grid 12) := box19941_28_gram429_run0Rows.map Grid.ofRows
private theorem box19941_28_gram429_run0_eq : (box19941_28_gram428_left.bind (run row19941Orientation.signs 2 0x30b1b031)) = box19941_28_gram429_run0 := by decide +kernel

private theorem box19941_28_gram429_run : box19941_28_gram428_left.bind (run row19941Orientation.signs 2 0x30b1b031) = box19941_28_gram429_run0 :=
  box19941_28_gram429_run0_eq

def box19941_28_gram429 : Tree 12 := .close 2 0x30b1b031
private theorem box19941_28_gram429_checked : box19941_28_gram429.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram428_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram429_run (by decide +kernel)

private def box19941_28_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram428_right.bind (run row19941Orientation.signs 7 0xb2312130321021b5b25353b1b251))).map Grid.toRows)
private def box19941_28_gram430_run0 : Option (Grid 12) := box19941_28_gram430_run0Rows.map Grid.ofRows
private theorem box19941_28_gram430_run0_eq : (box19941_28_gram428_right.bind (run row19941Orientation.signs 7 0xb2312130321021b5b25353b1b251)) = box19941_28_gram430_run0 := by decide +kernel

private theorem box19941_28_gram430_run : box19941_28_gram428_right.bind (run row19941Orientation.signs 7 0xb2312130321021b5b25353b1b251) = box19941_28_gram430_run0 :=
  box19941_28_gram430_run0_eq

def box19941_28_gram430 : Tree 12 := .close 7 0xb2312130321021b5b25353b1b251
private theorem box19941_28_gram430_checked : box19941_28_gram430.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram428_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram430_run (by decide +kernel)

def box19941_28_gram428 : Tree 12 := .split 0 0x0 1 11 (85142843986937) box19941_28_gram429 box19941_28_gram430
private theorem box19941_28_gram428_checked : box19941_28_gram428.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram424_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram428_run box19941_28_gram428_left_eq box19941_28_gram428_right_eq box19941_28_gram429_checked box19941_28_gram430_checked

def box19941_28_gram424 : Tree 12 := .split 1 0xb083 4 11 (141507325715165) box19941_28_gram425 box19941_28_gram428
private theorem box19941_28_gram424_checked : box19941_28_gram424.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram422_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram424_run box19941_28_gram424_left_eq box19941_28_gram424_right_eq box19941_28_gram425_checked box19941_28_gram428_checked

def box19941_28_gram422 : Tree 12 := .split 2 0xa1b4b051 3 11 (-96415740332584) box19941_28_gram423 box19941_28_gram424
private theorem box19941_28_gram422_checked : box19941_28_gram422.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram421_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram422_run box19941_28_gram422_left_eq box19941_28_gram422_right_eq box19941_28_gram423_checked box19941_28_gram424_checked

private def box19941_28_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram421_right.bind (run row19941Orientation.signs 32 0xb291b261b2512130321061b9b6a72196917461526532a6b16391973161b9b6a7a67491746152653264b192b1b6916391973193b8b6a764a79174615397b4b974a674b74174bab74174bab74174baa1b4b251b731))).map Grid.toRows)
private def box19941_28_gram431_run0 : Option (Grid 12) := box19941_28_gram431_run0Rows.map Grid.ofRows
private theorem box19941_28_gram431_run0_eq : (box19941_28_gram421_right.bind (run row19941Orientation.signs 32 0xb291b261b2512130321061b9b6a72196917461526532a6b16391973161b9b6a7a67491746152653264b192b1b6916391973193b8b6a764a79174615397b4b974a674b74174bab74174bab74174baa1b4b251b731)) = box19941_28_gram431_run0 := by decide +kernel

private def box19941_28_gram431_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram431_run0.bind (run row19941Orientation.signs 10 0xb291b261b2512130321061b9b6a7219691746152))).map Grid.toRows)
private def box19941_28_gram431_run32 : Option (Grid 12) := box19941_28_gram431_run32Rows.map Grid.ofRows
private theorem box19941_28_gram431_run32_eq : (box19941_28_gram431_run0.bind (run row19941Orientation.signs 10 0xb291b261b2512130321061b9b6a7219691746152)) = box19941_28_gram431_run32 := by decide +kernel

private theorem box19941_28_gram431_run : box19941_28_gram421_right.bind (run row19941Orientation.signs 42 0xb291b261b2512130321061b9b6a72196917461526532a6b16391973161b9b6a7a67491746152653264b192b1b6916391973193b8b6a764a79174615397b4b974a674b74174bab74174bab74174baa1b4b251b731) = box19941_28_gram431_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0xb291b261b2512130321061b9b6a72196917461526532a6b16391973161b9b6a7a67491746152653264b192b1b6916391973193b8b6a764a79174615397b4b974a674b74174bab74174bab74174baa1b4b251b731 box19941_28_gram431_run0_eq (box19941_28_gram431_run32_eq)

def box19941_28_gram431 : Tree 12 := .close 42 0xb291b261b2512130321061b9b6a72196917461526532a6b16391973161b9b6a7a67491746152653264b192b1b6916391973193b8b6a764a79174615397b4b974a674b74174bab74174bab74174baa1b4b251b731
private theorem box19941_28_gram431_checked : box19941_28_gram431.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram421_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram431_run (by decide +kernel)

def box19941_28_gram421 : Tree 12 := .split 0 0x0 1 11 (96415740332583) box19941_28_gram422 box19941_28_gram431
private theorem box19941_28_gram421_checked : box19941_28_gram421.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram403_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram421_run box19941_28_gram421_left_eq box19941_28_gram421_right_eq box19941_28_gram422_checked box19941_28_gram431_checked

def box19941_28_gram403 : Tree 12 := .split 0 0x0 1 11 (73869947641292) box19941_28_gram404 box19941_28_gram421
private theorem box19941_28_gram403_checked : box19941_28_gram403.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram402_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram403_run box19941_28_gram403_left_eq box19941_28_gram403_right_eq box19941_28_gram404_checked box19941_28_gram421_checked

private def box19941_28_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram402_right.bind (run row19941Orientation.signs 2 0x43b8b1a4))).map Grid.toRows)
private def box19941_28_gram432_run0 : Option (Grid 12) := box19941_28_gram432_run0Rows.map Grid.ofRows
private theorem box19941_28_gram432_run0_eq : (box19941_28_gram402_right.bind (run row19941Orientation.signs 2 0x43b8b1a4)) = box19941_28_gram432_run0 := by decide +kernel

private theorem box19941_28_gram432_run : box19941_28_gram402_right.bind (run row19941Orientation.signs 2 0x43b8b1a4) = box19941_28_gram432_run0 :=
  box19941_28_gram432_run0_eq

private def box19941_28_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram432_run0 0 0 1 11 (76507231516296) false).map Grid.toRows)
private def box19941_28_gram432_left : Option (Grid 12) := box19941_28_gram432_leftRows.map Grid.ofRows
private theorem box19941_28_gram432_left_eq : splitChild? row19941Orientation.signs box19941_28_gram432_run0 0 0 1 11 (76507231516296) false = box19941_28_gram432_left := by decide +kernel

private def box19941_28_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram432_run0 0 0 1 11 (76507231516296) true).map Grid.toRows)
private def box19941_28_gram432_right : Option (Grid 12) := box19941_28_gram432_rightRows.map Grid.ofRows
private theorem box19941_28_gram432_right_eq : splitChild? row19941Orientation.signs box19941_28_gram432_run0 0 0 1 11 (76507231516296) true = box19941_28_gram432_right := by decide +kernel

private def box19941_28_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram432_left.bind (run row19941Orientation.signs 5 0x43919541934191b454b1))).map Grid.toRows)
private def box19941_28_gram433_run0 : Option (Grid 12) := box19941_28_gram433_run0Rows.map Grid.ofRows
private theorem box19941_28_gram433_run0_eq : (box19941_28_gram432_left.bind (run row19941Orientation.signs 5 0x43919541934191b454b1)) = box19941_28_gram433_run0 := by decide +kernel

private theorem box19941_28_gram433_run : box19941_28_gram432_left.bind (run row19941Orientation.signs 5 0x43919541934191b454b1) = box19941_28_gram433_run0 :=
  box19941_28_gram433_run0_eq

private def box19941_28_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram433_run0 0 0 4 11 (186598911097747) false).map Grid.toRows)
private def box19941_28_gram433_left : Option (Grid 12) := box19941_28_gram433_leftRows.map Grid.ofRows
private theorem box19941_28_gram433_left_eq : splitChild? row19941Orientation.signs box19941_28_gram433_run0 0 0 4 11 (186598911097747) false = box19941_28_gram433_left := by decide +kernel

private def box19941_28_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram433_run0 0 0 4 11 (186598911097747) true).map Grid.toRows)
private def box19941_28_gram433_right : Option (Grid 12) := box19941_28_gram433_rightRows.map Grid.ofRows
private theorem box19941_28_gram433_right_eq : splitChild? row19941Orientation.signs box19941_28_gram433_run0 0 0 4 11 (186598911097747) true = box19941_28_gram433_right := by decide +kernel

private def box19941_28_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram433_left.bind (run row19941Orientation.signs 16 0x84b9b98484b9b98484b9b98484b9b98484b9b98484b9b98484b9b98484b9a9b4))).map Grid.toRows)
private def box19941_28_gram434_run0 : Option (Grid 12) := box19941_28_gram434_run0Rows.map Grid.ofRows
private theorem box19941_28_gram434_run0_eq : (box19941_28_gram433_left.bind (run row19941Orientation.signs 16 0x84b9b98484b9b98484b9b98484b9b98484b9b98484b9b98484b9b98484b9a9b4)) = box19941_28_gram434_run0 := by decide +kernel

private theorem box19941_28_gram434_run : box19941_28_gram433_left.bind (run row19941Orientation.signs 16 0x84b9b98484b9b98484b9b98484b9b98484b9b98484b9b98484b9b98484b9a9b4) = box19941_28_gram434_run0 :=
  box19941_28_gram434_run0_eq

private def box19941_28_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram434_run0 0 0 3 11 (-96415740332584) false).map Grid.toRows)
private def box19941_28_gram434_left : Option (Grid 12) := box19941_28_gram434_leftRows.map Grid.ofRows
private theorem box19941_28_gram434_left_eq : splitChild? row19941Orientation.signs box19941_28_gram434_run0 0 0 3 11 (-96415740332584) false = box19941_28_gram434_left := by decide +kernel

private def box19941_28_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram434_run0 0 0 3 11 (-96415740332584) true).map Grid.toRows)
private def box19941_28_gram434_right : Option (Grid 12) := box19941_28_gram434_rightRows.map Grid.ofRows
private theorem box19941_28_gram434_right_eq : splitChild? row19941Orientation.signs box19941_28_gram434_run0 0 0 3 11 (-96415740332584) true = box19941_28_gram434_right := by decide +kernel

private def box19941_28_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram434_left.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_28_gram435_run0 : Option (Grid 12) := box19941_28_gram435_run0Rows.map Grid.ofRows
private theorem box19941_28_gram435_run0_eq : (box19941_28_gram434_left.bind (run row19941Orientation.signs 1 0xb084)) = box19941_28_gram435_run0 := by decide +kernel

private theorem box19941_28_gram435_run : box19941_28_gram434_left.bind (run row19941Orientation.signs 1 0xb084) = box19941_28_gram435_run0 :=
  box19941_28_gram435_run0_eq

private def box19941_28_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram435_run0 0 0 1 11 (55280080762507) false).map Grid.toRows)
private def box19941_28_gram435_left : Option (Grid 12) := box19941_28_gram435_leftRows.map Grid.ofRows
private theorem box19941_28_gram435_left_eq : splitChild? row19941Orientation.signs box19941_28_gram435_run0 0 0 1 11 (55280080762507) false = box19941_28_gram435_left := by decide +kernel

private def box19941_28_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram435_run0 0 0 1 11 (55280080762507) true).map Grid.toRows)
private def box19941_28_gram435_right : Option (Grid 12) := box19941_28_gram435_rightRows.map Grid.ofRows
private theorem box19941_28_gram435_right_eq : splitChild? row19941Orientation.signs box19941_28_gram435_run0 0 0 1 11 (55280080762507) true = box19941_28_gram435_right := by decide +kernel

private def box19941_28_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram435_left.bind (run row19941Orientation.signs 4 0x4031431040b1b031))).map Grid.toRows)
private def box19941_28_gram436_run0 : Option (Grid 12) := box19941_28_gram436_run0Rows.map Grid.ofRows
private theorem box19941_28_gram436_run0_eq : (box19941_28_gram435_left.bind (run row19941Orientation.signs 4 0x4031431040b1b031)) = box19941_28_gram436_run0 := by decide +kernel

private theorem box19941_28_gram436_run : box19941_28_gram435_left.bind (run row19941Orientation.signs 4 0x4031431040b1b031) = box19941_28_gram436_run0 :=
  box19941_28_gram436_run0_eq

def box19941_28_gram436 : Tree 12 := .close 4 0x4031431040b1b031
private theorem box19941_28_gram436_checked : box19941_28_gram436.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram435_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram436_run (by decide +kernel)

private def box19941_28_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram435_right.bind (run row19941Orientation.signs 12 0x97a5a97575a49784a974a5b197417541874074baa1b4b731))).map Grid.toRows)
private def box19941_28_gram437_run0 : Option (Grid 12) := box19941_28_gram437_run0Rows.map Grid.ofRows
private theorem box19941_28_gram437_run0_eq : (box19941_28_gram435_right.bind (run row19941Orientation.signs 12 0x97a5a97575a49784a974a5b197417541874074baa1b4b731)) = box19941_28_gram437_run0 := by decide +kernel

private theorem box19941_28_gram437_run : box19941_28_gram435_right.bind (run row19941Orientation.signs 12 0x97a5a97575a49784a974a5b197417541874074baa1b4b731) = box19941_28_gram437_run0 :=
  box19941_28_gram437_run0_eq

def box19941_28_gram437 : Tree 12 := .close 12 0x97a5a97575a49784a974a5b197417541874074baa1b4b731
private theorem box19941_28_gram437_checked : box19941_28_gram437.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram435_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram437_run (by decide +kernel)

def box19941_28_gram435 : Tree 12 := .split 1 0xb084 1 11 (55280080762507) box19941_28_gram436 box19941_28_gram437
private theorem box19941_28_gram435_checked : box19941_28_gram435.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram434_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram435_run box19941_28_gram435_left_eq box19941_28_gram435_right_eq box19941_28_gram436_checked box19941_28_gram437_checked

private def box19941_28_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram434_right.bind (run row19941Orientation.signs 9 0x9653653293b19341534163b943b8b695b984))).map Grid.toRows)
private def box19941_28_gram438_run0 : Option (Grid 12) := box19941_28_gram438_run0Rows.map Grid.ofRows
private theorem box19941_28_gram438_run0_eq : (box19941_28_gram434_right.bind (run row19941Orientation.signs 9 0x9653653293b19341534163b943b8b695b984)) = box19941_28_gram438_run0 := by decide +kernel

private theorem box19941_28_gram438_run : box19941_28_gram434_right.bind (run row19941Orientation.signs 9 0x9653653293b19341534163b943b8b695b984) = box19941_28_gram438_run0 :=
  box19941_28_gram438_run0_eq

def box19941_28_gram438 : Tree 12 := .close 9 0x9653653293b19341534163b943b8b695b984
private theorem box19941_28_gram438_checked : box19941_28_gram438.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram434_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram438_run (by decide +kernel)

def box19941_28_gram434 : Tree 12 := .split 16 0x84b9b98484b9b98484b9b98484b9b98484b9b98484b9b98484b9b98484b9a9b4 3 11 (-96415740332584) box19941_28_gram435 box19941_28_gram438
private theorem box19941_28_gram434_checked : box19941_28_gram434.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram433_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram434_run box19941_28_gram434_left_eq box19941_28_gram434_right_eq box19941_28_gram435_checked box19941_28_gram438_checked

private def box19941_28_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram433_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_28_gram439_run0 : Option (Grid 12) := box19941_28_gram439_run0Rows.map Grid.ofRows
private theorem box19941_28_gram439_run0_eq : (box19941_28_gram433_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_28_gram439_run0 := by decide +kernel

private theorem box19941_28_gram439_run : box19941_28_gram433_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_28_gram439_run0 :=
  box19941_28_gram439_run0_eq

def box19941_28_gram439 : Tree 12 := .close 1 0xb084
private theorem box19941_28_gram439_checked : box19941_28_gram439.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram433_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram439_run (by decide +kernel)

def box19941_28_gram433 : Tree 12 := .split 5 0x43919541934191b454b1 4 11 (186598911097747) box19941_28_gram434 box19941_28_gram439
private theorem box19941_28_gram433_checked : box19941_28_gram433.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram432_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram433_run box19941_28_gram433_left_eq box19941_28_gram433_right_eq box19941_28_gram434_checked box19941_28_gram439_checked

private theorem box19941_28_gram440_run : box19941_28_gram432_right.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram432_right :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram432_right

private def box19941_28_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram432_right 0 0 4 11 (186598911097747) false).map Grid.toRows)
private def box19941_28_gram440_left : Option (Grid 12) := box19941_28_gram440_leftRows.map Grid.ofRows
private theorem box19941_28_gram440_left_eq : splitChild? row19941Orientation.signs box19941_28_gram432_right 0 0 4 11 (186598911097747) false = box19941_28_gram440_left := by decide +kernel

private def box19941_28_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram432_right 0 0 4 11 (186598911097747) true).map Grid.toRows)
private def box19941_28_gram440_right : Option (Grid 12) := box19941_28_gram440_rightRows.map Grid.ofRows
private theorem box19941_28_gram440_right_eq : splitChild? row19941Orientation.signs box19941_28_gram432_right 0 0 4 11 (186598911097747) true = box19941_28_gram440_right := by decide +kernel

private def box19941_28_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram440_left.bind (run row19941Orientation.signs 19 0x84b9b98484b9b98484b9b98484b9b98484b9b98484b9b98484b9b98484b9a9b4a1b491b4b694))).map Grid.toRows)
private def box19941_28_gram441_run0 : Option (Grid 12) := box19941_28_gram441_run0Rows.map Grid.ofRows
private theorem box19941_28_gram441_run0_eq : (box19941_28_gram440_left.bind (run row19941Orientation.signs 19 0x84b9b98484b9b98484b9b98484b9b98484b9b98484b9b98484b9b98484b9a9b4a1b491b4b694)) = box19941_28_gram441_run0 := by decide +kernel

private theorem box19941_28_gram441_run : box19941_28_gram440_left.bind (run row19941Orientation.signs 19 0x84b9b98484b9b98484b9b98484b9b98484b9b98484b9b98484b9b98484b9a9b4a1b491b4b694) = box19941_28_gram441_run0 :=
  box19941_28_gram441_run0_eq

private def box19941_28_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram441_run0 0 0 3 11 (-96415740332584) false).map Grid.toRows)
private def box19941_28_gram441_left : Option (Grid 12) := box19941_28_gram441_leftRows.map Grid.ofRows
private theorem box19941_28_gram441_left_eq : splitChild? row19941Orientation.signs box19941_28_gram441_run0 0 0 3 11 (-96415740332584) false = box19941_28_gram441_left := by decide +kernel

private def box19941_28_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram441_run0 0 0 3 11 (-96415740332584) true).map Grid.toRows)
private def box19941_28_gram441_right : Option (Grid 12) := box19941_28_gram441_rightRows.map Grid.ofRows
private theorem box19941_28_gram441_right_eq : splitChild? row19941Orientation.signs box19941_28_gram441_run0 0 0 3 11 (-96415740332584) true = box19941_28_gram441_right := by decide +kernel

private def box19941_28_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram441_left.bind (run row19941Orientation.signs 10 0xb973b7a19371b741974174ba74b993b8b984b731))).map Grid.toRows)
private def box19941_28_gram442_run0 : Option (Grid 12) := box19941_28_gram442_run0Rows.map Grid.ofRows
private theorem box19941_28_gram442_run0_eq : (box19941_28_gram441_left.bind (run row19941Orientation.signs 10 0xb973b7a19371b741974174ba74b993b8b984b731)) = box19941_28_gram442_run0 := by decide +kernel

private theorem box19941_28_gram442_run : box19941_28_gram441_left.bind (run row19941Orientation.signs 10 0xb973b7a19371b741974174ba74b993b8b984b731) = box19941_28_gram442_run0 :=
  box19941_28_gram442_run0_eq

def box19941_28_gram442 : Tree 12 := .close 10 0xb973b7a19371b741974174ba74b993b8b984b731
private theorem box19941_28_gram442_checked : box19941_28_gram442.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram441_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram442_run (by decide +kernel)

private def box19941_28_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram441_right.bind (run row19941Orientation.signs 5 0x6152653263b993b843b8))).map Grid.toRows)
private def box19941_28_gram443_run0 : Option (Grid 12) := box19941_28_gram443_run0Rows.map Grid.ofRows
private theorem box19941_28_gram443_run0_eq : (box19941_28_gram441_right.bind (run row19941Orientation.signs 5 0x6152653263b993b843b8)) = box19941_28_gram443_run0 := by decide +kernel

private theorem box19941_28_gram443_run : box19941_28_gram441_right.bind (run row19941Orientation.signs 5 0x6152653263b993b843b8) = box19941_28_gram443_run0 :=
  box19941_28_gram443_run0_eq

private def box19941_28_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram443_run0 0 0 1 11 (97734382270085) false).map Grid.toRows)
private def box19941_28_gram443_left : Option (Grid 12) := box19941_28_gram443_leftRows.map Grid.ofRows
private theorem box19941_28_gram443_left_eq : splitChild? row19941Orientation.signs box19941_28_gram443_run0 0 0 1 11 (97734382270085) false = box19941_28_gram443_left := by decide +kernel

private def box19941_28_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram443_run0 0 0 1 11 (97734382270085) true).map Grid.toRows)
private def box19941_28_gram443_right : Option (Grid 12) := box19941_28_gram443_rightRows.map Grid.ofRows
private theorem box19941_28_gram443_right_eq : splitChild? row19941Orientation.signs box19941_28_gram443_run0 0 0 1 11 (97734382270085) true = box19941_28_gram443_right := by decide +kernel

private def box19941_28_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram443_left.bind (run row19941Orientation.signs 13 0x95a7759697a5a97597b3a5b1756195419341a1b491b4615354b1))).map Grid.toRows)
private def box19941_28_gram444_run0 : Option (Grid 12) := box19941_28_gram444_run0Rows.map Grid.ofRows
private theorem box19941_28_gram444_run0_eq : (box19941_28_gram443_left.bind (run row19941Orientation.signs 13 0x95a7759697a5a97597b3a5b1756195419341a1b491b4615354b1)) = box19941_28_gram444_run0 := by decide +kernel

private theorem box19941_28_gram444_run : box19941_28_gram443_left.bind (run row19941Orientation.signs 13 0x95a7759697a5a97597b3a5b1756195419341a1b491b4615354b1) = box19941_28_gram444_run0 :=
  box19941_28_gram444_run0_eq

def box19941_28_gram444 : Tree 12 := .close 13 0x95a7759697a5a97597b3a5b1756195419341a1b491b4615354b1
private theorem box19941_28_gram444_checked : box19941_28_gram444.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram443_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram444_run (by decide +kernel)

private def box19941_28_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram443_right.bind (run row19941Orientation.signs 14 0x97539741754174ba74b993b895a795b4b98497b3a5b154b17561b731))).map Grid.toRows)
private def box19941_28_gram445_run0 : Option (Grid 12) := box19941_28_gram445_run0Rows.map Grid.ofRows
private theorem box19941_28_gram445_run0_eq : (box19941_28_gram443_right.bind (run row19941Orientation.signs 14 0x97539741754174ba74b993b895a795b4b98497b3a5b154b17561b731)) = box19941_28_gram445_run0 := by decide +kernel

private theorem box19941_28_gram445_run : box19941_28_gram443_right.bind (run row19941Orientation.signs 14 0x97539741754174ba74b993b895a795b4b98497b3a5b154b17561b731) = box19941_28_gram445_run0 :=
  box19941_28_gram445_run0_eq

def box19941_28_gram445 : Tree 12 := .close 14 0x97539741754174ba74b993b895a795b4b98497b3a5b154b17561b731
private theorem box19941_28_gram445_checked : box19941_28_gram445.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram443_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram445_run (by decide +kernel)

def box19941_28_gram443 : Tree 12 := .split 5 0x6152653263b993b843b8 1 11 (97734382270085) box19941_28_gram444 box19941_28_gram445
private theorem box19941_28_gram443_checked : box19941_28_gram443.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram441_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram443_run box19941_28_gram443_left_eq box19941_28_gram443_right_eq box19941_28_gram444_checked box19941_28_gram445_checked

def box19941_28_gram441 : Tree 12 := .split 19 0x84b9b98484b9b98484b9b98484b9b98484b9b98484b9b98484b9b98484b9a9b4a1b491b4b694 3 11 (-96415740332584) box19941_28_gram442 box19941_28_gram443
private theorem box19941_28_gram441_checked : box19941_28_gram441.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram440_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram441_run box19941_28_gram441_left_eq box19941_28_gram441_right_eq box19941_28_gram442_checked box19941_28_gram443_checked

private def box19941_28_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram440_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_28_gram446_run0 : Option (Grid 12) := box19941_28_gram446_run0Rows.map Grid.ofRows
private theorem box19941_28_gram446_run0_eq : (box19941_28_gram440_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_28_gram446_run0 := by decide +kernel

private theorem box19941_28_gram446_run : box19941_28_gram440_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_28_gram446_run0 :=
  box19941_28_gram446_run0_eq

def box19941_28_gram446 : Tree 12 := .close 1 0xb084
private theorem box19941_28_gram446_checked : box19941_28_gram446.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram440_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram446_run (by decide +kernel)

def box19941_28_gram440 : Tree 12 := .split 0 0x0 4 11 (186598911097747) box19941_28_gram441 box19941_28_gram446
private theorem box19941_28_gram440_checked : box19941_28_gram440.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram432_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram440_run box19941_28_gram440_left_eq box19941_28_gram440_right_eq box19941_28_gram441_checked box19941_28_gram446_checked

def box19941_28_gram432 : Tree 12 := .split 2 0x43b8b1a4 1 11 (76507231516296) box19941_28_gram433 box19941_28_gram440
private theorem box19941_28_gram432_checked : box19941_28_gram432.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram402_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram432_run box19941_28_gram432_left_eq box19941_28_gram432_right_eq box19941_28_gram433_checked box19941_28_gram440_checked

def box19941_28_gram402 : Tree 12 := .split 0 0x0 4 11 (164053118406456) box19941_28_gram403 box19941_28_gram432
private theorem box19941_28_gram402_checked : box19941_28_gram402.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram401_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram402_run box19941_28_gram402_left_eq box19941_28_gram402_right_eq box19941_28_gram403_checked box19941_28_gram432_checked

private def box19941_28_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram401_right.bind (run row19941Orientation.signs 1 0xb083))).map Grid.toRows)
private def box19941_28_gram447_run0 : Option (Grid 12) := box19941_28_gram447_run0Rows.map Grid.ofRows
private theorem box19941_28_gram447_run0_eq : (box19941_28_gram401_right.bind (run row19941Orientation.signs 1 0xb083)) = box19941_28_gram447_run0 := by decide +kernel

private theorem box19941_28_gram447_run : box19941_28_gram401_right.bind (run row19941Orientation.signs 1 0xb083) = box19941_28_gram447_run0 :=
  box19941_28_gram447_run0_eq

private def box19941_28_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram447_run0 0 0 4 11 (164053118406456) false).map Grid.toRows)
private def box19941_28_gram447_left : Option (Grid 12) := box19941_28_gram447_leftRows.map Grid.ofRows
private theorem box19941_28_gram447_left_eq : splitChild? row19941Orientation.signs box19941_28_gram447_run0 0 0 4 11 (164053118406456) false = box19941_28_gram447_left := by decide +kernel

private def box19941_28_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram447_run0 0 0 4 11 (164053118406456) true).map Grid.toRows)
private def box19941_28_gram447_right : Option (Grid 12) := box19941_28_gram447_rightRows.map Grid.ofRows
private theorem box19941_28_gram447_right_eq : splitChild? row19941Orientation.signs box19941_28_gram447_run0 0 0 4 11 (164053118406456) true = box19941_28_gram447_right := by decide +kernel

private theorem box19941_28_gram448_run : box19941_28_gram447_left.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram447_left :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram447_left

private def box19941_28_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram447_left 0 0 1 11 (73869947641292) false).map Grid.toRows)
private def box19941_28_gram448_left : Option (Grid 12) := box19941_28_gram448_leftRows.map Grid.ofRows
private theorem box19941_28_gram448_left_eq : splitChild? row19941Orientation.signs box19941_28_gram447_left 0 0 1 11 (73869947641292) false = box19941_28_gram448_left := by decide +kernel

private def box19941_28_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram447_left 0 0 1 11 (73869947641292) true).map Grid.toRows)
private def box19941_28_gram448_right : Option (Grid 12) := box19941_28_gram448_rightRows.map Grid.ofRows
private theorem box19941_28_gram448_right_eq : splitChild? row19941Orientation.signs box19941_28_gram447_left 0 0 1 11 (73869947641292) true = box19941_28_gram448_right := by decide +kernel

private def box19941_28_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram448_left.bind (run row19941Orientation.signs 4 0x10b3b052b231b031))).map Grid.toRows)
private def box19941_28_gram449_run0 : Option (Grid 12) := box19941_28_gram449_run0Rows.map Grid.ofRows
private theorem box19941_28_gram449_run0_eq : (box19941_28_gram448_left.bind (run row19941Orientation.signs 4 0x10b3b052b231b031)) = box19941_28_gram449_run0 := by decide +kernel

private theorem box19941_28_gram449_run : box19941_28_gram448_left.bind (run row19941Orientation.signs 4 0x10b3b052b231b031) = box19941_28_gram449_run0 :=
  box19941_28_gram449_run0_eq

def box19941_28_gram449 : Tree 12 := .close 4 0x10b3b052b231b031
private theorem box19941_28_gram449_checked : box19941_28_gram449.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram448_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram449_run (by decide +kernel)

private def box19941_28_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram448_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_28_gram450_run0 : Option (Grid 12) := box19941_28_gram450_run0Rows.map Grid.ofRows
private theorem box19941_28_gram450_run0_eq : (box19941_28_gram448_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_28_gram450_run0 := by decide +kernel

private theorem box19941_28_gram450_run : box19941_28_gram448_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_28_gram450_run0 :=
  box19941_28_gram450_run0_eq

private def box19941_28_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram450_run0 0 0 3 11 (-51324154950002) false).map Grid.toRows)
private def box19941_28_gram450_left : Option (Grid 12) := box19941_28_gram450_leftRows.map Grid.ofRows
private theorem box19941_28_gram450_left_eq : splitChild? row19941Orientation.signs box19941_28_gram450_run0 0 0 3 11 (-51324154950002) false = box19941_28_gram450_left := by decide +kernel

private def box19941_28_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram450_run0 0 0 3 11 (-51324154950002) true).map Grid.toRows)
private def box19941_28_gram450_right : Option (Grid 12) := box19941_28_gram450_rightRows.map Grid.ofRows
private theorem box19941_28_gram450_right_eq : splitChild? row19941Orientation.signs box19941_28_gram450_run0 0 0 3 11 (-51324154950002) true = box19941_28_gram450_right := by decide +kernel

private theorem box19941_28_gram451_run : box19941_28_gram450_left.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram450_left :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram450_left

private def box19941_28_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram450_left 0 0 1 11 (96415740332583) false).map Grid.toRows)
private def box19941_28_gram451_left : Option (Grid 12) := box19941_28_gram451_leftRows.map Grid.ofRows
private theorem box19941_28_gram451_left_eq : splitChild? row19941Orientation.signs box19941_28_gram450_left 0 0 1 11 (96415740332583) false = box19941_28_gram451_left := by decide +kernel

private def box19941_28_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram450_left 0 0 1 11 (96415740332583) true).map Grid.toRows)
private def box19941_28_gram451_right : Option (Grid 12) := box19941_28_gram451_rightRows.map Grid.ofRows
private theorem box19941_28_gram451_right_eq : splitChild? row19941Orientation.signs box19941_28_gram450_left 0 0 1 11 (96415740332583) true = box19941_28_gram451_right := by decide +kernel

private def box19941_28_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram451_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_28_gram452_run0 : Option (Grid 12) := box19941_28_gram452_run0Rows.map Grid.ofRows
private theorem box19941_28_gram452_run0_eq : (box19941_28_gram451_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_28_gram452_run0 := by decide +kernel

private theorem box19941_28_gram452_run : box19941_28_gram451_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_28_gram452_run0 :=
  box19941_28_gram452_run0_eq

def box19941_28_gram452 : Tree 12 := .close 1 0xb031
private theorem box19941_28_gram452_checked : box19941_28_gram452.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram451_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram452_run (by decide +kernel)

private def box19941_28_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram451_right.bind (run row19941Orientation.signs 17 0xb630b62060b3b683b65260526532b031502121306320321021b5b25353b1b251b051))).map Grid.toRows)
private def box19941_28_gram453_run0 : Option (Grid 12) := box19941_28_gram453_run0Rows.map Grid.ofRows
private theorem box19941_28_gram453_run0_eq : (box19941_28_gram451_right.bind (run row19941Orientation.signs 17 0xb630b62060b3b683b65260526532b031502121306320321021b5b25353b1b251b051)) = box19941_28_gram453_run0 := by decide +kernel

private theorem box19941_28_gram453_run : box19941_28_gram451_right.bind (run row19941Orientation.signs 17 0xb630b62060b3b683b65260526532b031502121306320321021b5b25353b1b251b051) = box19941_28_gram453_run0 :=
  box19941_28_gram453_run0_eq

def box19941_28_gram453 : Tree 12 := .close 17 0xb630b62060b3b683b65260526532b031502121306320321021b5b25353b1b251b051
private theorem box19941_28_gram453_checked : box19941_28_gram453.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram451_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram453_run (by decide +kernel)

def box19941_28_gram451 : Tree 12 := .split 0 0x0 1 11 (96415740332583) box19941_28_gram452 box19941_28_gram453
private theorem box19941_28_gram451_checked : box19941_28_gram451.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram450_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram451_run box19941_28_gram451_left_eq box19941_28_gram451_right_eq box19941_28_gram452_checked box19941_28_gram453_checked

private def box19941_28_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram450_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_28_gram454_run0 : Option (Grid 12) := box19941_28_gram454_run0Rows.map Grid.ofRows
private theorem box19941_28_gram454_run0_eq : (box19941_28_gram450_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_28_gram454_run0 := by decide +kernel

private theorem box19941_28_gram454_run : box19941_28_gram450_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_28_gram454_run0 :=
  box19941_28_gram454_run0_eq

def box19941_28_gram454 : Tree 12 := .close 1 0xb031
private theorem box19941_28_gram454_checked : box19941_28_gram454.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram450_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram454_run (by decide +kernel)

def box19941_28_gram450 : Tree 12 := .split 1 0xb051 3 11 (-51324154950002) box19941_28_gram451 box19941_28_gram454
private theorem box19941_28_gram450_checked : box19941_28_gram450.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram448_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram450_run box19941_28_gram450_left_eq box19941_28_gram450_right_eq box19941_28_gram451_checked box19941_28_gram454_checked

def box19941_28_gram448 : Tree 12 := .split 0 0x0 1 11 (73869947641292) box19941_28_gram449 box19941_28_gram450
private theorem box19941_28_gram448_checked : box19941_28_gram448.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram447_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram448_run box19941_28_gram448_left_eq box19941_28_gram448_right_eq box19941_28_gram449_checked box19941_28_gram450_checked

private def box19941_28_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram447_right.bind (run row19941Orientation.signs 8 0x843181949173934184b943b891b4b9a4))).map Grid.toRows)
private def box19941_28_gram455_run0 : Option (Grid 12) := box19941_28_gram455_run0Rows.map Grid.ofRows
private theorem box19941_28_gram455_run0_eq : (box19941_28_gram447_right.bind (run row19941Orientation.signs 8 0x843181949173934184b943b891b4b9a4)) = box19941_28_gram455_run0 := by decide +kernel

private theorem box19941_28_gram455_run : box19941_28_gram447_right.bind (run row19941Orientation.signs 8 0x843181949173934184b943b891b4b9a4) = box19941_28_gram455_run0 :=
  box19941_28_gram455_run0_eq

def box19941_28_gram455 : Tree 12 := .close 8 0x843181949173934184b943b891b4b9a4
private theorem box19941_28_gram455_checked : box19941_28_gram455.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram447_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram455_run (by decide +kernel)

def box19941_28_gram447 : Tree 12 := .split 1 0xb083 4 11 (164053118406456) box19941_28_gram448 box19941_28_gram455
private theorem box19941_28_gram447_checked : box19941_28_gram447.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram401_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram447_run box19941_28_gram447_left_eq box19941_28_gram447_right_eq box19941_28_gram448_checked box19941_28_gram455_checked

def box19941_28_gram401 : Tree 12 := .split 0 0x0 3 11 (-73869947641293) box19941_28_gram402 box19941_28_gram447
theorem box19941_28_gram401_checked : box19941_28_gram401.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram201_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram401_run box19941_28_gram401_left_eq box19941_28_gram401_right_eq box19941_28_gram402_checked box19941_28_gram447_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
