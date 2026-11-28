module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box18.Bounds

/-! # Gram checks for row 19941 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_18_gram255_run : box19941_18_gram165_right.bind (run row19941Orientation.signs 0 0x0) = box19941_18_gram165_right :=
  run_from_zero row19941Orientation.signs 0 box19941_18_gram165_right

private def box19941_18_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram165_right 0 0 1 11 (69312436210029) false).map Grid.toRows)
private def box19941_18_gram255_left : Option (Grid 12) := box19941_18_gram255_leftRows.map Grid.ofRows
private theorem box19941_18_gram255_left_eq : splitChild? row19941Orientation.signs box19941_18_gram165_right 0 0 1 11 (69312436210029) false = box19941_18_gram255_left := by decide +kernel

private def box19941_18_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram165_right 0 0 1 11 (69312436210029) true).map Grid.toRows)
private def box19941_18_gram255_right : Option (Grid 12) := box19941_18_gram255_rightRows.map Grid.ofRows
private theorem box19941_18_gram255_right_eq : splitChild? row19941Orientation.signs box19941_18_gram165_right 0 0 1 11 (69312436210029) true = box19941_18_gram255_right := by decide +kernel

private theorem box19941_18_gram256_run : box19941_18_gram255_left.bind (run row19941Orientation.signs 0 0x0) = box19941_18_gram255_left :=
  run_from_zero row19941Orientation.signs 0 box19941_18_gram255_left

private def box19941_18_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram255_left 0 0 3 11 (-69312436210029) false).map Grid.toRows)
private def box19941_18_gram256_left : Option (Grid 12) := box19941_18_gram256_leftRows.map Grid.ofRows
private theorem box19941_18_gram256_left_eq : splitChild? row19941Orientation.signs box19941_18_gram255_left 0 0 3 11 (-69312436210029) false = box19941_18_gram256_left := by decide +kernel

private def box19941_18_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram255_left 0 0 3 11 (-69312436210029) true).map Grid.toRows)
private def box19941_18_gram256_right : Option (Grid 12) := box19941_18_gram256_rightRows.map Grid.ofRows
private theorem box19941_18_gram256_right_eq : splitChild? row19941Orientation.signs box19941_18_gram255_left 0 0 3 11 (-69312436210029) true = box19941_18_gram256_right := by decide +kernel

private theorem box19941_18_gram257_run : box19941_18_gram256_left.bind (run row19941Orientation.signs 0 0x0) = box19941_18_gram256_left :=
  run_from_zero row19941Orientation.signs 0 box19941_18_gram256_left

private def box19941_18_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram256_left 0 0 4 11 (161302494906259) false).map Grid.toRows)
private def box19941_18_gram257_left : Option (Grid 12) := box19941_18_gram257_leftRows.map Grid.ofRows
private theorem box19941_18_gram257_left_eq : splitChild? row19941Orientation.signs box19941_18_gram256_left 0 0 4 11 (161302494906259) false = box19941_18_gram257_left := by decide +kernel

private def box19941_18_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram256_left 0 0 4 11 (161302494906259) true).map Grid.toRows)
private def box19941_18_gram257_right : Option (Grid 12) := box19941_18_gram257_rightRows.map Grid.ofRows
private theorem box19941_18_gram257_right_eq : splitChild? row19941Orientation.signs box19941_18_gram256_left 0 0 4 11 (161302494906259) true = box19941_18_gram257_right := by decide +kernel

private theorem box19941_18_gram258_run : box19941_18_gram257_left.bind (run row19941Orientation.signs 0 0x0) = box19941_18_gram257_left :=
  run_from_zero row19941Orientation.signs 0 box19941_18_gram257_left

private def box19941_18_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram257_left 0 0 1 11 (46314921535971) false).map Grid.toRows)
private def box19941_18_gram258_left : Option (Grid 12) := box19941_18_gram258_leftRows.map Grid.ofRows
private theorem box19941_18_gram258_left_eq : splitChild? row19941Orientation.signs box19941_18_gram257_left 0 0 1 11 (46314921535971) false = box19941_18_gram258_left := by decide +kernel

private def box19941_18_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram257_left 0 0 1 11 (46314921535971) true).map Grid.toRows)
private def box19941_18_gram258_right : Option (Grid 12) := box19941_18_gram258_rightRows.map Grid.ofRows
private theorem box19941_18_gram258_right_eq : splitChild? row19941Orientation.signs box19941_18_gram257_left 0 0 1 11 (46314921535971) true = box19941_18_gram258_right := by decide +kernel

private def box19941_18_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram258_left.bind (run row19941Orientation.signs 32 0x43b542b554b3b2535362b310321021535362b0523210b2532153536221b0321021535362b05221b03210b2532153b052653221b03210b2532153b05221b0b3103210b2532153b05221b0b3103210b2532153b0523210b253215321b0b31032102153b05221b03240652053104310b253b0525041432143b0b310b21042b5b05254b140b1b231b031))).map Grid.toRows)
private def box19941_18_gram259_run0 : Option (Grid 12) := box19941_18_gram259_run0Rows.map Grid.ofRows
private theorem box19941_18_gram259_run0_eq : (box19941_18_gram258_left.bind (run row19941Orientation.signs 32 0x43b542b554b3b2535362b310321021535362b0523210b2532153536221b0321021535362b05221b03210b2532153b052653221b03210b2532153b05221b0b3103210b2532153b05221b0b3103210b2532153b0523210b253215321b0b31032102153b05221b03240652053104310b253b0525041432143b0b310b21042b5b05254b140b1b231b031)) = box19941_18_gram259_run0 := by decide +kernel

private def box19941_18_gram259_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram259_run0.bind (run row19941Orientation.signs 32 0x43b542b554b3b2535362b310321021535362b0523210b2532153536221b0321021535362b05221b03210b2532153b052653221b03210b2532153b05221b0b3103210b2532153b052))).map Grid.toRows)
private def box19941_18_gram259_run32 : Option (Grid 12) := box19941_18_gram259_run32Rows.map Grid.ofRows
private theorem box19941_18_gram259_run32_eq : (box19941_18_gram259_run0.bind (run row19941Orientation.signs 32 0x43b542b554b3b2535362b310321021535362b0523210b2532153536221b0321021535362b05221b03210b2532153b052653221b03210b2532153b05221b0b3103210b2532153b052)) = box19941_18_gram259_run32 := by decide +kernel

private def box19941_18_gram259_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram259_run32.bind (run row19941Orientation.signs 4 0x43b542b554b3b253))).map Grid.toRows)
private def box19941_18_gram259_run64 : Option (Grid 12) := box19941_18_gram259_run64Rows.map Grid.ofRows
private theorem box19941_18_gram259_run64_eq : (box19941_18_gram259_run32.bind (run row19941Orientation.signs 4 0x43b542b554b3b253)) = box19941_18_gram259_run64 := by decide +kernel

private theorem box19941_18_gram259_run : box19941_18_gram258_left.bind (run row19941Orientation.signs 68 0x43b542b554b3b2535362b310321021535362b0523210b2532153536221b0321021535362b05221b03210b2532153b052653221b03210b2532153b05221b0b3103210b2532153b05221b0b3103210b2532153b0523210b253215321b0b31032102153b05221b03240652053104310b253b0525041432143b0b310b21042b5b05254b140b1b231b031) = box19941_18_gram259_run64 :=
  run_from_eq row19941Orientation.signs 32 36 0x43b542b554b3b2535362b310321021535362b0523210b2532153536221b0321021535362b05221b03210b2532153b052653221b03210b2532153b05221b0b3103210b2532153b05221b0b3103210b2532153b0523210b253215321b0b31032102153b05221b03240652053104310b253b0525041432143b0b310b21042b5b05254b140b1b231b031 box19941_18_gram259_run0_eq (run_from_eq row19941Orientation.signs 32 4 0x43b542b554b3b2535362b310321021535362b0523210b2532153536221b0321021535362b05221b03210b2532153b052653221b03210b2532153b05221b0b3103210b2532153b052 box19941_18_gram259_run32_eq (box19941_18_gram259_run64_eq))

private def box19941_18_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram259_run64 0 0 4 11 (138304980232201) false).map Grid.toRows)
private def box19941_18_gram259_left : Option (Grid 12) := box19941_18_gram259_leftRows.map Grid.ofRows
private theorem box19941_18_gram259_left_eq : splitChild? row19941Orientation.signs box19941_18_gram259_run64 0 0 4 11 (138304980232201) false = box19941_18_gram259_left := by decide +kernel

private def box19941_18_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram259_run64 0 0 4 11 (138304980232201) true).map Grid.toRows)
private def box19941_18_gram259_right : Option (Grid 12) := box19941_18_gram259_rightRows.map Grid.ofRows
private theorem box19941_18_gram259_right_eq : splitChild? row19941Orientation.signs box19941_18_gram259_run64 0 0 4 11 (138304980232201) true = box19941_18_gram259_right := by decide +kernel

private def box19941_18_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram259_left.bind (run row19941Orientation.signs 3 0xb45343b1b431))).map Grid.toRows)
private def box19941_18_gram260_run0 : Option (Grid 12) := box19941_18_gram260_run0Rows.map Grid.ofRows
private theorem box19941_18_gram260_run0_eq : (box19941_18_gram259_left.bind (run row19941Orientation.signs 3 0xb45343b1b431)) = box19941_18_gram260_run0 := by decide +kernel

private theorem box19941_18_gram260_run : box19941_18_gram259_left.bind (run row19941Orientation.signs 3 0xb45343b1b431) = box19941_18_gram260_run0 :=
  box19941_18_gram260_run0_eq

def box19941_18_gram260 : Tree 12 := .close 3 0xb45343b1b431
private theorem box19941_18_gram260_checked : box19941_18_gram260.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram259_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram260_run (by decide +kernel)

private def box19941_18_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram259_right.bind (run row19941Orientation.signs 6 0xb453536254b143b1b4313240))).map Grid.toRows)
private def box19941_18_gram261_run0 : Option (Grid 12) := box19941_18_gram261_run0Rows.map Grid.ofRows
private theorem box19941_18_gram261_run0_eq : (box19941_18_gram259_right.bind (run row19941Orientation.signs 6 0xb453536254b143b1b4313240)) = box19941_18_gram261_run0 := by decide +kernel

private theorem box19941_18_gram261_run : box19941_18_gram259_right.bind (run row19941Orientation.signs 6 0xb453536254b143b1b4313240) = box19941_18_gram261_run0 :=
  box19941_18_gram261_run0_eq

def box19941_18_gram261 : Tree 12 := .close 6 0xb453536254b143b1b4313240
private theorem box19941_18_gram261_checked : box19941_18_gram261.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram259_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram261_run (by decide +kernel)

def box19941_18_gram259 : Tree 12 := .split 68 0x43b542b554b3b2535362b310321021535362b0523210b2532153536221b0321021535362b05221b03210b2532153b052653221b03210b2532153b05221b0b3103210b2532153b05221b0b3103210b2532153b0523210b253215321b0b31032102153b05221b03240652053104310b253b0525041432143b0b310b21042b5b05254b140b1b231b031 4 11 (138304980232201) box19941_18_gram260 box19941_18_gram261
private theorem box19941_18_gram259_checked : box19941_18_gram259.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram258_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram259_run box19941_18_gram259_left_eq box19941_18_gram259_right_eq box19941_18_gram260_checked box19941_18_gram261_checked

private def box19941_18_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram258_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_18_gram262_run0 : Option (Grid 12) := box19941_18_gram262_run0Rows.map Grid.ofRows
private theorem box19941_18_gram262_run0_eq : (box19941_18_gram258_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_18_gram262_run0 := by decide +kernel

private theorem box19941_18_gram262_run : box19941_18_gram258_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_18_gram262_run0 :=
  box19941_18_gram262_run0_eq

private def box19941_18_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram262_run0 0 0 3 11 (-92309950884087) false).map Grid.toRows)
private def box19941_18_gram262_left : Option (Grid 12) := box19941_18_gram262_leftRows.map Grid.ofRows
private theorem box19941_18_gram262_left_eq : splitChild? row19941Orientation.signs box19941_18_gram262_run0 0 0 3 11 (-92309950884087) false = box19941_18_gram262_left := by decide +kernel

private def box19941_18_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram262_run0 0 0 3 11 (-92309950884087) true).map Grid.toRows)
private def box19941_18_gram262_right : Option (Grid 12) := box19941_18_gram262_rightRows.map Grid.ofRows
private theorem box19941_18_gram262_right_eq : splitChild? row19941Orientation.signs box19941_18_gram262_run0 0 0 3 11 (-92309950884087) true = box19941_18_gram262_right := by decide +kernel

private def box19941_18_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram262_left.bind (run row19941Orientation.signs 2 0x74bab731))).map Grid.toRows)
private def box19941_18_gram263_run0 : Option (Grid 12) := box19941_18_gram263_run0Rows.map Grid.ofRows
private theorem box19941_18_gram263_run0_eq : (box19941_18_gram262_left.bind (run row19941Orientation.signs 2 0x74bab731)) = box19941_18_gram263_run0 := by decide +kernel

private theorem box19941_18_gram263_run : box19941_18_gram262_left.bind (run row19941Orientation.signs 2 0x74bab731) = box19941_18_gram263_run0 :=
  box19941_18_gram263_run0_eq

private def box19941_18_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram263_run0 0 0 4 11 (138304980232201) false).map Grid.toRows)
private def box19941_18_gram263_left : Option (Grid 12) := box19941_18_gram263_leftRows.map Grid.ofRows
private theorem box19941_18_gram263_left_eq : splitChild? row19941Orientation.signs box19941_18_gram263_run0 0 0 4 11 (138304980232201) false = box19941_18_gram263_left := by decide +kernel

private def box19941_18_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram263_run0 0 0 4 11 (138304980232201) true).map Grid.toRows)
private def box19941_18_gram263_right : Option (Grid 12) := box19941_18_gram263_rightRows.map Grid.ofRows
private theorem box19941_18_gram263_right_eq : splitChild? row19941Orientation.signs box19941_18_gram263_run0 0 0 4 11 (138304980232201) true = box19941_18_gram263_right := by decide +kernel

private def box19941_18_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram263_left.bind (run row19941Orientation.signs 6 0xb07470b3b07370b1b7a1a1b4))).map Grid.toRows)
private def box19941_18_gram264_run0 : Option (Grid 12) := box19941_18_gram264_run0Rows.map Grid.ofRows
private theorem box19941_18_gram264_run0_eq : (box19941_18_gram263_left.bind (run row19941Orientation.signs 6 0xb07470b3b07370b1b7a1a1b4)) = box19941_18_gram264_run0 := by decide +kernel

private theorem box19941_18_gram264_run : box19941_18_gram263_left.bind (run row19941Orientation.signs 6 0xb07470b3b07370b1b7a1a1b4) = box19941_18_gram264_run0 :=
  box19941_18_gram264_run0_eq

def box19941_18_gram264 : Tree 12 := .close 6 0xb07470b3b07370b1b7a1a1b4
private theorem box19941_18_gram264_checked : box19941_18_gram264.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram263_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram264_run (by decide +kernel)

private def box19941_18_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram263_right.bind (run row19941Orientation.signs 7 0x807487b370b3b7a174baa1b484b0))).map Grid.toRows)
private def box19941_18_gram265_run0 : Option (Grid 12) := box19941_18_gram265_run0Rows.map Grid.ofRows
private theorem box19941_18_gram265_run0_eq : (box19941_18_gram263_right.bind (run row19941Orientation.signs 7 0x807487b370b3b7a174baa1b484b0)) = box19941_18_gram265_run0 := by decide +kernel

private theorem box19941_18_gram265_run : box19941_18_gram263_right.bind (run row19941Orientation.signs 7 0x807487b370b3b7a174baa1b484b0) = box19941_18_gram265_run0 :=
  box19941_18_gram265_run0_eq

def box19941_18_gram265 : Tree 12 := .close 7 0x807487b370b3b7a174baa1b484b0
private theorem box19941_18_gram265_checked : box19941_18_gram265.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram263_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram265_run (by decide +kernel)

def box19941_18_gram263 : Tree 12 := .split 2 0x74bab731 4 11 (138304980232201) box19941_18_gram264 box19941_18_gram265
private theorem box19941_18_gram263_checked : box19941_18_gram263.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram262_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram263_run box19941_18_gram263_left_eq box19941_18_gram263_right_eq box19941_18_gram264_checked box19941_18_gram265_checked

private def box19941_18_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram262_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_18_gram266_run0 : Option (Grid 12) := box19941_18_gram266_run0Rows.map Grid.ofRows
private theorem box19941_18_gram266_run0_eq : (box19941_18_gram262_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_18_gram266_run0 := by decide +kernel

private theorem box19941_18_gram266_run : box19941_18_gram262_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_18_gram266_run0 :=
  box19941_18_gram266_run0_eq

def box19941_18_gram266 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_18_gram266_checked : box19941_18_gram266.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram262_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram266_run (by decide +kernel)

def box19941_18_gram262 : Tree 12 := .split 1 0xb051 3 11 (-92309950884087) box19941_18_gram263 box19941_18_gram266
private theorem box19941_18_gram262_checked : box19941_18_gram262.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram258_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram262_run box19941_18_gram262_left_eq box19941_18_gram262_right_eq box19941_18_gram263_checked box19941_18_gram266_checked

def box19941_18_gram258 : Tree 12 := .split 0 0x0 1 11 (46314921535971) box19941_18_gram259 box19941_18_gram262
private theorem box19941_18_gram258_checked : box19941_18_gram258.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram257_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram258_run box19941_18_gram258_left_eq box19941_18_gram258_right_eq box19941_18_gram259_checked box19941_18_gram262_checked

private def box19941_18_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram257_right.bind (run row19941Orientation.signs 2 0xb1a454b1))).map Grid.toRows)
private def box19941_18_gram267_run0 : Option (Grid 12) := box19941_18_gram267_run0Rows.map Grid.ofRows
private theorem box19941_18_gram267_run0_eq : (box19941_18_gram257_right.bind (run row19941Orientation.signs 2 0xb1a454b1)) = box19941_18_gram267_run0 := by decide +kernel

private theorem box19941_18_gram267_run : box19941_18_gram257_right.bind (run row19941Orientation.signs 2 0xb1a454b1) = box19941_18_gram267_run0 :=
  box19941_18_gram267_run0_eq

private def box19941_18_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram267_run0 0 0 3 11 (-92309950884087) false).map Grid.toRows)
private def box19941_18_gram267_left : Option (Grid 12) := box19941_18_gram267_leftRows.map Grid.ofRows
private theorem box19941_18_gram267_left_eq : splitChild? row19941Orientation.signs box19941_18_gram267_run0 0 0 3 11 (-92309950884087) false = box19941_18_gram267_left := by decide +kernel

private def box19941_18_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram267_run0 0 0 3 11 (-92309950884087) true).map Grid.toRows)
private def box19941_18_gram267_right : Option (Grid 12) := box19941_18_gram267_rightRows.map Grid.ofRows
private theorem box19941_18_gram267_right_eq : splitChild? row19941Orientation.signs box19941_18_gram267_run0 0 0 3 11 (-92309950884087) true = box19941_18_gram267_right := by decide +kernel

private theorem box19941_18_gram268_run : box19941_18_gram267_left.bind (run row19941Orientation.signs 0 0x0) = box19941_18_gram267_left :=
  run_from_zero row19941Orientation.signs 0 box19941_18_gram267_left

private def box19941_18_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram267_left 0 0 4 11 (184300009580316) false).map Grid.toRows)
private def box19941_18_gram268_left : Option (Grid 12) := box19941_18_gram268_leftRows.map Grid.ofRows
private theorem box19941_18_gram268_left_eq : splitChild? row19941Orientation.signs box19941_18_gram267_left 0 0 4 11 (184300009580316) false = box19941_18_gram268_left := by decide +kernel

private def box19941_18_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram267_left 0 0 4 11 (184300009580316) true).map Grid.toRows)
private def box19941_18_gram268_right : Option (Grid 12) := box19941_18_gram268_rightRows.map Grid.ofRows
private theorem box19941_18_gram268_right_eq : splitChild? row19941Orientation.signs box19941_18_gram267_left 0 0 4 11 (184300009580316) true = box19941_18_gram268_right := by decide +kernel

private def box19941_18_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram268_left.bind (run row19941Orientation.signs 14 0xb47575b4b7a475b3b74343b774b575b4745175ba74bab7a1a5b4a1b4))).map Grid.toRows)
private def box19941_18_gram269_run0 : Option (Grid 12) := box19941_18_gram269_run0Rows.map Grid.ofRows
private theorem box19941_18_gram269_run0_eq : (box19941_18_gram268_left.bind (run row19941Orientation.signs 14 0xb47575b4b7a475b3b74343b774b575b4745175ba74bab7a1a5b4a1b4)) = box19941_18_gram269_run0 := by decide +kernel

private theorem box19941_18_gram269_run : box19941_18_gram268_left.bind (run row19941Orientation.signs 14 0xb47575b4b7a475b3b74343b774b575b4745175ba74bab7a1a5b4a1b4) = box19941_18_gram269_run0 :=
  box19941_18_gram269_run0_eq

def box19941_18_gram269 : Tree 12 := .close 14 0xb47575b4b7a475b3b74343b774b575b4745175ba74bab7a1a5b4a1b4
private theorem box19941_18_gram269_checked : box19941_18_gram269.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram268_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram269_run (by decide +kernel)

private def box19941_18_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram268_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_18_gram270_run0 : Option (Grid 12) := box19941_18_gram270_run0Rows.map Grid.ofRows
private theorem box19941_18_gram270_run0_eq : (box19941_18_gram268_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_18_gram270_run0 := by decide +kernel

private theorem box19941_18_gram270_run : box19941_18_gram268_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_18_gram270_run0 :=
  box19941_18_gram270_run0_eq

def box19941_18_gram270 : Tree 12 := .close 1 0xb084
private theorem box19941_18_gram270_checked : box19941_18_gram270.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram268_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram270_run (by decide +kernel)

def box19941_18_gram268 : Tree 12 := .split 0 0x0 4 11 (184300009580316) box19941_18_gram269 box19941_18_gram270
private theorem box19941_18_gram268_checked : box19941_18_gram268.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram267_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram268_run box19941_18_gram268_left_eq box19941_18_gram268_right_eq box19941_18_gram269_checked box19941_18_gram270_checked

private def box19941_18_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram267_right.bind (run row19941Orientation.signs 3 0x52b3b253b231))).map Grid.toRows)
private def box19941_18_gram271_run0 : Option (Grid 12) := box19941_18_gram271_run0Rows.map Grid.ofRows
private theorem box19941_18_gram271_run0_eq : (box19941_18_gram267_right.bind (run row19941Orientation.signs 3 0x52b3b253b231)) = box19941_18_gram271_run0 := by decide +kernel

private theorem box19941_18_gram271_run : box19941_18_gram267_right.bind (run row19941Orientation.signs 3 0x52b3b253b231) = box19941_18_gram271_run0 :=
  box19941_18_gram271_run0_eq

def box19941_18_gram271 : Tree 12 := .close 3 0x52b3b253b231
private theorem box19941_18_gram271_checked : box19941_18_gram271.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram267_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram271_run (by decide +kernel)

def box19941_18_gram267 : Tree 12 := .split 2 0xb1a454b1 3 11 (-92309950884087) box19941_18_gram268 box19941_18_gram271
private theorem box19941_18_gram267_checked : box19941_18_gram267.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram257_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram267_run box19941_18_gram267_left_eq box19941_18_gram267_right_eq box19941_18_gram268_checked box19941_18_gram271_checked

def box19941_18_gram257 : Tree 12 := .split 0 0x0 4 11 (161302494906259) box19941_18_gram258 box19941_18_gram267
private theorem box19941_18_gram257_checked : box19941_18_gram257.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram256_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram257_run box19941_18_gram257_left_eq box19941_18_gram257_right_eq box19941_18_gram258_checked box19941_18_gram267_checked

private def box19941_18_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram256_right.bind (run row19941Orientation.signs 2 0xb253b231))).map Grid.toRows)
private def box19941_18_gram272_run0 : Option (Grid 12) := box19941_18_gram272_run0Rows.map Grid.ofRows
private theorem box19941_18_gram272_run0_eq : (box19941_18_gram256_right.bind (run row19941Orientation.signs 2 0xb253b231)) = box19941_18_gram272_run0 := by decide +kernel

private theorem box19941_18_gram272_run : box19941_18_gram256_right.bind (run row19941Orientation.signs 2 0xb253b231) = box19941_18_gram272_run0 :=
  box19941_18_gram272_run0_eq

def box19941_18_gram272 : Tree 12 := .close 2 0xb253b231
private theorem box19941_18_gram272_checked : box19941_18_gram272.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram256_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram272_run (by decide +kernel)

def box19941_18_gram256 : Tree 12 := .split 0 0x0 3 11 (-69312436210029) box19941_18_gram257 box19941_18_gram272
private theorem box19941_18_gram256_checked : box19941_18_gram256.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram255_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram256_run box19941_18_gram256_left_eq box19941_18_gram256_right_eq box19941_18_gram257_checked box19941_18_gram272_checked

private def box19941_18_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram255_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_18_gram273_run0 : Option (Grid 12) := box19941_18_gram273_run0Rows.map Grid.ofRows
private theorem box19941_18_gram273_run0_eq : (box19941_18_gram255_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_18_gram273_run0 := by decide +kernel

private theorem box19941_18_gram273_run : box19941_18_gram255_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_18_gram273_run0 :=
  box19941_18_gram273_run0_eq

private def box19941_18_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram273_run0 0 0 3 11 (-69312436210029) false).map Grid.toRows)
private def box19941_18_gram273_left : Option (Grid 12) := box19941_18_gram273_leftRows.map Grid.ofRows
private theorem box19941_18_gram273_left_eq : splitChild? row19941Orientation.signs box19941_18_gram273_run0 0 0 3 11 (-69312436210029) false = box19941_18_gram273_left := by decide +kernel

private def box19941_18_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram273_run0 0 0 3 11 (-69312436210029) true).map Grid.toRows)
private def box19941_18_gram273_right : Option (Grid 12) := box19941_18_gram273_rightRows.map Grid.ofRows
private theorem box19941_18_gram273_right_eq : splitChild? row19941Orientation.signs box19941_18_gram273_run0 0 0 3 11 (-69312436210029) true = box19941_18_gram273_right := by decide +kernel

private theorem box19941_18_gram274_run : box19941_18_gram273_left.bind (run row19941Orientation.signs 0 0x0) = box19941_18_gram273_left :=
  run_from_zero row19941Orientation.signs 0 box19941_18_gram273_left

private def box19941_18_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram273_left 0 0 4 11 (161302494906259) false).map Grid.toRows)
private def box19941_18_gram274_left : Option (Grid 12) := box19941_18_gram274_leftRows.map Grid.ofRows
private theorem box19941_18_gram274_left_eq : splitChild? row19941Orientation.signs box19941_18_gram273_left 0 0 4 11 (161302494906259) false = box19941_18_gram274_left := by decide +kernel

private def box19941_18_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram273_left 0 0 4 11 (161302494906259) true).map Grid.toRows)
private def box19941_18_gram274_right : Option (Grid 12) := box19941_18_gram274_rightRows.map Grid.ofRows
private theorem box19941_18_gram274_right_eq : splitChild? row19941Orientation.signs box19941_18_gram273_left 0 0 4 11 (161302494906259) true = box19941_18_gram274_right := by decide +kernel

private theorem box19941_18_gram275_run : box19941_18_gram274_left.bind (run row19941Orientation.signs 0 0x0) = box19941_18_gram274_left :=
  run_from_zero row19941Orientation.signs 0 box19941_18_gram274_left

private def box19941_18_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram274_left 0 0 1 11 (92309950884086) false).map Grid.toRows)
private def box19941_18_gram275_left : Option (Grid 12) := box19941_18_gram275_leftRows.map Grid.ofRows
private theorem box19941_18_gram275_left_eq : splitChild? row19941Orientation.signs box19941_18_gram274_left 0 0 1 11 (92309950884086) false = box19941_18_gram275_left := by decide +kernel

private def box19941_18_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram274_left 0 0 1 11 (92309950884086) true).map Grid.toRows)
private def box19941_18_gram275_right : Option (Grid 12) := box19941_18_gram275_rightRows.map Grid.ofRows
private theorem box19941_18_gram275_right_eq : splitChild? row19941Orientation.signs box19941_18_gram274_left 0 0 1 11 (92309950884086) true = box19941_18_gram275_right := by decide +kernel

private def box19941_18_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram275_left.bind (run row19941Orientation.signs 2 0xa1b4b251))).map Grid.toRows)
private def box19941_18_gram276_run0 : Option (Grid 12) := box19941_18_gram276_run0Rows.map Grid.ofRows
private theorem box19941_18_gram276_run0_eq : (box19941_18_gram275_left.bind (run row19941Orientation.signs 2 0xa1b4b251)) = box19941_18_gram276_run0 := by decide +kernel

private theorem box19941_18_gram276_run : box19941_18_gram275_left.bind (run row19941Orientation.signs 2 0xa1b4b251) = box19941_18_gram276_run0 :=
  box19941_18_gram276_run0_eq

private def box19941_18_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram276_run0 0 0 3 11 (-92309950884087) false).map Grid.toRows)
private def box19941_18_gram276_left : Option (Grid 12) := box19941_18_gram276_leftRows.map Grid.ofRows
private theorem box19941_18_gram276_left_eq : splitChild? row19941Orientation.signs box19941_18_gram276_run0 0 0 3 11 (-92309950884087) false = box19941_18_gram276_left := by decide +kernel

private def box19941_18_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram276_run0 0 0 3 11 (-92309950884087) true).map Grid.toRows)
private def box19941_18_gram276_right : Option (Grid 12) := box19941_18_gram276_rightRows.map Grid.ofRows
private theorem box19941_18_gram276_right_eq : splitChild? row19941Orientation.signs box19941_18_gram276_run0 0 0 3 11 (-92309950884087) true = box19941_18_gram276_right := by decide +kernel

private def box19941_18_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram276_left.bind (run row19941Orientation.signs 6 0xb7a474b1b7a1b74174bab731))).map Grid.toRows)
private def box19941_18_gram277_run0 : Option (Grid 12) := box19941_18_gram277_run0Rows.map Grid.ofRows
private theorem box19941_18_gram277_run0_eq : (box19941_18_gram276_left.bind (run row19941Orientation.signs 6 0xb7a474b1b7a1b74174bab731)) = box19941_18_gram277_run0 := by decide +kernel

private theorem box19941_18_gram277_run : box19941_18_gram276_left.bind (run row19941Orientation.signs 6 0xb7a474b1b7a1b74174bab731) = box19941_18_gram277_run0 :=
  box19941_18_gram277_run0_eq

def box19941_18_gram277 : Tree 12 := .close 6 0xb7a474b1b7a1b74174bab731
private theorem box19941_18_gram277_checked : box19941_18_gram277.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram276_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram277_run (by decide +kernel)

private def box19941_18_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram276_right.bind (run row19941Orientation.signs 4 0x21b3b25353b1b231))).map Grid.toRows)
private def box19941_18_gram278_run0 : Option (Grid 12) := box19941_18_gram278_run0Rows.map Grid.ofRows
private theorem box19941_18_gram278_run0_eq : (box19941_18_gram276_right.bind (run row19941Orientation.signs 4 0x21b3b25353b1b231)) = box19941_18_gram278_run0 := by decide +kernel

private theorem box19941_18_gram278_run : box19941_18_gram276_right.bind (run row19941Orientation.signs 4 0x21b3b25353b1b231) = box19941_18_gram278_run0 :=
  box19941_18_gram278_run0_eq

def box19941_18_gram278 : Tree 12 := .close 4 0x21b3b25353b1b231
private theorem box19941_18_gram278_checked : box19941_18_gram278.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram276_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram278_run (by decide +kernel)

def box19941_18_gram276 : Tree 12 := .split 2 0xa1b4b251 3 11 (-92309950884087) box19941_18_gram277 box19941_18_gram278
private theorem box19941_18_gram276_checked : box19941_18_gram276.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram275_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram276_run box19941_18_gram276_left_eq box19941_18_gram276_right_eq box19941_18_gram277_checked box19941_18_gram278_checked

private def box19941_18_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram275_right.bind (run row19941Orientation.signs 21 0xb471b74174ba71baa1b7b4a7a1b4b7a4b74174bab4a7b7a4b74174ba71bab74174bab74174baa1b4b731))).map Grid.toRows)
private def box19941_18_gram279_run0 : Option (Grid 12) := box19941_18_gram279_run0Rows.map Grid.ofRows
private theorem box19941_18_gram279_run0_eq : (box19941_18_gram275_right.bind (run row19941Orientation.signs 21 0xb471b74174ba71baa1b7b4a7a1b4b7a4b74174bab4a7b7a4b74174ba71bab74174bab74174baa1b4b731)) = box19941_18_gram279_run0 := by decide +kernel

private theorem box19941_18_gram279_run : box19941_18_gram275_right.bind (run row19941Orientation.signs 21 0xb471b74174ba71baa1b7b4a7a1b4b7a4b74174bab4a7b7a4b74174ba71bab74174bab74174baa1b4b731) = box19941_18_gram279_run0 :=
  box19941_18_gram279_run0_eq

def box19941_18_gram279 : Tree 12 := .close 21 0xb471b74174ba71baa1b7b4a7a1b4b7a4b74174bab4a7b7a4b74174ba71bab74174bab74174baa1b4b731
private theorem box19941_18_gram279_checked : box19941_18_gram279.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram275_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram279_run (by decide +kernel)

def box19941_18_gram275 : Tree 12 := .split 0 0x0 1 11 (92309950884086) box19941_18_gram276 box19941_18_gram279
private theorem box19941_18_gram275_checked : box19941_18_gram275.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram274_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram275_run box19941_18_gram275_left_eq box19941_18_gram275_right_eq box19941_18_gram276_checked box19941_18_gram279_checked

private theorem box19941_18_gram280_run : box19941_18_gram274_right.bind (run row19941Orientation.signs 0 0x0) = box19941_18_gram274_right :=
  run_from_zero row19941Orientation.signs 0 box19941_18_gram274_right

private def box19941_18_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram274_right 0 0 1 11 (92309950884086) false).map Grid.toRows)
private def box19941_18_gram280_left : Option (Grid 12) := box19941_18_gram280_leftRows.map Grid.ofRows
private theorem box19941_18_gram280_left_eq : splitChild? row19941Orientation.signs box19941_18_gram274_right 0 0 1 11 (92309950884086) false = box19941_18_gram280_left := by decide +kernel

private def box19941_18_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram274_right 0 0 1 11 (92309950884086) true).map Grid.toRows)
private def box19941_18_gram280_right : Option (Grid 12) := box19941_18_gram280_rightRows.map Grid.ofRows
private theorem box19941_18_gram280_right_eq : splitChild? row19941Orientation.signs box19941_18_gram274_right 0 0 1 11 (92309950884086) true = box19941_18_gram280_right := by decide +kernel

private def box19941_18_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram280_left.bind (run row19941Orientation.signs 5 0x84b0a1b491b4b251b051))).map Grid.toRows)
private def box19941_18_gram281_run0 : Option (Grid 12) := box19941_18_gram281_run0Rows.map Grid.ofRows
private theorem box19941_18_gram281_run0_eq : (box19941_18_gram280_left.bind (run row19941Orientation.signs 5 0x84b0a1b491b4b251b051)) = box19941_18_gram281_run0 := by decide +kernel

private theorem box19941_18_gram281_run : box19941_18_gram280_left.bind (run row19941Orientation.signs 5 0x84b0a1b491b4b251b051) = box19941_18_gram281_run0 :=
  box19941_18_gram281_run0_eq

private def box19941_18_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram281_run0 0 0 3 11 (-92309950884087) false).map Grid.toRows)
private def box19941_18_gram281_left : Option (Grid 12) := box19941_18_gram281_leftRows.map Grid.ofRows
private theorem box19941_18_gram281_left_eq : splitChild? row19941Orientation.signs box19941_18_gram281_run0 0 0 3 11 (-92309950884087) false = box19941_18_gram281_left := by decide +kernel

private def box19941_18_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram281_run0 0 0 3 11 (-92309950884087) true).map Grid.toRows)
private def box19941_18_gram281_right : Option (Grid 12) := box19941_18_gram281_rightRows.map Grid.ofRows
private theorem box19941_18_gram281_right_eq : splitChild? row19941Orientation.signs box19941_18_gram281_run0 0 0 3 11 (-92309950884087) true = box19941_18_gram281_right := by decide +kernel

private def box19941_18_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram281_left.bind (run row19941Orientation.signs 24 0xb974b7a1b741974174ba71bab783874074bab7a4708487b3b78384b0874074bab7a47084b073708174ba87b381b3b731))).map Grid.toRows)
private def box19941_18_gram282_run0 : Option (Grid 12) := box19941_18_gram282_run0Rows.map Grid.ofRows
private theorem box19941_18_gram282_run0_eq : (box19941_18_gram281_left.bind (run row19941Orientation.signs 24 0xb974b7a1b741974174ba71bab783874074bab7a4708487b3b78384b0874074bab7a47084b073708174ba87b381b3b731)) = box19941_18_gram282_run0 := by decide +kernel

private theorem box19941_18_gram282_run : box19941_18_gram281_left.bind (run row19941Orientation.signs 24 0xb974b7a1b741974174ba71bab783874074bab7a4708487b3b78384b0874074bab7a47084b073708174ba87b381b3b731) = box19941_18_gram282_run0 :=
  box19941_18_gram282_run0_eq

def box19941_18_gram282 : Tree 12 := .close 24 0xb974b7a1b741974174ba71bab783874074bab7a4708487b3b78384b0874074bab7a47084b073708174ba87b381b3b731
private theorem box19941_18_gram282_checked : box19941_18_gram282.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram281_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram282_run (by decide +kernel)

private def box19941_18_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram281_right.bind (run row19941Orientation.signs 4 0x21b3b25353b1b231))).map Grid.toRows)
private def box19941_18_gram283_run0 : Option (Grid 12) := box19941_18_gram283_run0Rows.map Grid.ofRows
private theorem box19941_18_gram283_run0_eq : (box19941_18_gram281_right.bind (run row19941Orientation.signs 4 0x21b3b25353b1b231)) = box19941_18_gram283_run0 := by decide +kernel

private theorem box19941_18_gram283_run : box19941_18_gram281_right.bind (run row19941Orientation.signs 4 0x21b3b25353b1b231) = box19941_18_gram283_run0 :=
  box19941_18_gram283_run0_eq

def box19941_18_gram283 : Tree 12 := .close 4 0x21b3b25353b1b231
private theorem box19941_18_gram283_checked : box19941_18_gram283.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram281_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram283_run (by decide +kernel)

def box19941_18_gram281 : Tree 12 := .split 5 0x84b0a1b491b4b251b051 3 11 (-92309950884087) box19941_18_gram282 box19941_18_gram283
private theorem box19941_18_gram281_checked : box19941_18_gram281.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram280_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram281_run box19941_18_gram281_left_eq box19941_18_gram281_right_eq box19941_18_gram282_checked box19941_18_gram283_checked

private def box19941_18_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram280_right.bind (run row19941Orientation.signs 11 0x4051b94154b1b480405154b1b480405154b1b251b051))).map Grid.toRows)
private def box19941_18_gram284_run0 : Option (Grid 12) := box19941_18_gram284_run0Rows.map Grid.ofRows
private theorem box19941_18_gram284_run0_eq : (box19941_18_gram280_right.bind (run row19941Orientation.signs 11 0x4051b94154b1b480405154b1b480405154b1b251b051)) = box19941_18_gram284_run0 := by decide +kernel

private theorem box19941_18_gram284_run : box19941_18_gram280_right.bind (run row19941Orientation.signs 11 0x4051b94154b1b480405154b1b480405154b1b251b051) = box19941_18_gram284_run0 :=
  box19941_18_gram284_run0_eq

private def box19941_18_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram284_run0 0 0 3 11 (-92309950884087) false).map Grid.toRows)
private def box19941_18_gram284_left : Option (Grid 12) := box19941_18_gram284_leftRows.map Grid.ofRows
private theorem box19941_18_gram284_left_eq : splitChild? row19941Orientation.signs box19941_18_gram284_run0 0 0 3 11 (-92309950884087) false = box19941_18_gram284_left := by decide +kernel

private def box19941_18_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram284_run0 0 0 3 11 (-92309950884087) true).map Grid.toRows)
private def box19941_18_gram284_right : Option (Grid 12) := box19941_18_gram284_rightRows.map Grid.ofRows
private theorem box19941_18_gram284_right_eq : splitChild? row19941Orientation.signs box19941_18_gram284_run0 0 0 3 11 (-92309950884087) true = box19941_18_gram284_right := by decide +kernel

private def box19941_18_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram284_left.bind (run row19941Orientation.signs 8 0xb974b7a1b741974174baa1b491b4b731))).map Grid.toRows)
private def box19941_18_gram285_run0 : Option (Grid 12) := box19941_18_gram285_run0Rows.map Grid.ofRows
private theorem box19941_18_gram285_run0_eq : (box19941_18_gram284_left.bind (run row19941Orientation.signs 8 0xb974b7a1b741974174baa1b491b4b731)) = box19941_18_gram285_run0 := by decide +kernel

private theorem box19941_18_gram285_run : box19941_18_gram284_left.bind (run row19941Orientation.signs 8 0xb974b7a1b741974174baa1b491b4b731) = box19941_18_gram285_run0 :=
  box19941_18_gram285_run0_eq

def box19941_18_gram285 : Tree 12 := .close 8 0xb974b7a1b741974174baa1b491b4b731
private theorem box19941_18_gram285_checked : box19941_18_gram285.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram284_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram285_run (by decide +kernel)

private def box19941_18_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram284_right.bind (run row19941Orientation.signs 32 0xb97393b29372b73272b172a1a271b2517251974175412130321074ba71baa27621b5a1b491b4b7a4b97492b372b3a653b253725393b2936253626532a5b1b7417541a321b48021306320321074ba21b5a1b4b98492b3b253536260526532a2b14051b941b721502184b0b48021306320321093b8a2b521b5a1b491b472b3b083b25354b1b480))).map Grid.toRows)
private def box19941_18_gram286_run0 : Option (Grid 12) := box19941_18_gram286_run0Rows.map Grid.ofRows
private theorem box19941_18_gram286_run0_eq : (box19941_18_gram284_right.bind (run row19941Orientation.signs 32 0xb97393b29372b73272b172a1a271b2517251974175412130321074ba71baa27621b5a1b491b4b7a4b97492b372b3a653b253725393b2936253626532a5b1b7417541a321b48021306320321074ba21b5a1b4b98492b3b253536260526532a2b14051b941b721502184b0b48021306320321093b8a2b521b5a1b491b472b3b083b25354b1b480)) = box19941_18_gram286_run0 := by decide +kernel

private def box19941_18_gram286_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram286_run0.bind (run row19941Orientation.signs 32 0xb97393b29372b73272b172a1a271b2517251974175412130321074ba71baa27621b5a1b491b4b7a4b97492b372b3a653b253725393b2936253626532a5b1b7417541a321b480))).map Grid.toRows)
private def box19941_18_gram286_run32 : Option (Grid 12) := box19941_18_gram286_run32Rows.map Grid.ofRows
private theorem box19941_18_gram286_run32_eq : (box19941_18_gram286_run0.bind (run row19941Orientation.signs 32 0xb97393b29372b73272b172a1a271b2517251974175412130321074ba71baa27621b5a1b491b4b7a4b97492b372b3a653b253725393b2936253626532a5b1b7417541a321b480)) = box19941_18_gram286_run32 := by decide +kernel

private def box19941_18_gram286_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram286_run32.bind (run row19941Orientation.signs 3 0xb97393b29372))).map Grid.toRows)
private def box19941_18_gram286_run64 : Option (Grid 12) := box19941_18_gram286_run64Rows.map Grid.ofRows
private theorem box19941_18_gram286_run64_eq : (box19941_18_gram286_run32.bind (run row19941Orientation.signs 3 0xb97393b29372)) = box19941_18_gram286_run64 := by decide +kernel

private theorem box19941_18_gram286_run : box19941_18_gram284_right.bind (run row19941Orientation.signs 67 0xb97393b29372b73272b172a1a271b2517251974175412130321074ba71baa27621b5a1b491b4b7a4b97492b372b3a653b253725393b2936253626532a5b1b7417541a321b48021306320321074ba21b5a1b4b98492b3b253536260526532a2b14051b941b721502184b0b48021306320321093b8a2b521b5a1b491b472b3b083b25354b1b480) = box19941_18_gram286_run64 :=
  run_from_eq row19941Orientation.signs 32 35 0xb97393b29372b73272b172a1a271b2517251974175412130321074ba71baa27621b5a1b491b4b7a4b97492b372b3a653b253725393b2936253626532a5b1b7417541a321b48021306320321074ba21b5a1b4b98492b3b253536260526532a2b14051b941b721502184b0b48021306320321093b8a2b521b5a1b491b472b3b083b25354b1b480 box19941_18_gram286_run0_eq (run_from_eq row19941Orientation.signs 32 3 0xb97393b29372b73272b172a1a271b2517251974175412130321074ba71baa27621b5a1b491b4b7a4b97492b372b3a653b253725393b2936253626532a5b1b7417541a321b480 box19941_18_gram286_run32_eq (box19941_18_gram286_run64_eq))

def box19941_18_gram286 : Tree 12 := .close 67 0xb97393b29372b73272b172a1a271b2517251974175412130321074ba71baa27621b5a1b491b4b7a4b97492b372b3a653b253725393b2936253626532a5b1b7417541a321b48021306320321074ba21b5a1b4b98492b3b253536260526532a2b14051b941b721502184b0b48021306320321093b8a2b521b5a1b491b472b3b083b25354b1b480
private theorem box19941_18_gram286_checked : box19941_18_gram286.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram284_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram286_run (by decide +kernel)

def box19941_18_gram284 : Tree 12 := .split 11 0x4051b94154b1b480405154b1b480405154b1b251b051 3 11 (-92309950884087) box19941_18_gram285 box19941_18_gram286
private theorem box19941_18_gram284_checked : box19941_18_gram284.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram280_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram284_run box19941_18_gram284_left_eq box19941_18_gram284_right_eq box19941_18_gram285_checked box19941_18_gram286_checked

def box19941_18_gram280 : Tree 12 := .split 0 0x0 1 11 (92309950884086) box19941_18_gram281 box19941_18_gram284
private theorem box19941_18_gram280_checked : box19941_18_gram280.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram274_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram280_run box19941_18_gram280_left_eq box19941_18_gram280_right_eq box19941_18_gram281_checked box19941_18_gram284_checked

def box19941_18_gram274 : Tree 12 := .split 0 0x0 4 11 (161302494906259) box19941_18_gram275 box19941_18_gram280
private theorem box19941_18_gram274_checked : box19941_18_gram274.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram273_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram274_run box19941_18_gram274_left_eq box19941_18_gram274_right_eq box19941_18_gram275_checked box19941_18_gram280_checked

private def box19941_18_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram273_right.bind (run row19941Orientation.signs 7 0xb3212130b120321021b3b083b253))).map Grid.toRows)
private def box19941_18_gram287_run0 : Option (Grid 12) := box19941_18_gram287_run0Rows.map Grid.ofRows
private theorem box19941_18_gram287_run0_eq : (box19941_18_gram273_right.bind (run row19941Orientation.signs 7 0xb3212130b120321021b3b083b253)) = box19941_18_gram287_run0 := by decide +kernel

private theorem box19941_18_gram287_run : box19941_18_gram273_right.bind (run row19941Orientation.signs 7 0xb3212130b120321021b3b083b253) = box19941_18_gram287_run0 :=
  box19941_18_gram287_run0_eq

def box19941_18_gram287 : Tree 12 := .close 7 0xb3212130b120321021b3b083b253
private theorem box19941_18_gram287_checked : box19941_18_gram287.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram273_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram287_run (by decide +kernel)

def box19941_18_gram273 : Tree 12 := .split 1 0xb051 3 11 (-69312436210029) box19941_18_gram274 box19941_18_gram287
private theorem box19941_18_gram273_checked : box19941_18_gram273.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram255_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram273_run box19941_18_gram273_left_eq box19941_18_gram273_right_eq box19941_18_gram274_checked box19941_18_gram287_checked

def box19941_18_gram255 : Tree 12 := .split 0 0x0 1 11 (69312436210029) box19941_18_gram256 box19941_18_gram273
theorem box19941_18_gram255_checked : box19941_18_gram255.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram165_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram255_run box19941_18_gram255_left_eq box19941_18_gram255_right_eq box19941_18_gram256_checked box19941_18_gram273_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
