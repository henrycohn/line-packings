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
private def box27034_1_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram181_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_1_gram182_run0 : Option (Grid 12) := box27034_1_gram182_run0Rows.map Grid.ofRows
private theorem box27034_1_gram182_run0_eq : (box27034_1_gram181_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_1_gram182_run0 := by decide +kernel

private theorem box27034_1_gram182_run : box27034_1_gram181_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_1_gram182_run0 :=
  box27034_1_gram182_run0_eq

private def box27034_1_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram182_run0 0 0 0 11 (61158944150461) false).map Grid.toRows)
private def box27034_1_gram182_left : Option (Grid 12) := box27034_1_gram182_leftRows.map Grid.ofRows
private theorem box27034_1_gram182_left_eq : splitChild? row27034Orientation.signs box27034_1_gram182_run0 0 0 0 11 (61158944150461) false = box27034_1_gram182_left := by decide +kernel

private def box27034_1_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram182_run0 0 0 0 11 (61158944150461) true).map Grid.toRows)
private def box27034_1_gram182_right : Option (Grid 12) := box27034_1_gram182_rightRows.map Grid.ofRows
private theorem box27034_1_gram182_right_eq : splitChild? row27034Orientation.signs box27034_1_gram182_run0 0 0 0 11 (61158944150461) true = box27034_1_gram182_right := by decide +kernel

private theorem box27034_1_gram183_run : box27034_1_gram182_left.bind (run row27034Orientation.signs 0 0x0) = box27034_1_gram182_left :=
  run_from_zero row27034Orientation.signs 0 box27034_1_gram182_left

private def box27034_1_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram182_left 0 0 0 6 (157065249771694) false).map Grid.toRows)
private def box27034_1_gram183_left : Option (Grid 12) := box27034_1_gram183_leftRows.map Grid.ofRows
private theorem box27034_1_gram183_left_eq : splitChild? row27034Orientation.signs box27034_1_gram182_left 0 0 0 6 (157065249771694) false = box27034_1_gram183_left := by decide +kernel

private def box27034_1_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram182_left 0 0 0 6 (157065249771694) true).map Grid.toRows)
private def box27034_1_gram183_right : Option (Grid 12) := box27034_1_gram183_rightRows.map Grid.ofRows
private theorem box27034_1_gram183_right_eq : splitChild? row27034Orientation.signs box27034_1_gram182_left 0 0 0 6 (157065249771694) true = box27034_1_gram183_right := by decide +kernel

private def box27034_1_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram183_left.bind (run row27034Orientation.signs 2 0x90626140))).map Grid.toRows)
private def box27034_1_gram184_run0 : Option (Grid 12) := box27034_1_gram184_run0Rows.map Grid.ofRows
private theorem box27034_1_gram184_run0_eq : (box27034_1_gram183_left.bind (run row27034Orientation.signs 2 0x90626140)) = box27034_1_gram184_run0 := by decide +kernel

private theorem box27034_1_gram184_run : box27034_1_gram183_left.bind (run row27034Orientation.signs 2 0x90626140) = box27034_1_gram184_run0 :=
  box27034_1_gram184_run0_eq

private def box27034_1_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram184_run0 0 0 4 6 (-157065249771695) false).map Grid.toRows)
private def box27034_1_gram184_left : Option (Grid 12) := box27034_1_gram184_leftRows.map Grid.ofRows
private theorem box27034_1_gram184_left_eq : splitChild? row27034Orientation.signs box27034_1_gram184_run0 0 0 4 6 (-157065249771695) false = box27034_1_gram184_left := by decide +kernel

private def box27034_1_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram184_run0 0 0 4 6 (-157065249771695) true).map Grid.toRows)
private def box27034_1_gram184_right : Option (Grid 12) := box27034_1_gram184_rightRows.map Grid.ofRows
private theorem box27034_1_gram184_right_eq : splitChild? row27034Orientation.signs box27034_1_gram184_run0 0 0 4 6 (-157065249771695) true = box27034_1_gram184_right := by decide +kernel

private def box27034_1_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram184_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_1_gram185_run0 : Option (Grid 12) := box27034_1_gram185_run0Rows.map Grid.ofRows
private theorem box27034_1_gram185_run0_eq : (box27034_1_gram184_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_1_gram185_run0 := by decide +kernel

private theorem box27034_1_gram185_run : box27034_1_gram184_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_1_gram185_run0 :=
  box27034_1_gram185_run0_eq

private def box27034_1_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram185_run0 0 0 0 11 (37264309016808) false).map Grid.toRows)
private def box27034_1_gram185_left : Option (Grid 12) := box27034_1_gram185_leftRows.map Grid.ofRows
private theorem box27034_1_gram185_left_eq : splitChild? row27034Orientation.signs box27034_1_gram185_run0 0 0 0 11 (37264309016808) false = box27034_1_gram185_left := by decide +kernel

private def box27034_1_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram185_run0 0 0 0 11 (37264309016808) true).map Grid.toRows)
private def box27034_1_gram185_right : Option (Grid 12) := box27034_1_gram185_rightRows.map Grid.ofRows
private theorem box27034_1_gram185_right_eq : splitChild? row27034Orientation.signs box27034_1_gram185_run0 0 0 0 11 (37264309016808) true = box27034_1_gram185_right := by decide +kernel

private def box27034_1_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram185_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_1_gram186_run0 : Option (Grid 12) := box27034_1_gram186_run0Rows.map Grid.ofRows
private theorem box27034_1_gram186_run0_eq : (box27034_1_gram185_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_1_gram186_run0 := by decide +kernel

private theorem box27034_1_gram186_run : box27034_1_gram185_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_1_gram186_run0 :=
  box27034_1_gram186_run0_eq

private def box27034_1_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram186_run0 0 0 0 6 (133334497181351) false).map Grid.toRows)
private def box27034_1_gram186_left : Option (Grid 12) := box27034_1_gram186_leftRows.map Grid.ofRows
private theorem box27034_1_gram186_left_eq : splitChild? row27034Orientation.signs box27034_1_gram186_run0 0 0 0 6 (133334497181351) false = box27034_1_gram186_left := by decide +kernel

private def box27034_1_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram186_run0 0 0 0 6 (133334497181351) true).map Grid.toRows)
private def box27034_1_gram186_right : Option (Grid 12) := box27034_1_gram186_rightRows.map Grid.ofRows
private theorem box27034_1_gram186_right_eq : splitChild? row27034Orientation.signs box27034_1_gram186_run0 0 0 0 6 (133334497181351) true = box27034_1_gram186_right := by decide +kernel

private def box27034_1_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram186_left.bind (run row27034Orientation.signs 3 0x90b69062b260))).map Grid.toRows)
private def box27034_1_gram187_run0 : Option (Grid 12) := box27034_1_gram187_run0Rows.map Grid.ofRows
private theorem box27034_1_gram187_run0_eq : (box27034_1_gram186_left.bind (run row27034Orientation.signs 3 0x90b69062b260)) = box27034_1_gram187_run0 := by decide +kernel

private theorem box27034_1_gram187_run : box27034_1_gram186_left.bind (run row27034Orientation.signs 3 0x90b69062b260) = box27034_1_gram187_run0 :=
  box27034_1_gram187_run0_eq

private def box27034_1_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram187_run0 0 0 4 6 (-180796002362037) false).map Grid.toRows)
private def box27034_1_gram187_left : Option (Grid 12) := box27034_1_gram187_leftRows.map Grid.ofRows
private theorem box27034_1_gram187_left_eq : splitChild? row27034Orientation.signs box27034_1_gram187_run0 0 0 4 6 (-180796002362037) false = box27034_1_gram187_left := by decide +kernel

private def box27034_1_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram187_run0 0 0 4 6 (-180796002362037) true).map Grid.toRows)
private def box27034_1_gram187_right : Option (Grid 12) := box27034_1_gram187_rightRows.map Grid.ofRows
private theorem box27034_1_gram187_right_eq : splitChild? row27034Orientation.signs box27034_1_gram187_run0 0 0 4 6 (-180796002362037) true = box27034_1_gram187_right := by decide +kernel

private def box27034_1_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram187_left.bind (run row27034Orientation.signs 6 0x6240429692b6b96442b0b460))).map Grid.toRows)
private def box27034_1_gram188_run0 : Option (Grid 12) := box27034_1_gram188_run0Rows.map Grid.ofRows
private theorem box27034_1_gram188_run0_eq : (box27034_1_gram187_left.bind (run row27034Orientation.signs 6 0x6240429692b6b96442b0b460)) = box27034_1_gram188_run0 := by decide +kernel

private theorem box27034_1_gram188_run : box27034_1_gram187_left.bind (run row27034Orientation.signs 6 0x6240429692b6b96442b0b460) = box27034_1_gram188_run0 :=
  box27034_1_gram188_run0_eq

def box27034_1_gram188 : Tree 12 := .close 6 0x6240429692b6b96442b0b460
private theorem box27034_1_gram188_checked : box27034_1_gram188.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram187_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram188_run (by decide +kernel)

private def box27034_1_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram187_right.bind (run row27034Orientation.signs 5 0xb92092b690b4b964b460))).map Grid.toRows)
private def box27034_1_gram189_run0 : Option (Grid 12) := box27034_1_gram189_run0Rows.map Grid.ofRows
private theorem box27034_1_gram189_run0_eq : (box27034_1_gram187_right.bind (run row27034Orientation.signs 5 0xb92092b690b4b964b460)) = box27034_1_gram189_run0 := by decide +kernel

private theorem box27034_1_gram189_run : box27034_1_gram187_right.bind (run row27034Orientation.signs 5 0xb92092b690b4b964b460) = box27034_1_gram189_run0 :=
  box27034_1_gram189_run0_eq

def box27034_1_gram189 : Tree 12 := .close 5 0xb92092b690b4b964b460
private theorem box27034_1_gram189_checked : box27034_1_gram189.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram187_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram189_run (by decide +kernel)

def box27034_1_gram187 : Tree 12 := .split 3 0x90b69062b260 4 6 (-180796002362037) box27034_1_gram188 box27034_1_gram189
private theorem box27034_1_gram187_checked : box27034_1_gram187.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram186_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram187_run box27034_1_gram187_left_eq box27034_1_gram187_right_eq box27034_1_gram188_checked box27034_1_gram189_checked

private def box27034_1_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram186_right.bind (run row27034Orientation.signs 4 0x9364b460b2606340))).map Grid.toRows)
private def box27034_1_gram190_run0 : Option (Grid 12) := box27034_1_gram190_run0Rows.map Grid.ofRows
private theorem box27034_1_gram190_run0_eq : (box27034_1_gram186_right.bind (run row27034Orientation.signs 4 0x9364b460b2606340)) = box27034_1_gram190_run0 := by decide +kernel

private theorem box27034_1_gram190_run : box27034_1_gram186_right.bind (run row27034Orientation.signs 4 0x9364b460b2606340) = box27034_1_gram190_run0 :=
  box27034_1_gram190_run0_eq

private def box27034_1_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram190_run0 0 0 4 6 (-180796002362037) false).map Grid.toRows)
private def box27034_1_gram190_left : Option (Grid 12) := box27034_1_gram190_leftRows.map Grid.ofRows
private theorem box27034_1_gram190_left_eq : splitChild? row27034Orientation.signs box27034_1_gram190_run0 0 0 4 6 (-180796002362037) false = box27034_1_gram190_left := by decide +kernel

private def box27034_1_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram190_run0 0 0 4 6 (-180796002362037) true).map Grid.toRows)
private def box27034_1_gram190_right : Option (Grid 12) := box27034_1_gram190_rightRows.map Grid.ofRows
private theorem box27034_1_gram190_right_eq : splitChild? row27034Orientation.signs box27034_1_gram190_run0 0 0 4 6 (-180796002362037) true = box27034_1_gram190_right := by decide +kernel

private def box27034_1_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram190_left.bind (run row27034Orientation.signs 5 0xb094906292b6b964b460))).map Grid.toRows)
private def box27034_1_gram191_run0 : Option (Grid 12) := box27034_1_gram191_run0Rows.map Grid.ofRows
private theorem box27034_1_gram191_run0_eq : (box27034_1_gram190_left.bind (run row27034Orientation.signs 5 0xb094906292b6b964b460)) = box27034_1_gram191_run0 := by decide +kernel

private theorem box27034_1_gram191_run : box27034_1_gram190_left.bind (run row27034Orientation.signs 5 0xb094906292b6b964b460) = box27034_1_gram191_run0 :=
  box27034_1_gram191_run0_eq

def box27034_1_gram191 : Tree 12 := .close 5 0xb094906292b6b964b460
private theorem box27034_1_gram191_checked : box27034_1_gram191.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram190_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram191_run (by decide +kernel)

private def box27034_1_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram190_right.bind (run row27034Orientation.signs 7 0x9064906292b092b690b4b9649063))).map Grid.toRows)
private def box27034_1_gram192_run0 : Option (Grid 12) := box27034_1_gram192_run0Rows.map Grid.ofRows
private theorem box27034_1_gram192_run0_eq : (box27034_1_gram190_right.bind (run row27034Orientation.signs 7 0x9064906292b092b690b4b9649063)) = box27034_1_gram192_run0 := by decide +kernel

private theorem box27034_1_gram192_run : box27034_1_gram190_right.bind (run row27034Orientation.signs 7 0x9064906292b092b690b4b9649063) = box27034_1_gram192_run0 :=
  box27034_1_gram192_run0_eq

def box27034_1_gram192 : Tree 12 := .close 7 0x9064906292b092b690b4b9649063
private theorem box27034_1_gram192_checked : box27034_1_gram192.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram190_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram192_run (by decide +kernel)

def box27034_1_gram190 : Tree 12 := .split 4 0x9364b460b2606340 4 6 (-180796002362037) box27034_1_gram191 box27034_1_gram192
private theorem box27034_1_gram190_checked : box27034_1_gram190.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram186_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram190_run box27034_1_gram190_left_eq box27034_1_gram190_right_eq box27034_1_gram191_checked box27034_1_gram192_checked

def box27034_1_gram186 : Tree 12 := .split 1 0xb410 0 6 (133334497181351) box27034_1_gram187 box27034_1_gram190
private theorem box27034_1_gram186_checked : box27034_1_gram186.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram185_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram186_run box27034_1_gram186_left_eq box27034_1_gram186_right_eq box27034_1_gram187_checked box27034_1_gram190_checked

private def box27034_1_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram185_right.bind (run row27034Orientation.signs 3 0xb310b140b410))).map Grid.toRows)
private def box27034_1_gram193_run0 : Option (Grid 12) := box27034_1_gram193_run0Rows.map Grid.ofRows
private theorem box27034_1_gram193_run0_eq : (box27034_1_gram185_right.bind (run row27034Orientation.signs 3 0xb310b140b410)) = box27034_1_gram193_run0 := by decide +kernel

private theorem box27034_1_gram193_run : box27034_1_gram185_right.bind (run row27034Orientation.signs 3 0xb310b140b410) = box27034_1_gram193_run0 :=
  box27034_1_gram193_run0_eq

private def box27034_1_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram193_run0 0 0 0 6 (133334497181351) false).map Grid.toRows)
private def box27034_1_gram193_left : Option (Grid 12) := box27034_1_gram193_leftRows.map Grid.ofRows
private theorem box27034_1_gram193_left_eq : splitChild? row27034Orientation.signs box27034_1_gram193_run0 0 0 0 6 (133334497181351) false = box27034_1_gram193_left := by decide +kernel

private def box27034_1_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram193_run0 0 0 0 6 (133334497181351) true).map Grid.toRows)
private def box27034_1_gram193_right : Option (Grid 12) := box27034_1_gram193_rightRows.map Grid.ofRows
private theorem box27034_1_gram193_right_eq : splitChild? row27034Orientation.signs box27034_1_gram193_run0 0 0 0 6 (133334497181351) true = box27034_1_gram193_right := by decide +kernel

private def box27034_1_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram193_left.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_1_gram194_run0 : Option (Grid 12) := box27034_1_gram194_run0Rows.map Grid.ofRows
private theorem box27034_1_gram194_run0_eq : (box27034_1_gram193_left.bind (run row27034Orientation.signs 1 0xb260)) = box27034_1_gram194_run0 := by decide +kernel

private theorem box27034_1_gram194_run : box27034_1_gram193_left.bind (run row27034Orientation.signs 1 0xb260) = box27034_1_gram194_run0 :=
  box27034_1_gram194_run0_eq

private def box27034_1_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram194_run0 0 0 4 6 (-180796002362037) false).map Grid.toRows)
private def box27034_1_gram194_left : Option (Grid 12) := box27034_1_gram194_leftRows.map Grid.ofRows
private theorem box27034_1_gram194_left_eq : splitChild? row27034Orientation.signs box27034_1_gram194_run0 0 0 4 6 (-180796002362037) false = box27034_1_gram194_left := by decide +kernel

private def box27034_1_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram194_run0 0 0 4 6 (-180796002362037) true).map Grid.toRows)
private def box27034_1_gram194_right : Option (Grid 12) := box27034_1_gram194_rightRows.map Grid.ofRows
private theorem box27034_1_gram194_right_eq : splitChild? row27034Orientation.signs box27034_1_gram194_run0 0 0 4 6 (-180796002362037) true = box27034_1_gram194_right := by decide +kernel

private def box27034_1_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram194_left.bind (run row27034Orientation.signs 9 0x9064906292b090b4b96490b6b496b964b460))).map Grid.toRows)
private def box27034_1_gram195_run0 : Option (Grid 12) := box27034_1_gram195_run0Rows.map Grid.ofRows
private theorem box27034_1_gram195_run0_eq : (box27034_1_gram194_left.bind (run row27034Orientation.signs 9 0x9064906292b090b4b96490b6b496b964b460)) = box27034_1_gram195_run0 := by decide +kernel

private theorem box27034_1_gram195_run : box27034_1_gram194_left.bind (run row27034Orientation.signs 9 0x9064906292b090b4b96490b6b496b964b460) = box27034_1_gram195_run0 :=
  box27034_1_gram195_run0_eq

def box27034_1_gram195 : Tree 12 := .close 9 0x9064906292b090b4b96490b6b496b964b460
private theorem box27034_1_gram195_checked : box27034_1_gram195.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram194_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram195_run (by decide +kernel)

private def box27034_1_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram194_right.bind (run row27034Orientation.signs 5 0x20b6b294b96442b0b460))).map Grid.toRows)
private def box27034_1_gram196_run0 : Option (Grid 12) := box27034_1_gram196_run0Rows.map Grid.ofRows
private theorem box27034_1_gram196_run0_eq : (box27034_1_gram194_right.bind (run row27034Orientation.signs 5 0x20b6b294b96442b0b460)) = box27034_1_gram196_run0 := by decide +kernel

private theorem box27034_1_gram196_run : box27034_1_gram194_right.bind (run row27034Orientation.signs 5 0x20b6b294b96442b0b460) = box27034_1_gram196_run0 :=
  box27034_1_gram196_run0_eq

def box27034_1_gram196 : Tree 12 := .close 5 0x20b6b294b96442b0b460
private theorem box27034_1_gram196_checked : box27034_1_gram196.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram194_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram196_run (by decide +kernel)

def box27034_1_gram194 : Tree 12 := .split 1 0xb260 4 6 (-180796002362037) box27034_1_gram195 box27034_1_gram196
private theorem box27034_1_gram194_checked : box27034_1_gram194.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram193_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram194_run box27034_1_gram194_left_eq box27034_1_gram194_right_eq box27034_1_gram195_checked box27034_1_gram196_checked

private def box27034_1_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram193_right.bind (run row27034Orientation.signs 6 0x906292b6b9639364b2606340))).map Grid.toRows)
private def box27034_1_gram197_run0 : Option (Grid 12) := box27034_1_gram197_run0Rows.map Grid.ofRows
private theorem box27034_1_gram197_run0_eq : (box27034_1_gram193_right.bind (run row27034Orientation.signs 6 0x906292b6b9639364b2606340)) = box27034_1_gram197_run0 := by decide +kernel

private theorem box27034_1_gram197_run : box27034_1_gram193_right.bind (run row27034Orientation.signs 6 0x906292b6b9639364b2606340) = box27034_1_gram197_run0 :=
  box27034_1_gram197_run0_eq

private def box27034_1_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram197_run0 0 0 4 6 (-180796002362037) false).map Grid.toRows)
private def box27034_1_gram197_left : Option (Grid 12) := box27034_1_gram197_leftRows.map Grid.ofRows
private theorem box27034_1_gram197_left_eq : splitChild? row27034Orientation.signs box27034_1_gram197_run0 0 0 4 6 (-180796002362037) false = box27034_1_gram197_left := by decide +kernel

private def box27034_1_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram197_run0 0 0 4 6 (-180796002362037) true).map Grid.toRows)
private def box27034_1_gram197_right : Option (Grid 12) := box27034_1_gram197_rightRows.map Grid.ofRows
private theorem box27034_1_gram197_right_eq : splitChild? row27034Orientation.signs box27034_1_gram197_run0 0 0 4 6 (-180796002362037) true = box27034_1_gram197_right := by decide +kernel

private def box27034_1_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram197_left.bind (run row27034Orientation.signs 14 0x32b0b340b2403240b4204296423192b0321090b64296b96421b0b460))).map Grid.toRows)
private def box27034_1_gram198_run0 : Option (Grid 12) := box27034_1_gram198_run0Rows.map Grid.ofRows
private theorem box27034_1_gram198_run0_eq : (box27034_1_gram197_left.bind (run row27034Orientation.signs 14 0x32b0b340b2403240b4204296423192b0321090b64296b96421b0b460)) = box27034_1_gram198_run0 := by decide +kernel

private theorem box27034_1_gram198_run : box27034_1_gram197_left.bind (run row27034Orientation.signs 14 0x32b0b340b2403240b4204296423192b0321090b64296b96421b0b460) = box27034_1_gram198_run0 :=
  box27034_1_gram198_run0_eq

def box27034_1_gram198 : Tree 12 := .close 14 0x32b0b340b2403240b4204296423192b0321090b64296b96421b0b460
private theorem box27034_1_gram198_checked : box27034_1_gram198.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram197_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram198_run (by decide +kernel)

private def box27034_1_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram197_right.bind (run row27034Orientation.signs 6 0x429692b090b6b96442b0b460))).map Grid.toRows)
private def box27034_1_gram199_run0 : Option (Grid 12) := box27034_1_gram199_run0Rows.map Grid.ofRows
private theorem box27034_1_gram199_run0_eq : (box27034_1_gram197_right.bind (run row27034Orientation.signs 6 0x429692b090b6b96442b0b460)) = box27034_1_gram199_run0 := by decide +kernel

private theorem box27034_1_gram199_run : box27034_1_gram197_right.bind (run row27034Orientation.signs 6 0x429692b090b6b96442b0b460) = box27034_1_gram199_run0 :=
  box27034_1_gram199_run0_eq

def box27034_1_gram199 : Tree 12 := .close 6 0x429692b090b6b96442b0b460
private theorem box27034_1_gram199_checked : box27034_1_gram199.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram197_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram199_run (by decide +kernel)

def box27034_1_gram197 : Tree 12 := .split 6 0x906292b6b9639364b2606340 4 6 (-180796002362037) box27034_1_gram198 box27034_1_gram199
private theorem box27034_1_gram197_checked : box27034_1_gram197.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram193_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram197_run box27034_1_gram197_left_eq box27034_1_gram197_right_eq box27034_1_gram198_checked box27034_1_gram199_checked

def box27034_1_gram193 : Tree 12 := .split 3 0xb310b140b410 0 6 (133334497181351) box27034_1_gram194 box27034_1_gram197
private theorem box27034_1_gram193_checked : box27034_1_gram193.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram185_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram193_run box27034_1_gram193_left_eq box27034_1_gram193_right_eq box27034_1_gram194_checked box27034_1_gram197_checked

def box27034_1_gram185 : Tree 12 := .split 2 0xb4966394 0 11 (37264309016808) box27034_1_gram186 box27034_1_gram193
private theorem box27034_1_gram185_checked : box27034_1_gram185.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram184_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram185_run box27034_1_gram185_left_eq box27034_1_gram185_right_eq box27034_1_gram186_checked box27034_1_gram193_checked

private theorem box27034_1_gram200_run : box27034_1_gram184_right.bind (run row27034Orientation.signs 0 0x0) = box27034_1_gram184_right :=
  run_from_zero row27034Orientation.signs 0 box27034_1_gram184_right

private def box27034_1_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram184_right 0 0 0 11 (37264309016808) false).map Grid.toRows)
private def box27034_1_gram200_left : Option (Grid 12) := box27034_1_gram200_leftRows.map Grid.ofRows
private theorem box27034_1_gram200_left_eq : splitChild? row27034Orientation.signs box27034_1_gram184_right 0 0 0 11 (37264309016808) false = box27034_1_gram200_left := by decide +kernel

private def box27034_1_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram184_right 0 0 0 11 (37264309016808) true).map Grid.toRows)
private def box27034_1_gram200_right : Option (Grid 12) := box27034_1_gram200_rightRows.map Grid.ofRows
private theorem box27034_1_gram200_right_eq : splitChild? row27034Orientation.signs box27034_1_gram184_right 0 0 0 11 (37264309016808) true = box27034_1_gram200_right := by decide +kernel

private def box27034_1_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram200_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_1_gram201_run0 : Option (Grid 12) := box27034_1_gram201_run0Rows.map Grid.ofRows
private theorem box27034_1_gram201_run0_eq : (box27034_1_gram200_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_1_gram201_run0 := by decide +kernel

private theorem box27034_1_gram201_run : box27034_1_gram200_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_1_gram201_run0 :=
  box27034_1_gram201_run0_eq

private def box27034_1_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram201_run0 0 0 0 6 (133334497181351) false).map Grid.toRows)
private def box27034_1_gram201_left : Option (Grid 12) := box27034_1_gram201_leftRows.map Grid.ofRows
private theorem box27034_1_gram201_left_eq : splitChild? row27034Orientation.signs box27034_1_gram201_run0 0 0 0 6 (133334497181351) false = box27034_1_gram201_left := by decide +kernel

private def box27034_1_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram201_run0 0 0 0 6 (133334497181351) true).map Grid.toRows)
private def box27034_1_gram201_right : Option (Grid 12) := box27034_1_gram201_rightRows.map Grid.ofRows
private theorem box27034_1_gram201_right_eq : splitChild? row27034Orientation.signs box27034_1_gram201_run0 0 0 0 6 (133334497181351) true = box27034_1_gram201_right := by decide +kernel

private def box27034_1_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram201_left.bind (run row27034Orientation.signs 9 0xb094b96490b6b496b964b94242b0b460b260))).map Grid.toRows)
private def box27034_1_gram202_run0 : Option (Grid 12) := box27034_1_gram202_run0Rows.map Grid.ofRows
private theorem box27034_1_gram202_run0_eq : (box27034_1_gram201_left.bind (run row27034Orientation.signs 9 0xb094b96490b6b496b964b94242b0b460b260)) = box27034_1_gram202_run0 := by decide +kernel

private theorem box27034_1_gram202_run : box27034_1_gram201_left.bind (run row27034Orientation.signs 9 0xb094b96490b6b496b964b94242b0b460b260) = box27034_1_gram202_run0 :=
  box27034_1_gram202_run0_eq

def box27034_1_gram202 : Tree 12 := .close 9 0xb094b96490b6b496b964b94242b0b460b260
private theorem box27034_1_gram202_checked : box27034_1_gram202.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram201_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram202_run (by decide +kernel)

private def box27034_1_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram201_right.bind (run row27034Orientation.signs 13 0x429692b3b9639364b34063403240631042b0b460b26061406120))).map Grid.toRows)
private def box27034_1_gram203_run0 : Option (Grid 12) := box27034_1_gram203_run0Rows.map Grid.ofRows
private theorem box27034_1_gram203_run0_eq : (box27034_1_gram201_right.bind (run row27034Orientation.signs 13 0x429692b3b9639364b34063403240631042b0b460b26061406120)) = box27034_1_gram203_run0 := by decide +kernel

private theorem box27034_1_gram203_run : box27034_1_gram201_right.bind (run row27034Orientation.signs 13 0x429692b3b9639364b34063403240631042b0b460b26061406120) = box27034_1_gram203_run0 :=
  box27034_1_gram203_run0_eq

def box27034_1_gram203 : Tree 12 := .close 13 0x429692b3b9639364b34063403240631042b0b460b26061406120
private theorem box27034_1_gram203_checked : box27034_1_gram203.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram201_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram203_run (by decide +kernel)

def box27034_1_gram201 : Tree 12 := .split 1 0xb410 0 6 (133334497181351) box27034_1_gram202 box27034_1_gram203
private theorem box27034_1_gram201_checked : box27034_1_gram201.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram200_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram201_run box27034_1_gram201_left_eq box27034_1_gram201_right_eq box27034_1_gram202_checked box27034_1_gram203_checked

private def box27034_1_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram200_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_1_gram204_run0 : Option (Grid 12) := box27034_1_gram204_run0Rows.map Grid.ofRows
private theorem box27034_1_gram204_run0_eq : (box27034_1_gram200_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_1_gram204_run0 := by decide +kernel

private theorem box27034_1_gram204_run : box27034_1_gram200_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_1_gram204_run0 :=
  box27034_1_gram204_run0_eq

private def box27034_1_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram204_run0 0 0 0 6 (133334497181351) false).map Grid.toRows)
private def box27034_1_gram204_left : Option (Grid 12) := box27034_1_gram204_leftRows.map Grid.ofRows
private theorem box27034_1_gram204_left_eq : splitChild? row27034Orientation.signs box27034_1_gram204_run0 0 0 0 6 (133334497181351) false = box27034_1_gram204_left := by decide +kernel

private def box27034_1_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram204_run0 0 0 0 6 (133334497181351) true).map Grid.toRows)
private def box27034_1_gram204_right : Option (Grid 12) := box27034_1_gram204_rightRows.map Grid.ofRows
private theorem box27034_1_gram204_right_eq : splitChild? row27034Orientation.signs box27034_1_gram204_run0 0 0 0 6 (133334497181351) true = box27034_1_gram204_right := by decide +kernel

private def box27034_1_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram204_left.bind (run row27034Orientation.signs 16 0x926492b364b0b940b340324090b6b496b9649364b94242b0b460b26063406310))).map Grid.toRows)
private def box27034_1_gram205_run0 : Option (Grid 12) := box27034_1_gram205_run0Rows.map Grid.ofRows
private theorem box27034_1_gram205_run0_eq : (box27034_1_gram204_left.bind (run row27034Orientation.signs 16 0x926492b364b0b940b340324090b6b496b9649364b94242b0b460b26063406310)) = box27034_1_gram205_run0 := by decide +kernel

private theorem box27034_1_gram205_run : box27034_1_gram204_left.bind (run row27034Orientation.signs 16 0x926492b364b0b940b340324090b6b496b9649364b94242b0b460b26063406310) = box27034_1_gram205_run0 :=
  box27034_1_gram205_run0_eq

def box27034_1_gram205 : Tree 12 := .close 16 0x926492b364b0b940b340324090b6b496b9649364b94242b0b460b26063406310
private theorem box27034_1_gram205_checked : box27034_1_gram205.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram204_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram205_run (by decide +kernel)

private def box27034_1_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram204_right.bind (run row27034Orientation.signs 14 0x429692b33240936442b0b4606340b410b3106310b260b16061406120))).map Grid.toRows)
private def box27034_1_gram206_run0 : Option (Grid 12) := box27034_1_gram206_run0Rows.map Grid.ofRows
private theorem box27034_1_gram206_run0_eq : (box27034_1_gram204_right.bind (run row27034Orientation.signs 14 0x429692b33240936442b0b4606340b410b3106310b260b16061406120)) = box27034_1_gram206_run0 := by decide +kernel

private theorem box27034_1_gram206_run : box27034_1_gram204_right.bind (run row27034Orientation.signs 14 0x429692b33240936442b0b4606340b410b3106310b260b16061406120) = box27034_1_gram206_run0 :=
  box27034_1_gram206_run0_eq

def box27034_1_gram206 : Tree 12 := .close 14 0x429692b33240936442b0b4606340b410b3106310b260b16061406120
private theorem box27034_1_gram206_checked : box27034_1_gram206.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram204_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram206_run (by decide +kernel)

def box27034_1_gram204 : Tree 12 := .split 1 0xb410 0 6 (133334497181351) box27034_1_gram205 box27034_1_gram206
private theorem box27034_1_gram204_checked : box27034_1_gram204.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram200_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram204_run box27034_1_gram204_left_eq box27034_1_gram204_right_eq box27034_1_gram205_checked box27034_1_gram206_checked

def box27034_1_gram200 : Tree 12 := .split 0 0x0 0 11 (37264309016808) box27034_1_gram201 box27034_1_gram204
private theorem box27034_1_gram200_checked : box27034_1_gram200.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram184_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram200_run box27034_1_gram200_left_eq box27034_1_gram200_right_eq box27034_1_gram201_checked box27034_1_gram204_checked

def box27034_1_gram184 : Tree 12 := .split 2 0x90626140 4 6 (-157065249771695) box27034_1_gram185 box27034_1_gram200
private theorem box27034_1_gram184_checked : box27034_1_gram184.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram183_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram184_run box27034_1_gram184_left_eq box27034_1_gram184_right_eq box27034_1_gram185_checked box27034_1_gram200_checked

private def box27034_1_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram183_right.bind (run row27034Orientation.signs 3 0xb140b4606120))).map Grid.toRows)
private def box27034_1_gram207_run0 : Option (Grid 12) := box27034_1_gram207_run0Rows.map Grid.ofRows
private theorem box27034_1_gram207_run0_eq : (box27034_1_gram183_right.bind (run row27034Orientation.signs 3 0xb140b4606120)) = box27034_1_gram207_run0 := by decide +kernel

private theorem box27034_1_gram207_run : box27034_1_gram183_right.bind (run row27034Orientation.signs 3 0xb140b4606120) = box27034_1_gram207_run0 :=
  box27034_1_gram207_run0_eq

private def box27034_1_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram207_run0 0 0 4 6 (-157065249771695) false).map Grid.toRows)
private def box27034_1_gram207_left : Option (Grid 12) := box27034_1_gram207_leftRows.map Grid.ofRows
private theorem box27034_1_gram207_left_eq : splitChild? row27034Orientation.signs box27034_1_gram207_run0 0 0 4 6 (-157065249771695) false = box27034_1_gram207_left := by decide +kernel

private def box27034_1_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram207_run0 0 0 4 6 (-157065249771695) true).map Grid.toRows)
private def box27034_1_gram207_right : Option (Grid 12) := box27034_1_gram207_rightRows.map Grid.ofRows
private theorem box27034_1_gram207_right_eq : splitChild? row27034Orientation.signs box27034_1_gram207_run0 0 0 4 6 (-157065249771695) true = box27034_1_gram207_right := by decide +kernel

private def box27034_1_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram207_left.bind (run row27034Orientation.signs 11 0x60b2b062b261216060b2b261b1406394b46021606140))).map Grid.toRows)
private def box27034_1_gram208_run0 : Option (Grid 12) := box27034_1_gram208_run0Rows.map Grid.ofRows
private theorem box27034_1_gram208_run0_eq : (box27034_1_gram207_left.bind (run row27034Orientation.signs 11 0x60b2b062b261216060b2b261b1406394b46021606140)) = box27034_1_gram208_run0 := by decide +kernel

private theorem box27034_1_gram208_run : box27034_1_gram207_left.bind (run row27034Orientation.signs 11 0x60b2b062b261216060b2b261b1406394b46021606140) = box27034_1_gram208_run0 :=
  box27034_1_gram208_run0_eq

private def box27034_1_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram208_run0 0 0 4 6 (-180796002362037) false).map Grid.toRows)
private def box27034_1_gram208_left : Option (Grid 12) := box27034_1_gram208_leftRows.map Grid.ofRows
private theorem box27034_1_gram208_left_eq : splitChild? row27034Orientation.signs box27034_1_gram208_run0 0 0 4 6 (-180796002362037) false = box27034_1_gram208_left := by decide +kernel

private def box27034_1_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram208_run0 0 0 4 6 (-180796002362037) true).map Grid.toRows)
private def box27034_1_gram208_right : Option (Grid 12) := box27034_1_gram208_rightRows.map Grid.ofRows
private theorem box27034_1_gram208_right_eq : splitChild? row27034Orientation.signs box27034_1_gram208_run0 0 0 4 6 (-180796002362037) true = box27034_1_gram208_right := by decide +kernel

private def box27034_1_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram208_left.bind (run row27034Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27034_1_gram209_run0 : Option (Grid 12) := box27034_1_gram209_run0Rows.map Grid.ofRows
private theorem box27034_1_gram209_run0_eq : (box27034_1_gram208_left.bind (run row27034Orientation.signs 1 0x6041)) = box27034_1_gram209_run0 := by decide +kernel

private theorem box27034_1_gram209_run : box27034_1_gram208_left.bind (run row27034Orientation.signs 1 0x6041) = box27034_1_gram209_run0 :=
  box27034_1_gram209_run0_eq

def box27034_1_gram209 : Tree 12 := .close 1 0x6041
private theorem box27034_1_gram209_checked : box27034_1_gram209.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram208_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram209_run (by decide +kernel)

private def box27034_1_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram208_right.bind (run row27034Orientation.signs 19 0x324042303210429632969231423121b0b1403210429693649164b26121b0b4606340b1406140))).map Grid.toRows)
private def box27034_1_gram210_run0 : Option (Grid 12) := box27034_1_gram210_run0Rows.map Grid.ofRows
private theorem box27034_1_gram210_run0_eq : (box27034_1_gram208_right.bind (run row27034Orientation.signs 19 0x324042303210429632969231423121b0b1403210429693649164b26121b0b4606340b1406140)) = box27034_1_gram210_run0 := by decide +kernel

private theorem box27034_1_gram210_run : box27034_1_gram208_right.bind (run row27034Orientation.signs 19 0x324042303210429632969231423121b0b1403210429693649164b26121b0b4606340b1406140) = box27034_1_gram210_run0 :=
  box27034_1_gram210_run0_eq

def box27034_1_gram210 : Tree 12 := .close 19 0x324042303210429632969231423121b0b1403210429693649164b26121b0b4606340b1406140
private theorem box27034_1_gram210_checked : box27034_1_gram210.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram208_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram210_run (by decide +kernel)

def box27034_1_gram208 : Tree 12 := .split 11 0x60b2b062b261216060b2b261b1406394b46021606140 4 6 (-180796002362037) box27034_1_gram209 box27034_1_gram210
private theorem box27034_1_gram208_checked : box27034_1_gram208.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram207_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram208_run box27034_1_gram208_left_eq box27034_1_gram208_right_eq box27034_1_gram209_checked box27034_1_gram210_checked

private theorem box27034_1_gram211_run : box27034_1_gram207_right.bind (run row27034Orientation.signs 0 0x0) = box27034_1_gram207_right :=
  run_from_zero row27034Orientation.signs 0 box27034_1_gram207_right

private def box27034_1_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram207_right 0 0 0 6 (180796002362036) false).map Grid.toRows)
private def box27034_1_gram211_left : Option (Grid 12) := box27034_1_gram211_leftRows.map Grid.ofRows
private theorem box27034_1_gram211_left_eq : splitChild? row27034Orientation.signs box27034_1_gram207_right 0 0 0 6 (180796002362036) false = box27034_1_gram211_left := by decide +kernel

private def box27034_1_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram207_right 0 0 0 6 (180796002362036) true).map Grid.toRows)
private def box27034_1_gram211_right : Option (Grid 12) := box27034_1_gram211_rightRows.map Grid.ofRows
private theorem box27034_1_gram211_right_eq : splitChild? row27034Orientation.signs box27034_1_gram207_right 0 0 0 6 (180796002362036) true = box27034_1_gram211_right := by decide +kernel

private def box27034_1_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram211_left.bind (run row27034Orientation.signs 6 0x42b0b2606310421021606140))).map Grid.toRows)
private def box27034_1_gram212_run0 : Option (Grid 12) := box27034_1_gram212_run0Rows.map Grid.ofRows
private theorem box27034_1_gram212_run0_eq : (box27034_1_gram211_left.bind (run row27034Orientation.signs 6 0x42b0b2606310421021606140)) = box27034_1_gram212_run0 := by decide +kernel

private theorem box27034_1_gram212_run : box27034_1_gram211_left.bind (run row27034Orientation.signs 6 0x42b0b2606310421021606140) = box27034_1_gram212_run0 :=
  box27034_1_gram212_run0_eq

private def box27034_1_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram212_run0 0 0 4 6 (-133334497181353) false).map Grid.toRows)
private def box27034_1_gram212_left : Option (Grid 12) := box27034_1_gram212_leftRows.map Grid.ofRows
private theorem box27034_1_gram212_left_eq : splitChild? row27034Orientation.signs box27034_1_gram212_run0 0 0 4 6 (-133334497181353) false = box27034_1_gram212_left := by decide +kernel

private def box27034_1_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram212_run0 0 0 4 6 (-133334497181353) true).map Grid.toRows)
private def box27034_1_gram212_right : Option (Grid 12) := box27034_1_gram212_rightRows.map Grid.ofRows
private theorem box27034_1_gram212_right_eq : splitChild? row27034Orientation.signs box27034_1_gram212_run0 0 0 4 6 (-133334497181353) true = box27034_1_gram212_right := by decide +kernel

private def box27034_1_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram212_left.bind (run row27034Orientation.signs 11 0x62404296923193649143634032106394936442606340))).map Grid.toRows)
private def box27034_1_gram213_run0 : Option (Grid 12) := box27034_1_gram213_run0Rows.map Grid.ofRows
private theorem box27034_1_gram213_run0_eq : (box27034_1_gram212_left.bind (run row27034Orientation.signs 11 0x62404296923193649143634032106394936442606340)) = box27034_1_gram213_run0 := by decide +kernel

private theorem box27034_1_gram213_run : box27034_1_gram212_left.bind (run row27034Orientation.signs 11 0x62404296923193649143634032106394936442606340) = box27034_1_gram213_run0 :=
  box27034_1_gram213_run0_eq

def box27034_1_gram213 : Tree 12 := .close 11 0x62404296923193649143634032106394936442606340
private theorem box27034_1_gram213_checked : box27034_1_gram213.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram212_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram213_run (by decide +kernel)

private def box27034_1_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram212_right.bind (run row27034Orientation.signs 8 0x42969231321093649164426063406140))).map Grid.toRows)
private def box27034_1_gram214_run0 : Option (Grid 12) := box27034_1_gram214_run0Rows.map Grid.ofRows
private theorem box27034_1_gram214_run0_eq : (box27034_1_gram212_right.bind (run row27034Orientation.signs 8 0x42969231321093649164426063406140)) = box27034_1_gram214_run0 := by decide +kernel

private theorem box27034_1_gram214_run : box27034_1_gram212_right.bind (run row27034Orientation.signs 8 0x42969231321093649164426063406140) = box27034_1_gram214_run0 :=
  box27034_1_gram214_run0_eq

def box27034_1_gram214 : Tree 12 := .close 8 0x42969231321093649164426063406140
private theorem box27034_1_gram214_checked : box27034_1_gram214.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram212_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram214_run (by decide +kernel)

def box27034_1_gram212 : Tree 12 := .split 6 0x42b0b2606310421021606140 4 6 (-133334497181353) box27034_1_gram213 box27034_1_gram214
private theorem box27034_1_gram212_checked : box27034_1_gram212.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram211_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram212_run box27034_1_gram212_left_eq box27034_1_gram212_right_eq box27034_1_gram213_checked box27034_1_gram214_checked

private def box27034_1_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram211_right.bind (run row27034Orientation.signs 27 0x6420429692b3b96360b2423132b021b0b260b31063103210936460b2b062b2602160b1406140631060b2b062b261b460216061406120))).map Grid.toRows)
private def box27034_1_gram215_run0 : Option (Grid 12) := box27034_1_gram215_run0Rows.map Grid.ofRows
private theorem box27034_1_gram215_run0_eq : (box27034_1_gram211_right.bind (run row27034Orientation.signs 27 0x6420429692b3b96360b2423132b021b0b260b31063103210936460b2b062b2602160b1406140631060b2b062b261b460216061406120)) = box27034_1_gram215_run0 := by decide +kernel

private theorem box27034_1_gram215_run : box27034_1_gram211_right.bind (run row27034Orientation.signs 27 0x6420429692b3b96360b2423132b021b0b260b31063103210936460b2b062b2602160b1406140631060b2b062b261b460216061406120) = box27034_1_gram215_run0 :=
  box27034_1_gram215_run0_eq

def box27034_1_gram215 : Tree 12 := .close 27 0x6420429692b3b96360b2423132b021b0b260b31063103210936460b2b062b2602160b1406140631060b2b062b261b460216061406120
private theorem box27034_1_gram215_checked : box27034_1_gram215.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram211_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram215_run (by decide +kernel)

def box27034_1_gram211 : Tree 12 := .split 0 0x0 0 6 (180796002362036) box27034_1_gram212 box27034_1_gram215
private theorem box27034_1_gram211_checked : box27034_1_gram211.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram207_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram211_run box27034_1_gram211_left_eq box27034_1_gram211_right_eq box27034_1_gram212_checked box27034_1_gram215_checked

def box27034_1_gram207 : Tree 12 := .split 3 0xb140b4606120 4 6 (-157065249771695) box27034_1_gram208 box27034_1_gram211
private theorem box27034_1_gram207_checked : box27034_1_gram207.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram183_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram207_run box27034_1_gram207_left_eq box27034_1_gram207_right_eq box27034_1_gram208_checked box27034_1_gram211_checked

def box27034_1_gram183 : Tree 12 := .split 0 0x0 0 6 (157065249771694) box27034_1_gram184 box27034_1_gram207
private theorem box27034_1_gram183_checked : box27034_1_gram183.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram182_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram183_run box27034_1_gram183_left_eq box27034_1_gram183_right_eq box27034_1_gram184_checked box27034_1_gram207_checked

private theorem box27034_1_gram216_run : box27034_1_gram182_right.bind (run row27034Orientation.signs 0 0x0) = box27034_1_gram182_right :=
  run_from_zero row27034Orientation.signs 0 box27034_1_gram182_right

private def box27034_1_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram182_right 0 0 0 6 (157065249771694) false).map Grid.toRows)
private def box27034_1_gram216_left : Option (Grid 12) := box27034_1_gram216_leftRows.map Grid.ofRows
private theorem box27034_1_gram216_left_eq : splitChild? row27034Orientation.signs box27034_1_gram182_right 0 0 0 6 (157065249771694) false = box27034_1_gram216_left := by decide +kernel

private def box27034_1_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram182_right 0 0 0 6 (157065249771694) true).map Grid.toRows)
private def box27034_1_gram216_right : Option (Grid 12) := box27034_1_gram216_rightRows.map Grid.ofRows
private theorem box27034_1_gram216_right_eq : splitChild? row27034Orientation.signs box27034_1_gram182_right 0 0 0 6 (157065249771694) true = box27034_1_gram216_right := by decide +kernel

private theorem box27034_1_gram217_run : box27034_1_gram216_left.bind (run row27034Orientation.signs 0 0x0) = box27034_1_gram216_left :=
  run_from_zero row27034Orientation.signs 0 box27034_1_gram216_left

private def box27034_1_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram216_left 0 0 4 6 (-157065249771695) false).map Grid.toRows)
private def box27034_1_gram217_left : Option (Grid 12) := box27034_1_gram217_leftRows.map Grid.ofRows
private theorem box27034_1_gram217_left_eq : splitChild? row27034Orientation.signs box27034_1_gram216_left 0 0 4 6 (-157065249771695) false = box27034_1_gram217_left := by decide +kernel

private def box27034_1_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram216_left 0 0 4 6 (-157065249771695) true).map Grid.toRows)
private def box27034_1_gram217_right : Option (Grid 12) := box27034_1_gram217_rightRows.map Grid.ofRows
private theorem box27034_1_gram217_right_eq : splitChild? row27034Orientation.signs box27034_1_gram216_left 0 0 4 6 (-157065249771695) true = box27034_1_gram217_right := by decide +kernel

private def box27034_1_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram217_left.bind (run row27034Orientation.signs 3 0xb49642966394))).map Grid.toRows)
private def box27034_1_gram218_run0 : Option (Grid 12) := box27034_1_gram218_run0Rows.map Grid.ofRows
private theorem box27034_1_gram218_run0_eq : (box27034_1_gram217_left.bind (run row27034Orientation.signs 3 0xb49642966394)) = box27034_1_gram218_run0 := by decide +kernel

private theorem box27034_1_gram218_run : box27034_1_gram217_left.bind (run row27034Orientation.signs 3 0xb49642966394) = box27034_1_gram218_run0 :=
  box27034_1_gram218_run0_eq

private def box27034_1_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram218_run0 0 0 0 11 (85053579284114) false).map Grid.toRows)
private def box27034_1_gram218_left : Option (Grid 12) := box27034_1_gram218_leftRows.map Grid.ofRows
private theorem box27034_1_gram218_left_eq : splitChild? row27034Orientation.signs box27034_1_gram218_run0 0 0 0 11 (85053579284114) false = box27034_1_gram218_left := by decide +kernel

private def box27034_1_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram218_run0 0 0 0 11 (85053579284114) true).map Grid.toRows)
private def box27034_1_gram218_right : Option (Grid 12) := box27034_1_gram218_rightRows.map Grid.ofRows
private theorem box27034_1_gram218_right_eq : splitChild? row27034Orientation.signs box27034_1_gram218_run0 0 0 0 11 (85053579284114) true = box27034_1_gram218_right := by decide +kernel

private def box27034_1_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram218_left.bind (run row27034Orientation.signs 2 0xb140b310))).map Grid.toRows)
private def box27034_1_gram219_run0 : Option (Grid 12) := box27034_1_gram219_run0Rows.map Grid.ofRows
private theorem box27034_1_gram219_run0_eq : (box27034_1_gram218_left.bind (run row27034Orientation.signs 2 0xb140b310)) = box27034_1_gram219_run0 := by decide +kernel

private theorem box27034_1_gram219_run : box27034_1_gram218_left.bind (run row27034Orientation.signs 2 0xb140b310) = box27034_1_gram219_run0 :=
  box27034_1_gram219_run0_eq

private def box27034_1_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram219_run0 0 0 0 6 (133334497181351) false).map Grid.toRows)
private def box27034_1_gram219_left : Option (Grid 12) := box27034_1_gram219_leftRows.map Grid.ofRows
private theorem box27034_1_gram219_left_eq : splitChild? row27034Orientation.signs box27034_1_gram219_run0 0 0 0 6 (133334497181351) false = box27034_1_gram219_left := by decide +kernel

private def box27034_1_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram219_run0 0 0 0 6 (133334497181351) true).map Grid.toRows)
private def box27034_1_gram219_right : Option (Grid 12) := box27034_1_gram219_rightRows.map Grid.ofRows
private theorem box27034_1_gram219_right_eq : splitChild? row27034Orientation.signs box27034_1_gram219_run0 0 0 0 6 (133334497181351) true = box27034_1_gram219_right := by decide +kernel

private def box27034_1_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram219_left.bind (run row27034Orientation.signs 6 0x42313210936421b0b2606340))).map Grid.toRows)
private def box27034_1_gram220_run0 : Option (Grid 12) := box27034_1_gram220_run0Rows.map Grid.ofRows
private theorem box27034_1_gram220_run0_eq : (box27034_1_gram219_left.bind (run row27034Orientation.signs 6 0x42313210936421b0b2606340)) = box27034_1_gram220_run0 := by decide +kernel

private theorem box27034_1_gram220_run : box27034_1_gram219_left.bind (run row27034Orientation.signs 6 0x42313210936421b0b2606340) = box27034_1_gram220_run0 :=
  box27034_1_gram220_run0_eq

private def box27034_1_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram220_run0 0 0 4 6 (-180796002362037) false).map Grid.toRows)
private def box27034_1_gram220_left : Option (Grid 12) := box27034_1_gram220_leftRows.map Grid.ofRows
private theorem box27034_1_gram220_left_eq : splitChild? row27034Orientation.signs box27034_1_gram220_run0 0 0 4 6 (-180796002362037) false = box27034_1_gram220_left := by decide +kernel

private def box27034_1_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram220_run0 0 0 4 6 (-180796002362037) true).map Grid.toRows)
private def box27034_1_gram220_right : Option (Grid 12) := box27034_1_gram220_rightRows.map Grid.ofRows
private theorem box27034_1_gram220_right_eq : splitChild? row27034Orientation.signs box27034_1_gram220_run0 0 0 4 6 (-180796002362037) true = box27034_1_gram220_right := by decide +kernel

private def box27034_1_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram220_left.bind (run row27034Orientation.signs 22 0x1094906490639143916290629231214032104296936492b3b963914321b0b140b49663949364426063406140))).map Grid.toRows)
private def box27034_1_gram221_run0 : Option (Grid 12) := box27034_1_gram221_run0Rows.map Grid.ofRows
private theorem box27034_1_gram221_run0_eq : (box27034_1_gram220_left.bind (run row27034Orientation.signs 22 0x1094906490639143916290629231214032104296936492b3b963914321b0b140b49663949364426063406140)) = box27034_1_gram221_run0 := by decide +kernel

private theorem box27034_1_gram221_run : box27034_1_gram220_left.bind (run row27034Orientation.signs 22 0x1094906490639143916290629231214032104296936492b3b963914321b0b140b49663949364426063406140) = box27034_1_gram221_run0 :=
  box27034_1_gram221_run0_eq

def box27034_1_gram221 : Tree 12 := .close 22 0x1094906490639143916290629231214032104296936492b3b963914321b0b140b49663949364426063406140
private theorem box27034_1_gram221_checked : box27034_1_gram221.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram220_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram221_run (by decide +kernel)

private def box27034_1_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram220_right.bind (run row27034Orientation.signs 17 0x609490649053904390629541504154b0b460b41092b69364b96350b1b16063406140))).map Grid.toRows)
private def box27034_1_gram222_run0 : Option (Grid 12) := box27034_1_gram222_run0Rows.map Grid.ofRows
private theorem box27034_1_gram222_run0_eq : (box27034_1_gram220_right.bind (run row27034Orientation.signs 17 0x609490649053904390629541504154b0b460b41092b69364b96350b1b16063406140)) = box27034_1_gram222_run0 := by decide +kernel

private theorem box27034_1_gram222_run : box27034_1_gram220_right.bind (run row27034Orientation.signs 17 0x609490649053904390629541504154b0b460b41092b69364b96350b1b16063406140) = box27034_1_gram222_run0 :=
  box27034_1_gram222_run0_eq

def box27034_1_gram222 : Tree 12 := .close 17 0x609490649053904390629541504154b0b460b41092b69364b96350b1b16063406140
private theorem box27034_1_gram222_checked : box27034_1_gram222.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram220_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram222_run (by decide +kernel)

def box27034_1_gram220 : Tree 12 := .split 6 0x42313210936421b0b2606340 4 6 (-180796002362037) box27034_1_gram221 box27034_1_gram222
private theorem box27034_1_gram220_checked : box27034_1_gram220.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram219_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram220_run box27034_1_gram220_left_eq box27034_1_gram220_right_eq box27034_1_gram221_checked box27034_1_gram222_checked

private def box27034_1_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram219_right.bind (run row27034Orientation.signs 9 0x4231b410b310b1203210936421b0b2606340))).map Grid.toRows)
private def box27034_1_gram223_run0 : Option (Grid 12) := box27034_1_gram223_run0Rows.map Grid.ofRows
private theorem box27034_1_gram223_run0_eq : (box27034_1_gram219_right.bind (run row27034Orientation.signs 9 0x4231b410b310b1203210936421b0b2606340)) = box27034_1_gram223_run0 := by decide +kernel

private theorem box27034_1_gram223_run : box27034_1_gram219_right.bind (run row27034Orientation.signs 9 0x4231b410b310b1203210936421b0b2606340) = box27034_1_gram223_run0 :=
  box27034_1_gram223_run0_eq

private def box27034_1_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram223_run0 0 0 4 6 (-180796002362037) false).map Grid.toRows)
private def box27034_1_gram223_left : Option (Grid 12) := box27034_1_gram223_leftRows.map Grid.ofRows
private theorem box27034_1_gram223_left_eq : splitChild? row27034Orientation.signs box27034_1_gram223_run0 0 0 4 6 (-180796002362037) false = box27034_1_gram223_left := by decide +kernel

private def box27034_1_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram223_run0 0 0 4 6 (-180796002362037) true).map Grid.toRows)
private def box27034_1_gram223_right : Option (Grid 12) := box27034_1_gram223_rightRows.map Grid.ofRows
private theorem box27034_1_gram223_right_eq : splitChild? row27034Orientation.signs box27034_1_gram223_run0 0 0 4 6 (-180796002362037) true = box27034_1_gram223_right := by decide +kernel

private def box27034_1_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram223_left.bind (run row27034Orientation.signs 12 0x429692b492b3b963423121b0b140b4964296936492b3b963))).map Grid.toRows)
private def box27034_1_gram224_run0 : Option (Grid 12) := box27034_1_gram224_run0Rows.map Grid.ofRows
private theorem box27034_1_gram224_run0_eq : (box27034_1_gram223_left.bind (run row27034Orientation.signs 12 0x429692b492b3b963423121b0b140b4964296936492b3b963)) = box27034_1_gram224_run0 := by decide +kernel

private theorem box27034_1_gram224_run : box27034_1_gram223_left.bind (run row27034Orientation.signs 12 0x429692b492b3b963423121b0b140b4964296936492b3b963) = box27034_1_gram224_run0 :=
  box27034_1_gram224_run0_eq

def box27034_1_gram224 : Tree 12 := .close 12 0x429692b492b3b963423121b0b140b4964296936492b3b963
private theorem box27034_1_gram224_checked : box27034_1_gram224.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram223_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram224_run (by decide +kernel)

private def box27034_1_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram223_right.bind (run row27034Orientation.signs 5 0x6240429692b3b9636340))).map Grid.toRows)
private def box27034_1_gram225_run0 : Option (Grid 12) := box27034_1_gram225_run0Rows.map Grid.ofRows
private theorem box27034_1_gram225_run0_eq : (box27034_1_gram223_right.bind (run row27034Orientation.signs 5 0x6240429692b3b9636340)) = box27034_1_gram225_run0 := by decide +kernel

private theorem box27034_1_gram225_run : box27034_1_gram223_right.bind (run row27034Orientation.signs 5 0x6240429692b3b9636340) = box27034_1_gram225_run0 :=
  box27034_1_gram225_run0_eq

def box27034_1_gram225 : Tree 12 := .close 5 0x6240429692b3b9636340
private theorem box27034_1_gram225_checked : box27034_1_gram225.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram223_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram225_run (by decide +kernel)

def box27034_1_gram223 : Tree 12 := .split 9 0x4231b410b310b1203210936421b0b2606340 4 6 (-180796002362037) box27034_1_gram224 box27034_1_gram225
private theorem box27034_1_gram223_checked : box27034_1_gram223.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram219_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram223_run box27034_1_gram223_left_eq box27034_1_gram223_right_eq box27034_1_gram224_checked box27034_1_gram225_checked

def box27034_1_gram219 : Tree 12 := .split 2 0xb140b310 0 6 (133334497181351) box27034_1_gram220 box27034_1_gram223
private theorem box27034_1_gram219_checked : box27034_1_gram219.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram218_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram219_run box27034_1_gram219_left_eq box27034_1_gram219_right_eq box27034_1_gram220_checked box27034_1_gram223_checked

private def box27034_1_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram218_right.bind (run row27034Orientation.signs 1 0xb140))).map Grid.toRows)
private def box27034_1_gram226_run0 : Option (Grid 12) := box27034_1_gram226_run0Rows.map Grid.ofRows
private theorem box27034_1_gram226_run0_eq : (box27034_1_gram218_right.bind (run row27034Orientation.signs 1 0xb140)) = box27034_1_gram226_run0 := by decide +kernel

private theorem box27034_1_gram226_run : box27034_1_gram218_right.bind (run row27034Orientation.signs 1 0xb140) = box27034_1_gram226_run0 :=
  box27034_1_gram226_run0_eq

private def box27034_1_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram226_run0 0 0 0 6 (133334497181351) false).map Grid.toRows)
private def box27034_1_gram226_left : Option (Grid 12) := box27034_1_gram226_leftRows.map Grid.ofRows
private theorem box27034_1_gram226_left_eq : splitChild? row27034Orientation.signs box27034_1_gram226_run0 0 0 0 6 (133334497181351) false = box27034_1_gram226_left := by decide +kernel

private def box27034_1_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram226_run0 0 0 0 6 (133334497181351) true).map Grid.toRows)
private def box27034_1_gram226_right : Option (Grid 12) := box27034_1_gram226_rightRows.map Grid.ofRows
private theorem box27034_1_gram226_right_eq : splitChild? row27034Orientation.signs box27034_1_gram226_run0 0 0 0 6 (133334497181351) true = box27034_1_gram226_right := by decide +kernel

private def box27034_1_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram226_left.bind (run row27034Orientation.signs 9 0xb410b3104231b1203210936421b0b2606340))).map Grid.toRows)
private def box27034_1_gram227_run0 : Option (Grid 12) := box27034_1_gram227_run0Rows.map Grid.ofRows
private theorem box27034_1_gram227_run0_eq : (box27034_1_gram226_left.bind (run row27034Orientation.signs 9 0xb410b3104231b1203210936421b0b2606340)) = box27034_1_gram227_run0 := by decide +kernel

private theorem box27034_1_gram227_run : box27034_1_gram226_left.bind (run row27034Orientation.signs 9 0xb410b3104231b1203210936421b0b2606340) = box27034_1_gram227_run0 :=
  box27034_1_gram227_run0_eq

private def box27034_1_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram227_run0 0 0 4 6 (-180796002362037) false).map Grid.toRows)
private def box27034_1_gram227_left : Option (Grid 12) := box27034_1_gram227_leftRows.map Grid.ofRows
private theorem box27034_1_gram227_left_eq : splitChild? row27034Orientation.signs box27034_1_gram227_run0 0 0 4 6 (-180796002362037) false = box27034_1_gram227_left := by decide +kernel

private def box27034_1_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram227_run0 0 0 4 6 (-180796002362037) true).map Grid.toRows)
private def box27034_1_gram227_right : Option (Grid 12) := box27034_1_gram227_rightRows.map Grid.ofRows
private theorem box27034_1_gram227_right_eq : splitChild? row27034Orientation.signs box27034_1_gram227_run0 0 0 4 6 (-180796002362037) true = box27034_1_gram227_right := by decide +kernel

private def box27034_1_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram227_left.bind (run row27034Orientation.signs 12 0x429692b492b3b963b49642966394936492b3b96342606340))).map Grid.toRows)
private def box27034_1_gram228_run0 : Option (Grid 12) := box27034_1_gram228_run0Rows.map Grid.ofRows
private theorem box27034_1_gram228_run0_eq : (box27034_1_gram227_left.bind (run row27034Orientation.signs 12 0x429692b492b3b963b49642966394936492b3b96342606340)) = box27034_1_gram228_run0 := by decide +kernel

private theorem box27034_1_gram228_run : box27034_1_gram227_left.bind (run row27034Orientation.signs 12 0x429692b492b3b963b49642966394936492b3b96342606340) = box27034_1_gram228_run0 :=
  box27034_1_gram228_run0_eq

def box27034_1_gram228 : Tree 12 := .close 12 0x429692b492b3b963b49642966394936492b3b96342606340
private theorem box27034_1_gram228_checked : box27034_1_gram228.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram227_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram228_run (by decide +kernel)

private def box27034_1_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram227_right.bind (run row27034Orientation.signs 6 0x6420429692b3b96342606340))).map Grid.toRows)
private def box27034_1_gram229_run0 : Option (Grid 12) := box27034_1_gram229_run0Rows.map Grid.ofRows
private theorem box27034_1_gram229_run0_eq : (box27034_1_gram227_right.bind (run row27034Orientation.signs 6 0x6420429692b3b96342606340)) = box27034_1_gram229_run0 := by decide +kernel

private theorem box27034_1_gram229_run : box27034_1_gram227_right.bind (run row27034Orientation.signs 6 0x6420429692b3b96342606340) = box27034_1_gram229_run0 :=
  box27034_1_gram229_run0_eq

def box27034_1_gram229 : Tree 12 := .close 6 0x6420429692b3b96342606340
private theorem box27034_1_gram229_checked : box27034_1_gram229.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram227_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram229_run (by decide +kernel)

def box27034_1_gram227 : Tree 12 := .split 9 0xb410b3104231b1203210936421b0b2606340 4 6 (-180796002362037) box27034_1_gram228 box27034_1_gram229
private theorem box27034_1_gram227_checked : box27034_1_gram227.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram226_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram227_run box27034_1_gram227_left_eq box27034_1_gram227_right_eq box27034_1_gram228_checked box27034_1_gram229_checked

private def box27034_1_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram226_right.bind (run row27034Orientation.signs 21 0x43203210429692b4324142312140b420b410429692b3b9634231b3103210936421b0b260b16063406120))).map Grid.toRows)
private def box27034_1_gram230_run0 : Option (Grid 12) := box27034_1_gram230_run0Rows.map Grid.ofRows
private theorem box27034_1_gram230_run0_eq : (box27034_1_gram226_right.bind (run row27034Orientation.signs 21 0x43203210429692b4324142312140b420b410429692b3b9634231b3103210936421b0b260b16063406120)) = box27034_1_gram230_run0 := by decide +kernel

private theorem box27034_1_gram230_run : box27034_1_gram226_right.bind (run row27034Orientation.signs 21 0x43203210429692b4324142312140b420b410429692b3b9634231b3103210936421b0b260b16063406120) = box27034_1_gram230_run0 :=
  box27034_1_gram230_run0_eq

def box27034_1_gram230 : Tree 12 := .close 21 0x43203210429692b4324142312140b420b410429692b3b9634231b3103210936421b0b260b16063406120
private theorem box27034_1_gram230_checked : box27034_1_gram230.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram226_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram230_run (by decide +kernel)

def box27034_1_gram226 : Tree 12 := .split 1 0xb140 0 6 (133334497181351) box27034_1_gram227 box27034_1_gram230
private theorem box27034_1_gram226_checked : box27034_1_gram226.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram218_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram226_run box27034_1_gram226_left_eq box27034_1_gram226_right_eq box27034_1_gram227_checked box27034_1_gram230_checked

def box27034_1_gram218 : Tree 12 := .split 3 0xb49642966394 0 11 (85053579284114) box27034_1_gram219 box27034_1_gram226
private theorem box27034_1_gram218_checked : box27034_1_gram218.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram217_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram218_run box27034_1_gram218_left_eq box27034_1_gram218_right_eq box27034_1_gram219_checked box27034_1_gram226_checked

private theorem box27034_1_gram231_run : box27034_1_gram217_right.bind (run row27034Orientation.signs 0 0x0) = box27034_1_gram217_right :=
  run_from_zero row27034Orientation.signs 0 box27034_1_gram217_right

private def box27034_1_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram217_right 0 0 0 11 (85053579284114) false).map Grid.toRows)
private def box27034_1_gram231_left : Option (Grid 12) := box27034_1_gram231_leftRows.map Grid.ofRows
private theorem box27034_1_gram231_left_eq : splitChild? row27034Orientation.signs box27034_1_gram217_right 0 0 0 11 (85053579284114) false = box27034_1_gram231_left := by decide +kernel

private def box27034_1_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram217_right 0 0 0 11 (85053579284114) true).map Grid.toRows)
private def box27034_1_gram231_right : Option (Grid 12) := box27034_1_gram231_rightRows.map Grid.ofRows
private theorem box27034_1_gram231_right_eq : splitChild? row27034Orientation.signs box27034_1_gram217_right 0 0 0 11 (85053579284114) true = box27034_1_gram231_right := by decide +kernel

private def box27034_1_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram231_left.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_1_gram232_run0 : Option (Grid 12) := box27034_1_gram232_run0Rows.map Grid.ofRows
private theorem box27034_1_gram232_run0_eq : (box27034_1_gram231_left.bind (run row27034Orientation.signs 1 0xb310)) = box27034_1_gram232_run0 := by decide +kernel

private theorem box27034_1_gram232_run : box27034_1_gram231_left.bind (run row27034Orientation.signs 1 0xb310) = box27034_1_gram232_run0 :=
  box27034_1_gram232_run0_eq

private def box27034_1_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram232_run0 0 0 0 6 (133334497181351) false).map Grid.toRows)
private def box27034_1_gram232_left : Option (Grid 12) := box27034_1_gram232_leftRows.map Grid.ofRows
private theorem box27034_1_gram232_left_eq : splitChild? row27034Orientation.signs box27034_1_gram232_run0 0 0 0 6 (133334497181351) false = box27034_1_gram232_left := by decide +kernel

private def box27034_1_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram232_run0 0 0 0 6 (133334497181351) true).map Grid.toRows)
private def box27034_1_gram232_right : Option (Grid 12) := box27034_1_gram232_rightRows.map Grid.ofRows
private theorem box27034_1_gram232_right_eq : splitChild? row27034Orientation.signs box27034_1_gram232_run0 0 0 0 6 (133334497181351) true = box27034_1_gram232_right := by decide +kernel

private def box27034_1_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram232_left.bind (run row27034Orientation.signs 20 0x429692b3b963b942b32142b0b460b1602160b14061409364b463614363406310321021b0b2606140))).map Grid.toRows)
private def box27034_1_gram233_run0 : Option (Grid 12) := box27034_1_gram233_run0Rows.map Grid.ofRows
private theorem box27034_1_gram233_run0_eq : (box27034_1_gram232_left.bind (run row27034Orientation.signs 20 0x429692b3b963b942b32142b0b460b1602160b14061409364b463614363406310321021b0b2606140)) = box27034_1_gram233_run0 := by decide +kernel

private theorem box27034_1_gram233_run : box27034_1_gram232_left.bind (run row27034Orientation.signs 20 0x429692b3b963b942b32142b0b460b1602160b14061409364b463614363406310321021b0b2606140) = box27034_1_gram233_run0 :=
  box27034_1_gram233_run0_eq

def box27034_1_gram233 : Tree 12 := .close 20 0x429692b3b963b942b32142b0b460b1602160b14061409364b463614363406310321021b0b2606140
private theorem box27034_1_gram233_checked : box27034_1_gram233.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram232_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram233_run (by decide +kernel)

private def box27034_1_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram232_right.bind (run row27034Orientation.signs 14 0x429692b3936442b0b460b410b31063103210b260b160216061406120))).map Grid.toRows)
private def box27034_1_gram234_run0 : Option (Grid 12) := box27034_1_gram234_run0Rows.map Grid.ofRows
private theorem box27034_1_gram234_run0_eq : (box27034_1_gram232_right.bind (run row27034Orientation.signs 14 0x429692b3936442b0b460b410b31063103210b260b160216061406120)) = box27034_1_gram234_run0 := by decide +kernel

private theorem box27034_1_gram234_run : box27034_1_gram232_right.bind (run row27034Orientation.signs 14 0x429692b3936442b0b460b410b31063103210b260b160216061406120) = box27034_1_gram234_run0 :=
  box27034_1_gram234_run0_eq

def box27034_1_gram234 : Tree 12 := .close 14 0x429692b3936442b0b460b410b31063103210b260b160216061406120
private theorem box27034_1_gram234_checked : box27034_1_gram234.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram232_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram234_run (by decide +kernel)

def box27034_1_gram232 : Tree 12 := .split 1 0xb310 0 6 (133334497181351) box27034_1_gram233 box27034_1_gram234
private theorem box27034_1_gram232_checked : box27034_1_gram232.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram231_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram232_run box27034_1_gram232_left_eq box27034_1_gram232_right_eq box27034_1_gram233_checked box27034_1_gram234_checked

private theorem box27034_1_gram235_run : box27034_1_gram231_right.bind (run row27034Orientation.signs 0 0x0) = box27034_1_gram231_right :=
  run_from_zero row27034Orientation.signs 0 box27034_1_gram231_right

private def box27034_1_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram231_right 0 0 0 6 (133334497181351) false).map Grid.toRows)
private def box27034_1_gram235_left : Option (Grid 12) := box27034_1_gram235_leftRows.map Grid.ofRows
private theorem box27034_1_gram235_left_eq : splitChild? row27034Orientation.signs box27034_1_gram231_right 0 0 0 6 (133334497181351) false = box27034_1_gram235_left := by decide +kernel

private def box27034_1_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram231_right 0 0 0 6 (133334497181351) true).map Grid.toRows)
private def box27034_1_gram235_right : Option (Grid 12) := box27034_1_gram235_rightRows.map Grid.ofRows
private theorem box27034_1_gram235_right_eq : splitChild? row27034Orientation.signs box27034_1_gram231_right 0 0 0 6 (133334497181351) true = box27034_1_gram235_right := by decide +kernel

private def box27034_1_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram235_left.bind (run row27034Orientation.signs 14 0x429692b3b96342b0b4609364b4636340b3106310321021b0b2606140))).map Grid.toRows)
private def box27034_1_gram236_run0 : Option (Grid 12) := box27034_1_gram236_run0Rows.map Grid.ofRows
private theorem box27034_1_gram236_run0_eq : (box27034_1_gram235_left.bind (run row27034Orientation.signs 14 0x429692b3b96342b0b4609364b4636340b3106310321021b0b2606140)) = box27034_1_gram236_run0 := by decide +kernel

private theorem box27034_1_gram236_run : box27034_1_gram235_left.bind (run row27034Orientation.signs 14 0x429692b3b96342b0b4609364b4636340b3106310321021b0b2606140) = box27034_1_gram236_run0 :=
  box27034_1_gram236_run0_eq

def box27034_1_gram236 : Tree 12 := .close 14 0x429692b3b96342b0b4609364b4636340b3106310321021b0b2606140
private theorem box27034_1_gram236_checked : box27034_1_gram236.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram235_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram236_run (by decide +kernel)

private def box27034_1_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram235_right.bind (run row27034Orientation.signs 18 0x6420429692b3b96342b0b4606340b410b31063103210936421b0b260b160634061406120))).map Grid.toRows)
private def box27034_1_gram237_run0 : Option (Grid 12) := box27034_1_gram237_run0Rows.map Grid.ofRows
private theorem box27034_1_gram237_run0_eq : (box27034_1_gram235_right.bind (run row27034Orientation.signs 18 0x6420429692b3b96342b0b4606340b410b31063103210936421b0b260b160634061406120)) = box27034_1_gram237_run0 := by decide +kernel

private theorem box27034_1_gram237_run : box27034_1_gram235_right.bind (run row27034Orientation.signs 18 0x6420429692b3b96342b0b4606340b410b31063103210936421b0b260b160634061406120) = box27034_1_gram237_run0 :=
  box27034_1_gram237_run0_eq

def box27034_1_gram237 : Tree 12 := .close 18 0x6420429692b3b96342b0b4606340b410b31063103210936421b0b260b160634061406120
private theorem box27034_1_gram237_checked : box27034_1_gram237.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram235_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram237_run (by decide +kernel)

def box27034_1_gram235 : Tree 12 := .split 0 0x0 0 6 (133334497181351) box27034_1_gram236 box27034_1_gram237
private theorem box27034_1_gram235_checked : box27034_1_gram235.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram231_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram235_run box27034_1_gram235_left_eq box27034_1_gram235_right_eq box27034_1_gram236_checked box27034_1_gram237_checked

def box27034_1_gram231 : Tree 12 := .split 0 0x0 0 11 (85053579284114) box27034_1_gram232 box27034_1_gram235
private theorem box27034_1_gram231_checked : box27034_1_gram231.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram217_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram231_run box27034_1_gram231_left_eq box27034_1_gram231_right_eq box27034_1_gram232_checked box27034_1_gram235_checked

def box27034_1_gram217 : Tree 12 := .split 0 0x0 4 6 (-157065249771695) box27034_1_gram218 box27034_1_gram231
private theorem box27034_1_gram217_checked : box27034_1_gram217.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram216_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram217_run box27034_1_gram217_left_eq box27034_1_gram217_right_eq box27034_1_gram218_checked box27034_1_gram231_checked

private def box27034_1_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram216_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_1_gram238_run0 : Option (Grid 12) := box27034_1_gram238_run0Rows.map Grid.ofRows
private theorem box27034_1_gram238_run0_eq : (box27034_1_gram216_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_1_gram238_run0 := by decide +kernel

private theorem box27034_1_gram238_run : box27034_1_gram216_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_1_gram238_run0 :=
  box27034_1_gram238_run0_eq

private def box27034_1_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram238_run0 0 0 4 6 (-157065249771695) false).map Grid.toRows)
private def box27034_1_gram238_left : Option (Grid 12) := box27034_1_gram238_leftRows.map Grid.ofRows
private theorem box27034_1_gram238_left_eq : splitChild? row27034Orientation.signs box27034_1_gram238_run0 0 0 4 6 (-157065249771695) false = box27034_1_gram238_left := by decide +kernel

private def box27034_1_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram238_run0 0 0 4 6 (-157065249771695) true).map Grid.toRows)
private def box27034_1_gram238_right : Option (Grid 12) := box27034_1_gram238_rightRows.map Grid.ofRows
private theorem box27034_1_gram238_right_eq : splitChild? row27034Orientation.signs box27034_1_gram238_run0 0 0 4 6 (-157065249771695) true = box27034_1_gram238_right := by decide +kernel

private def box27034_1_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram238_left.bind (run row27034Orientation.signs 4 0x9364b49663946340))).map Grid.toRows)
private def box27034_1_gram239_run0 : Option (Grid 12) := box27034_1_gram239_run0Rows.map Grid.ofRows
private theorem box27034_1_gram239_run0_eq : (box27034_1_gram238_left.bind (run row27034Orientation.signs 4 0x9364b49663946340)) = box27034_1_gram239_run0 := by decide +kernel

private theorem box27034_1_gram239_run : box27034_1_gram238_left.bind (run row27034Orientation.signs 4 0x9364b49663946340) = box27034_1_gram239_run0 :=
  box27034_1_gram239_run0_eq

private def box27034_1_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram239_run0 0 0 0 11 (85053579284114) false).map Grid.toRows)
private def box27034_1_gram239_left : Option (Grid 12) := box27034_1_gram239_leftRows.map Grid.ofRows
private theorem box27034_1_gram239_left_eq : splitChild? row27034Orientation.signs box27034_1_gram239_run0 0 0 0 11 (85053579284114) false = box27034_1_gram239_left := by decide +kernel

private def box27034_1_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram239_run0 0 0 0 11 (85053579284114) true).map Grid.toRows)
private def box27034_1_gram239_right : Option (Grid 12) := box27034_1_gram239_rightRows.map Grid.ofRows
private theorem box27034_1_gram239_right_eq : splitChild? row27034Orientation.signs box27034_1_gram239_run0 0 0 0 11 (85053579284114) true = box27034_1_gram239_right := by decide +kernel

private def box27034_1_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram239_left.bind (run row27034Orientation.signs 6 0x92b6b96321b0b260b140b310))).map Grid.toRows)
private def box27034_1_gram240_run0 : Option (Grid 12) := box27034_1_gram240_run0Rows.map Grid.ofRows
private theorem box27034_1_gram240_run0_eq : (box27034_1_gram239_left.bind (run row27034Orientation.signs 6 0x92b6b96321b0b260b140b310)) = box27034_1_gram240_run0 := by decide +kernel

private theorem box27034_1_gram240_run : box27034_1_gram239_left.bind (run row27034Orientation.signs 6 0x92b6b96321b0b260b140b310) = box27034_1_gram240_run0 :=
  box27034_1_gram240_run0_eq

private def box27034_1_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram240_run0 0 0 0 6 (180796002362036) false).map Grid.toRows)
private def box27034_1_gram240_left : Option (Grid 12) := box27034_1_gram240_leftRows.map Grid.ofRows
private theorem box27034_1_gram240_left_eq : splitChild? row27034Orientation.signs box27034_1_gram240_run0 0 0 0 6 (180796002362036) false = box27034_1_gram240_left := by decide +kernel

private def box27034_1_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram240_run0 0 0 0 6 (180796002362036) true).map Grid.toRows)
private def box27034_1_gram240_right : Option (Grid 12) := box27034_1_gram240_rightRows.map Grid.ofRows
private theorem box27034_1_gram240_right_eq : splitChild? row27034Orientation.signs box27034_1_gram240_run0 0 0 0 6 (180796002362036) true = box27034_1_gram240_right := by decide +kernel

private def box27034_1_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram240_left.bind (run row27034Orientation.signs 17 0x3240321042963241423192b021b0b140b420429692b3b96390639062b26063103210))).map Grid.toRows)
private def box27034_1_gram241_run0 : Option (Grid 12) := box27034_1_gram241_run0Rows.map Grid.ofRows
private theorem box27034_1_gram241_run0_eq : (box27034_1_gram240_left.bind (run row27034Orientation.signs 17 0x3240321042963241423192b021b0b140b420429692b3b96390639062b26063103210)) = box27034_1_gram241_run0 := by decide +kernel

private theorem box27034_1_gram241_run : box27034_1_gram240_left.bind (run row27034Orientation.signs 17 0x3240321042963241423192b021b0b140b420429692b3b96390639062b26063103210) = box27034_1_gram241_run0 :=
  box27034_1_gram241_run0_eq

def box27034_1_gram241 : Tree 12 := .close 17 0x3240321042963241423192b021b0b140b420429692b3b96390639062b26063103210
private theorem box27034_1_gram241_checked : box27034_1_gram241.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram240_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram241_run (by decide +kernel)

private def box27034_1_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram240_right.bind (run row27034Orientation.signs 1 0x6130))).map Grid.toRows)
private def box27034_1_gram242_run0 : Option (Grid 12) := box27034_1_gram242_run0Rows.map Grid.ofRows
private theorem box27034_1_gram242_run0_eq : (box27034_1_gram240_right.bind (run row27034Orientation.signs 1 0x6130)) = box27034_1_gram242_run0 := by decide +kernel

private theorem box27034_1_gram242_run : box27034_1_gram240_right.bind (run row27034Orientation.signs 1 0x6130) = box27034_1_gram242_run0 :=
  box27034_1_gram242_run0_eq

def box27034_1_gram242 : Tree 12 := .close 1 0x6130
private theorem box27034_1_gram242_checked : box27034_1_gram242.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram240_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram242_run (by decide +kernel)

def box27034_1_gram240 : Tree 12 := .split 6 0x92b6b96321b0b260b140b310 0 6 (180796002362036) box27034_1_gram241 box27034_1_gram242
private theorem box27034_1_gram240_checked : box27034_1_gram240.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram239_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram240_run box27034_1_gram240_left_eq box27034_1_gram240_right_eq box27034_1_gram241_checked box27034_1_gram242_checked

private def box27034_1_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram239_right.bind (run row27034Orientation.signs 32 0x32403210429692b3b261b140614021404230b4203210429692b3324121403210429692b3b96342312140b3103210429692b3b963423121b0b120b3103210429621b0b260b140))).map Grid.toRows)
private def box27034_1_gram243_run0 : Option (Grid 12) := box27034_1_gram243_run0Rows.map Grid.ofRows
private theorem box27034_1_gram243_run0_eq : (box27034_1_gram239_right.bind (run row27034Orientation.signs 32 0x32403210429692b3b261b140614021404230b4203210429692b3324121403210429692b3b96342312140b3103210429692b3b963423121b0b120b3103210429621b0b260b140)) = box27034_1_gram243_run0 := by decide +kernel

private def box27034_1_gram243_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram243_run0.bind (run row27034Orientation.signs 3 0x324032104296))).map Grid.toRows)
private def box27034_1_gram243_run32 : Option (Grid 12) := box27034_1_gram243_run32Rows.map Grid.ofRows
private theorem box27034_1_gram243_run32_eq : (box27034_1_gram243_run0.bind (run row27034Orientation.signs 3 0x324032104296)) = box27034_1_gram243_run32 := by decide +kernel

private theorem box27034_1_gram243_run : box27034_1_gram239_right.bind (run row27034Orientation.signs 35 0x32403210429692b3b261b140614021404230b4203210429692b3324121403210429692b3b96342312140b3103210429692b3b963423121b0b120b3103210429621b0b260b140) = box27034_1_gram243_run32 :=
  run_from_eq row27034Orientation.signs 32 3 0x32403210429692b3b261b140614021404230b4203210429692b3324121403210429692b3b96342312140b3103210429692b3b963423121b0b120b3103210429621b0b260b140 box27034_1_gram243_run0_eq (box27034_1_gram243_run32_eq)

def box27034_1_gram243 : Tree 12 := .close 35 0x32403210429692b3b261b140614021404230b4203210429692b3324121403210429692b3b96342312140b3103210429692b3b963423121b0b120b3103210429621b0b260b140
private theorem box27034_1_gram243_checked : box27034_1_gram243.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram239_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram243_run (by decide +kernel)

def box27034_1_gram239 : Tree 12 := .split 4 0x9364b49663946340 0 11 (85053579284114) box27034_1_gram240 box27034_1_gram243
private theorem box27034_1_gram239_checked : box27034_1_gram239.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram238_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram239_run box27034_1_gram239_left_eq box27034_1_gram239_right_eq box27034_1_gram240_checked box27034_1_gram243_checked

private theorem box27034_1_gram244_run : box27034_1_gram238_right.bind (run row27034Orientation.signs 0 0x0) = box27034_1_gram238_right :=
  run_from_zero row27034Orientation.signs 0 box27034_1_gram238_right

private def box27034_1_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram238_right 0 0 0 11 (85053579284114) false).map Grid.toRows)
private def box27034_1_gram244_left : Option (Grid 12) := box27034_1_gram244_leftRows.map Grid.ofRows
private theorem box27034_1_gram244_left_eq : splitChild? row27034Orientation.signs box27034_1_gram238_right 0 0 0 11 (85053579284114) false = box27034_1_gram244_left := by decide +kernel

private def box27034_1_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram238_right 0 0 0 11 (85053579284114) true).map Grid.toRows)
private def box27034_1_gram244_right : Option (Grid 12) := box27034_1_gram244_rightRows.map Grid.ofRows
private theorem box27034_1_gram244_right_eq : splitChild? row27034Orientation.signs box27034_1_gram238_right 0 0 0 11 (85053579284114) true = box27034_1_gram244_right := by decide +kernel

private def box27034_1_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram244_left.bind (run row27034Orientation.signs 4 0x421021b0b260b140))).map Grid.toRows)
private def box27034_1_gram245_run0 : Option (Grid 12) := box27034_1_gram245_run0Rows.map Grid.ofRows
private theorem box27034_1_gram245_run0_eq : (box27034_1_gram244_left.bind (run row27034Orientation.signs 4 0x421021b0b260b140)) = box27034_1_gram245_run0 := by decide +kernel

private theorem box27034_1_gram245_run : box27034_1_gram244_left.bind (run row27034Orientation.signs 4 0x421021b0b260b140) = box27034_1_gram245_run0 :=
  box27034_1_gram245_run0_eq

private def box27034_1_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram245_run0 0 0 0 6 (180796002362036) false).map Grid.toRows)
private def box27034_1_gram245_left : Option (Grid 12) := box27034_1_gram245_leftRows.map Grid.ofRows
private theorem box27034_1_gram245_left_eq : splitChild? row27034Orientation.signs box27034_1_gram245_run0 0 0 0 6 (180796002362036) false = box27034_1_gram245_left := by decide +kernel

private def box27034_1_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram245_run0 0 0 0 6 (180796002362036) true).map Grid.toRows)
private def box27034_1_gram245_right : Option (Grid 12) := box27034_1_gram245_rightRows.map Grid.ofRows
private theorem box27034_1_gram245_right_eq : splitChild? row27034Orientation.signs box27034_1_gram245_run0 0 0 0 6 (180796002362036) true = box27034_1_gram245_right := by decide +kernel

private def box27034_1_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram245_left.bind (run row27034Orientation.signs 11 0x42b0b410b3109364b1206310321021b0b26063406140))).map Grid.toRows)
private def box27034_1_gram246_run0 : Option (Grid 12) := box27034_1_gram246_run0Rows.map Grid.ofRows
private theorem box27034_1_gram246_run0_eq : (box27034_1_gram245_left.bind (run row27034Orientation.signs 11 0x42b0b410b3109364b1206310321021b0b26063406140)) = box27034_1_gram246_run0 := by decide +kernel

private theorem box27034_1_gram246_run : box27034_1_gram245_left.bind (run row27034Orientation.signs 11 0x42b0b410b3109364b1206310321021b0b26063406140) = box27034_1_gram246_run0 :=
  box27034_1_gram246_run0_eq

private def box27034_1_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram246_run0 0 0 4 6 (-133334497181353) false).map Grid.toRows)
private def box27034_1_gram246_left : Option (Grid 12) := box27034_1_gram246_leftRows.map Grid.ofRows
private theorem box27034_1_gram246_left_eq : splitChild? row27034Orientation.signs box27034_1_gram246_run0 0 0 4 6 (-133334497181353) false = box27034_1_gram246_left := by decide +kernel

private def box27034_1_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram246_run0 0 0 4 6 (-133334497181353) true).map Grid.toRows)
private def box27034_1_gram246_right : Option (Grid 12) := box27034_1_gram246_rightRows.map Grid.ofRows
private theorem box27034_1_gram246_right_eq : splitChild? row27034Orientation.signs box27034_1_gram246_run0 0 0 4 6 (-133334497181353) true = box27034_1_gram246_right := by decide +kernel

private def box27034_1_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram246_left.bind (run row27034Orientation.signs 7 0x6240429692b3b963639493644260))).map Grid.toRows)
private def box27034_1_gram247_run0 : Option (Grid 12) := box27034_1_gram247_run0Rows.map Grid.ofRows
private theorem box27034_1_gram247_run0_eq : (box27034_1_gram246_left.bind (run row27034Orientation.signs 7 0x6240429692b3b963639493644260)) = box27034_1_gram247_run0 := by decide +kernel

private theorem box27034_1_gram247_run : box27034_1_gram246_left.bind (run row27034Orientation.signs 7 0x6240429692b3b963639493644260) = box27034_1_gram247_run0 :=
  box27034_1_gram247_run0_eq

def box27034_1_gram247 : Tree 12 := .close 7 0x6240429692b3b963639493644260
private theorem box27034_1_gram247_checked : box27034_1_gram247.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram246_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram247_run (by decide +kernel)

private def box27034_1_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram246_right.bind (run row27034Orientation.signs 6 0x6420429692b3b96342606340))).map Grid.toRows)
private def box27034_1_gram248_run0 : Option (Grid 12) := box27034_1_gram248_run0Rows.map Grid.ofRows
private theorem box27034_1_gram248_run0_eq : (box27034_1_gram246_right.bind (run row27034Orientation.signs 6 0x6420429692b3b96342606340)) = box27034_1_gram248_run0 := by decide +kernel

private theorem box27034_1_gram248_run : box27034_1_gram246_right.bind (run row27034Orientation.signs 6 0x6420429692b3b96342606340) = box27034_1_gram248_run0 :=
  box27034_1_gram248_run0_eq

def box27034_1_gram248 : Tree 12 := .close 6 0x6420429692b3b96342606340
private theorem box27034_1_gram248_checked : box27034_1_gram248.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram246_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram248_run (by decide +kernel)

def box27034_1_gram246 : Tree 12 := .split 11 0x42b0b410b3109364b1206310321021b0b26063406140 4 6 (-133334497181353) box27034_1_gram247 box27034_1_gram248
private theorem box27034_1_gram246_checked : box27034_1_gram246.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram245_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram246_run box27034_1_gram246_left_eq box27034_1_gram246_right_eq box27034_1_gram247_checked box27034_1_gram248_checked

private def box27034_1_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram245_right.bind (run row27034Orientation.signs 13 0xb310321060b2423121b0b140b1203210b460b260216061406120))).map Grid.toRows)
private def box27034_1_gram249_run0 : Option (Grid 12) := box27034_1_gram249_run0Rows.map Grid.ofRows
private theorem box27034_1_gram249_run0_eq : (box27034_1_gram245_right.bind (run row27034Orientation.signs 13 0xb310321060b2423121b0b140b1203210b460b260216061406120)) = box27034_1_gram249_run0 := by decide +kernel

private theorem box27034_1_gram249_run : box27034_1_gram245_right.bind (run row27034Orientation.signs 13 0xb310321060b2423121b0b140b1203210b460b260216061406120) = box27034_1_gram249_run0 :=
  box27034_1_gram249_run0_eq

private def box27034_1_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram249_run0 0 0 4 6 (-133334497181353) false).map Grid.toRows)
private def box27034_1_gram249_left : Option (Grid 12) := box27034_1_gram249_leftRows.map Grid.ofRows
private theorem box27034_1_gram249_left_eq : splitChild? row27034Orientation.signs box27034_1_gram249_run0 0 0 4 6 (-133334497181353) false = box27034_1_gram249_left := by decide +kernel

private def box27034_1_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram249_run0 0 0 4 6 (-133334497181353) true).map Grid.toRows)
private def box27034_1_gram249_right : Option (Grid 12) := box27034_1_gram249_rightRows.map Grid.ofRows
private theorem box27034_1_gram249_right_eq : splitChild? row27034Orientation.signs box27034_1_gram249_run0 0 0 4 6 (-133334497181353) true = box27034_1_gram249_right := by decide +kernel

private def box27034_1_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram249_left.bind (run row27034Orientation.signs 12 0x3240429632969364923121b0b140639493649164b4606340))).map Grid.toRows)
private def box27034_1_gram250_run0 : Option (Grid 12) := box27034_1_gram250_run0Rows.map Grid.ofRows
private theorem box27034_1_gram250_run0_eq : (box27034_1_gram249_left.bind (run row27034Orientation.signs 12 0x3240429632969364923121b0b140639493649164b4606340)) = box27034_1_gram250_run0 := by decide +kernel

private theorem box27034_1_gram250_run : box27034_1_gram249_left.bind (run row27034Orientation.signs 12 0x3240429632969364923121b0b140639493649164b4606340) = box27034_1_gram250_run0 :=
  box27034_1_gram250_run0_eq

def box27034_1_gram250 : Tree 12 := .close 12 0x3240429632969364923121b0b140639493649164b4606340
private theorem box27034_1_gram250_checked : box27034_1_gram250.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram249_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram250_run (by decide +kernel)

private def box27034_1_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram249_right.bind (run row27034Orientation.signs 5 0x429692b3b96393646340))).map Grid.toRows)
private def box27034_1_gram251_run0 : Option (Grid 12) := box27034_1_gram251_run0Rows.map Grid.ofRows
private theorem box27034_1_gram251_run0_eq : (box27034_1_gram249_right.bind (run row27034Orientation.signs 5 0x429692b3b96393646340)) = box27034_1_gram251_run0 := by decide +kernel

private theorem box27034_1_gram251_run : box27034_1_gram249_right.bind (run row27034Orientation.signs 5 0x429692b3b96393646340) = box27034_1_gram251_run0 :=
  box27034_1_gram251_run0_eq

def box27034_1_gram251 : Tree 12 := .close 5 0x429692b3b96393646340
private theorem box27034_1_gram251_checked : box27034_1_gram251.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram249_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram251_run (by decide +kernel)

def box27034_1_gram249 : Tree 12 := .split 13 0xb310321060b2423121b0b140b1203210b460b260216061406120 4 6 (-133334497181353) box27034_1_gram250 box27034_1_gram251
private theorem box27034_1_gram249_checked : box27034_1_gram249.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram245_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram249_run box27034_1_gram249_left_eq box27034_1_gram249_right_eq box27034_1_gram250_checked box27034_1_gram251_checked

def box27034_1_gram245 : Tree 12 := .split 4 0x421021b0b260b140 0 6 (180796002362036) box27034_1_gram246 box27034_1_gram249
private theorem box27034_1_gram245_checked : box27034_1_gram245.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram244_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram245_run box27034_1_gram245_left_eq box27034_1_gram245_right_eq box27034_1_gram246_checked box27034_1_gram249_checked

private def box27034_1_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram244_right.bind (run row27034Orientation.signs 6 0x42314210321021b0b260b140))).map Grid.toRows)
private def box27034_1_gram252_run0 : Option (Grid 12) := box27034_1_gram252_run0Rows.map Grid.ofRows
private theorem box27034_1_gram252_run0_eq : (box27034_1_gram244_right.bind (run row27034Orientation.signs 6 0x42314210321021b0b260b140)) = box27034_1_gram252_run0 := by decide +kernel

private theorem box27034_1_gram252_run : box27034_1_gram244_right.bind (run row27034Orientation.signs 6 0x42314210321021b0b260b140) = box27034_1_gram252_run0 :=
  box27034_1_gram252_run0_eq

private def box27034_1_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram252_run0 0 0 0 6 (180796002362036) false).map Grid.toRows)
private def box27034_1_gram252_left : Option (Grid 12) := box27034_1_gram252_leftRows.map Grid.ofRows
private theorem box27034_1_gram252_left_eq : splitChild? row27034Orientation.signs box27034_1_gram252_run0 0 0 0 6 (180796002362036) false = box27034_1_gram252_left := by decide +kernel

private def box27034_1_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram252_run0 0 0 0 6 (180796002362036) true).map Grid.toRows)
private def box27034_1_gram252_right : Option (Grid 12) := box27034_1_gram252_rightRows.map Grid.ofRows
private theorem box27034_1_gram252_right_eq : splitChild? row27034Orientation.signs box27034_1_gram252_run0 0 0 0 6 (180796002362036) true = box27034_1_gram252_right := by decide +kernel

private def box27034_1_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram252_left.bind (run row27034Orientation.signs 22 0x6420429692b342313210b9642140b420429692b3b963b410b3103210936421b0b1206310b260426063406140))).map Grid.toRows)
private def box27034_1_gram253_run0 : Option (Grid 12) := box27034_1_gram253_run0Rows.map Grid.ofRows
private theorem box27034_1_gram253_run0_eq : (box27034_1_gram252_left.bind (run row27034Orientation.signs 22 0x6420429692b342313210b9642140b420429692b3b963b410b3103210936421b0b1206310b260426063406140)) = box27034_1_gram253_run0 := by decide +kernel

private theorem box27034_1_gram253_run : box27034_1_gram252_left.bind (run row27034Orientation.signs 22 0x6420429692b342313210b9642140b420429692b3b963b410b3103210936421b0b1206310b260426063406140) = box27034_1_gram253_run0 :=
  box27034_1_gram253_run0_eq

def box27034_1_gram253 : Tree 12 := .close 22 0x6420429692b342313210b9642140b420429692b3b963b410b3103210936421b0b1206310b260426063406140
private theorem box27034_1_gram253_checked : box27034_1_gram253.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram252_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram253_run (by decide +kernel)

private def box27034_1_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram252_right.bind (run row27034Orientation.signs 4 0xb310b120b2606120))).map Grid.toRows)
private def box27034_1_gram254_run0 : Option (Grid 12) := box27034_1_gram254_run0Rows.map Grid.ofRows
private theorem box27034_1_gram254_run0_eq : (box27034_1_gram252_right.bind (run row27034Orientation.signs 4 0xb310b120b2606120)) = box27034_1_gram254_run0 := by decide +kernel

private theorem box27034_1_gram254_run : box27034_1_gram252_right.bind (run row27034Orientation.signs 4 0xb310b120b2606120) = box27034_1_gram254_run0 :=
  box27034_1_gram254_run0_eq

private def box27034_1_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram254_run0 0 0 4 6 (-133334497181353) false).map Grid.toRows)
private def box27034_1_gram254_left : Option (Grid 12) := box27034_1_gram254_leftRows.map Grid.ofRows
private theorem box27034_1_gram254_left_eq : splitChild? row27034Orientation.signs box27034_1_gram254_run0 0 0 4 6 (-133334497181353) false = box27034_1_gram254_left := by decide +kernel

private def box27034_1_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram254_run0 0 0 4 6 (-133334497181353) true).map Grid.toRows)
private def box27034_1_gram254_right : Option (Grid 12) := box27034_1_gram254_rightRows.map Grid.ofRows
private theorem box27034_1_gram254_right_eq : splitChild? row27034Orientation.signs box27034_1_gram254_run0 0 0 4 6 (-133334497181353) true = box27034_1_gram254_right := by decide +kernel

private def box27034_1_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram254_left.bind (run row27034Orientation.signs 13 0x429692b3b963423121b0b140321063949364b460216063406140))).map Grid.toRows)
private def box27034_1_gram255_run0 : Option (Grid 12) := box27034_1_gram255_run0Rows.map Grid.ofRows
private theorem box27034_1_gram255_run0_eq : (box27034_1_gram254_left.bind (run row27034Orientation.signs 13 0x429692b3b963423121b0b140321063949364b460216063406140)) = box27034_1_gram255_run0 := by decide +kernel

private theorem box27034_1_gram255_run : box27034_1_gram254_left.bind (run row27034Orientation.signs 13 0x429692b3b963423121b0b140321063949364b460216063406140) = box27034_1_gram255_run0 :=
  box27034_1_gram255_run0_eq

def box27034_1_gram255 : Tree 12 := .close 13 0x429692b3b963423121b0b140321063949364b460216063406140
private theorem box27034_1_gram255_checked : box27034_1_gram255.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram254_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram255_run (by decide +kernel)

private def box27034_1_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram254_right.bind (run row27034Orientation.signs 6 0x429692b3b963936442606340))).map Grid.toRows)
private def box27034_1_gram256_run0 : Option (Grid 12) := box27034_1_gram256_run0Rows.map Grid.ofRows
private theorem box27034_1_gram256_run0_eq : (box27034_1_gram254_right.bind (run row27034Orientation.signs 6 0x429692b3b963936442606340)) = box27034_1_gram256_run0 := by decide +kernel

private theorem box27034_1_gram256_run : box27034_1_gram254_right.bind (run row27034Orientation.signs 6 0x429692b3b963936442606340) = box27034_1_gram256_run0 :=
  box27034_1_gram256_run0_eq

def box27034_1_gram256 : Tree 12 := .close 6 0x429692b3b963936442606340
private theorem box27034_1_gram256_checked : box27034_1_gram256.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram254_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram256_run (by decide +kernel)

def box27034_1_gram254 : Tree 12 := .split 4 0xb310b120b2606120 4 6 (-133334497181353) box27034_1_gram255 box27034_1_gram256
private theorem box27034_1_gram254_checked : box27034_1_gram254.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram252_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram254_run box27034_1_gram254_left_eq box27034_1_gram254_right_eq box27034_1_gram255_checked box27034_1_gram256_checked

def box27034_1_gram252 : Tree 12 := .split 6 0x42314210321021b0b260b140 0 6 (180796002362036) box27034_1_gram253 box27034_1_gram254
private theorem box27034_1_gram252_checked : box27034_1_gram252.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram244_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram252_run box27034_1_gram252_left_eq box27034_1_gram252_right_eq box27034_1_gram253_checked box27034_1_gram254_checked

def box27034_1_gram244 : Tree 12 := .split 0 0x0 0 11 (85053579284114) box27034_1_gram245 box27034_1_gram252
private theorem box27034_1_gram244_checked : box27034_1_gram244.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram238_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram244_run box27034_1_gram244_left_eq box27034_1_gram244_right_eq box27034_1_gram245_checked box27034_1_gram252_checked

def box27034_1_gram238 : Tree 12 := .split 1 0x6120 4 6 (-157065249771695) box27034_1_gram239 box27034_1_gram244
private theorem box27034_1_gram238_checked : box27034_1_gram238.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram216_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram238_run box27034_1_gram238_left_eq box27034_1_gram238_right_eq box27034_1_gram239_checked box27034_1_gram244_checked

def box27034_1_gram216 : Tree 12 := .split 0 0x0 0 6 (157065249771694) box27034_1_gram217 box27034_1_gram238
private theorem box27034_1_gram216_checked : box27034_1_gram216.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram182_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram216_run box27034_1_gram216_left_eq box27034_1_gram216_right_eq box27034_1_gram217_checked box27034_1_gram238_checked

def box27034_1_gram182 : Tree 12 := .split 2 0xb4966394 0 11 (61158944150461) box27034_1_gram183 box27034_1_gram216
theorem box27034_1_gram182_checked : box27034_1_gram182.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram181_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram182_run box27034_1_gram182_left_eq box27034_1_gram182_right_eq box27034_1_gram183_checked box27034_1_gram216_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
