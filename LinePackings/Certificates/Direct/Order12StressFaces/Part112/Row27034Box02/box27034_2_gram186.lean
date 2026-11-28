module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box02.Bounds

/-! # Gram checks for row 27034 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_2_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram185_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_2_gram186_run0 : Option (Grid 12) := box27034_2_gram186_run0Rows.map Grid.ofRows
private theorem box27034_2_gram186_run0_eq : (box27034_2_gram185_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_2_gram186_run0 := by decide +kernel

private theorem box27034_2_gram186_run : box27034_2_gram185_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_2_gram186_run0 :=
  box27034_2_gram186_run0_eq

private def box27034_2_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram186_run0 0 0 0 11 (61814350029589) false).map Grid.toRows)
private def box27034_2_gram186_left : Option (Grid 12) := box27034_2_gram186_leftRows.map Grid.ofRows
private theorem box27034_2_gram186_left_eq : splitChild? row27034Orientation.signs box27034_2_gram186_run0 0 0 0 11 (61814350029589) false = box27034_2_gram186_left := by decide +kernel

private def box27034_2_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram186_run0 0 0 0 11 (61814350029589) true).map Grid.toRows)
private def box27034_2_gram186_right : Option (Grid 12) := box27034_2_gram186_rightRows.map Grid.ofRows
private theorem box27034_2_gram186_right_eq : splitChild? row27034Orientation.signs box27034_2_gram186_run0 0 0 0 11 (61814350029589) true = box27034_2_gram186_right := by decide +kernel

private theorem box27034_2_gram187_run : box27034_2_gram186_left.bind (run row27034Orientation.signs 0 0x0) = box27034_2_gram186_left :=
  run_from_zero row27034Orientation.signs 0 box27034_2_gram186_left

private def box27034_2_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram186_left 0 0 0 6 (157610525625455) false).map Grid.toRows)
private def box27034_2_gram187_left : Option (Grid 12) := box27034_2_gram187_leftRows.map Grid.ofRows
private theorem box27034_2_gram187_left_eq : splitChild? row27034Orientation.signs box27034_2_gram186_left 0 0 0 6 (157610525625455) false = box27034_2_gram187_left := by decide +kernel

private def box27034_2_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram186_left 0 0 0 6 (157610525625455) true).map Grid.toRows)
private def box27034_2_gram187_right : Option (Grid 12) := box27034_2_gram187_rightRows.map Grid.ofRows
private theorem box27034_2_gram187_right_eq : splitChild? row27034Orientation.signs box27034_2_gram186_left 0 0 0 6 (157610525625455) true = box27034_2_gram187_right := by decide +kernel

private def box27034_2_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram187_left.bind (run row27034Orientation.signs 1 0x9062))).map Grid.toRows)
private def box27034_2_gram188_run0 : Option (Grid 12) := box27034_2_gram188_run0Rows.map Grid.ofRows
private theorem box27034_2_gram188_run0_eq : (box27034_2_gram187_left.bind (run row27034Orientation.signs 1 0x9062)) = box27034_2_gram188_run0 := by decide +kernel

private theorem box27034_2_gram188_run : box27034_2_gram187_left.bind (run row27034Orientation.signs 1 0x9062) = box27034_2_gram188_run0 :=
  box27034_2_gram188_run0_eq

private def box27034_2_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram188_run0 0 0 4 6 (-157610525625456) false).map Grid.toRows)
private def box27034_2_gram188_left : Option (Grid 12) := box27034_2_gram188_leftRows.map Grid.ofRows
private theorem box27034_2_gram188_left_eq : splitChild? row27034Orientation.signs box27034_2_gram188_run0 0 0 4 6 (-157610525625456) false = box27034_2_gram188_left := by decide +kernel

private def box27034_2_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram188_run0 0 0 4 6 (-157610525625456) true).map Grid.toRows)
private def box27034_2_gram188_right : Option (Grid 12) := box27034_2_gram188_rightRows.map Grid.ofRows
private theorem box27034_2_gram188_right_eq : splitChild? row27034Orientation.signs box27034_2_gram188_run0 0 0 4 6 (-157610525625456) true = box27034_2_gram188_right := by decide +kernel

private def box27034_2_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram188_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_2_gram189_run0 : Option (Grid 12) := box27034_2_gram189_run0Rows.map Grid.ofRows
private theorem box27034_2_gram189_run0_eq : (box27034_2_gram188_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_2_gram189_run0 := by decide +kernel

private theorem box27034_2_gram189_run : box27034_2_gram188_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_2_gram189_run0 :=
  box27034_2_gram189_run0_eq

private def box27034_2_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram189_run0 0 0 0 11 (37967376557969) false).map Grid.toRows)
private def box27034_2_gram189_left : Option (Grid 12) := box27034_2_gram189_leftRows.map Grid.ofRows
private theorem box27034_2_gram189_left_eq : splitChild? row27034Orientation.signs box27034_2_gram189_run0 0 0 0 11 (37967376557969) false = box27034_2_gram189_left := by decide +kernel

private def box27034_2_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram189_run0 0 0 0 11 (37967376557969) true).map Grid.toRows)
private def box27034_2_gram189_right : Option (Grid 12) := box27034_2_gram189_rightRows.map Grid.ofRows
private theorem box27034_2_gram189_right_eq : splitChild? row27034Orientation.signs box27034_2_gram189_run0 0 0 0 11 (37967376557969) true = box27034_2_gram189_right := by decide +kernel

private def box27034_2_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram189_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_2_gram190_run0 : Option (Grid 12) := box27034_2_gram190_run0Rows.map Grid.ofRows
private theorem box27034_2_gram190_run0_eq : (box27034_2_gram189_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_2_gram190_run0 := by decide +kernel

private theorem box27034_2_gram190_run : box27034_2_gram189_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_2_gram190_run0 :=
  box27034_2_gram190_run0_eq

private def box27034_2_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram190_run0 0 0 0 6 (133967693008527) false).map Grid.toRows)
private def box27034_2_gram190_left : Option (Grid 12) := box27034_2_gram190_leftRows.map Grid.ofRows
private theorem box27034_2_gram190_left_eq : splitChild? row27034Orientation.signs box27034_2_gram190_run0 0 0 0 6 (133967693008527) false = box27034_2_gram190_left := by decide +kernel

private def box27034_2_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram190_run0 0 0 0 6 (133967693008527) true).map Grid.toRows)
private def box27034_2_gram190_right : Option (Grid 12) := box27034_2_gram190_rightRows.map Grid.ofRows
private theorem box27034_2_gram190_right_eq : splitChild? row27034Orientation.signs box27034_2_gram190_run0 0 0 0 6 (133967693008527) true = box27034_2_gram190_right := by decide +kernel

private def box27034_2_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram190_left.bind (run row27034Orientation.signs 3 0x90b69062b260))).map Grid.toRows)
private def box27034_2_gram191_run0 : Option (Grid 12) := box27034_2_gram191_run0Rows.map Grid.ofRows
private theorem box27034_2_gram191_run0_eq : (box27034_2_gram190_left.bind (run row27034Orientation.signs 3 0x90b69062b260)) = box27034_2_gram191_run0 := by decide +kernel

private theorem box27034_2_gram191_run : box27034_2_gram190_left.bind (run row27034Orientation.signs 3 0x90b69062b260) = box27034_2_gram191_run0 :=
  box27034_2_gram191_run0_eq

private def box27034_2_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram191_run0 0 0 4 6 (-181253358242384) false).map Grid.toRows)
private def box27034_2_gram191_left : Option (Grid 12) := box27034_2_gram191_leftRows.map Grid.ofRows
private theorem box27034_2_gram191_left_eq : splitChild? row27034Orientation.signs box27034_2_gram191_run0 0 0 4 6 (-181253358242384) false = box27034_2_gram191_left := by decide +kernel

private def box27034_2_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram191_run0 0 0 4 6 (-181253358242384) true).map Grid.toRows)
private def box27034_2_gram191_right : Option (Grid 12) := box27034_2_gram191_rightRows.map Grid.ofRows
private theorem box27034_2_gram191_right_eq : splitChild? row27034Orientation.signs box27034_2_gram191_run0 0 0 4 6 (-181253358242384) true = box27034_2_gram191_right := by decide +kernel

private def box27034_2_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram191_left.bind (run row27034Orientation.signs 8 0x62406420429692b042b090b6b964b460))).map Grid.toRows)
private def box27034_2_gram192_run0 : Option (Grid 12) := box27034_2_gram192_run0Rows.map Grid.ofRows
private theorem box27034_2_gram192_run0_eq : (box27034_2_gram191_left.bind (run row27034Orientation.signs 8 0x62406420429692b042b090b6b964b460)) = box27034_2_gram192_run0 := by decide +kernel

private theorem box27034_2_gram192_run : box27034_2_gram191_left.bind (run row27034Orientation.signs 8 0x62406420429692b042b090b6b964b460) = box27034_2_gram192_run0 :=
  box27034_2_gram192_run0_eq

def box27034_2_gram192 : Tree 12 := .close 8 0x62406420429692b042b090b6b964b460
private theorem box27034_2_gram192_checked : box27034_2_gram192.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram191_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram192_run (by decide +kernel)

private def box27034_2_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram191_right.bind (run row27034Orientation.signs 5 0xb92092b690b4b964b460))).map Grid.toRows)
private def box27034_2_gram193_run0 : Option (Grid 12) := box27034_2_gram193_run0Rows.map Grid.ofRows
private theorem box27034_2_gram193_run0_eq : (box27034_2_gram191_right.bind (run row27034Orientation.signs 5 0xb92092b690b4b964b460)) = box27034_2_gram193_run0 := by decide +kernel

private theorem box27034_2_gram193_run : box27034_2_gram191_right.bind (run row27034Orientation.signs 5 0xb92092b690b4b964b460) = box27034_2_gram193_run0 :=
  box27034_2_gram193_run0_eq

def box27034_2_gram193 : Tree 12 := .close 5 0xb92092b690b4b964b460
private theorem box27034_2_gram193_checked : box27034_2_gram193.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram191_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram193_run (by decide +kernel)

def box27034_2_gram191 : Tree 12 := .split 3 0x90b69062b260 4 6 (-181253358242384) box27034_2_gram192 box27034_2_gram193
private theorem box27034_2_gram191_checked : box27034_2_gram191.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram190_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram191_run box27034_2_gram191_left_eq box27034_2_gram191_right_eq box27034_2_gram192_checked box27034_2_gram193_checked

private def box27034_2_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram190_right.bind (run row27034Orientation.signs 4 0x9364b460b2606340))).map Grid.toRows)
private def box27034_2_gram194_run0 : Option (Grid 12) := box27034_2_gram194_run0Rows.map Grid.ofRows
private theorem box27034_2_gram194_run0_eq : (box27034_2_gram190_right.bind (run row27034Orientation.signs 4 0x9364b460b2606340)) = box27034_2_gram194_run0 := by decide +kernel

private theorem box27034_2_gram194_run : box27034_2_gram190_right.bind (run row27034Orientation.signs 4 0x9364b460b2606340) = box27034_2_gram194_run0 :=
  box27034_2_gram194_run0_eq

private def box27034_2_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram194_run0 0 0 4 6 (-181253358242384) false).map Grid.toRows)
private def box27034_2_gram194_left : Option (Grid 12) := box27034_2_gram194_leftRows.map Grid.ofRows
private theorem box27034_2_gram194_left_eq : splitChild? row27034Orientation.signs box27034_2_gram194_run0 0 0 4 6 (-181253358242384) false = box27034_2_gram194_left := by decide +kernel

private def box27034_2_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram194_run0 0 0 4 6 (-181253358242384) true).map Grid.toRows)
private def box27034_2_gram194_right : Option (Grid 12) := box27034_2_gram194_rightRows.map Grid.ofRows
private theorem box27034_2_gram194_right_eq : splitChild? row27034Orientation.signs box27034_2_gram194_run0 0 0 4 6 (-181253358242384) true = box27034_2_gram194_right := by decide +kernel

private def box27034_2_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram194_left.bind (run row27034Orientation.signs 5 0xb094906292b6b964b460))).map Grid.toRows)
private def box27034_2_gram195_run0 : Option (Grid 12) := box27034_2_gram195_run0Rows.map Grid.ofRows
private theorem box27034_2_gram195_run0_eq : (box27034_2_gram194_left.bind (run row27034Orientation.signs 5 0xb094906292b6b964b460)) = box27034_2_gram195_run0 := by decide +kernel

private theorem box27034_2_gram195_run : box27034_2_gram194_left.bind (run row27034Orientation.signs 5 0xb094906292b6b964b460) = box27034_2_gram195_run0 :=
  box27034_2_gram195_run0_eq

def box27034_2_gram195 : Tree 12 := .close 5 0xb094906292b6b964b460
private theorem box27034_2_gram195_checked : box27034_2_gram195.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram194_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram195_run (by decide +kernel)

private def box27034_2_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram194_right.bind (run row27034Orientation.signs 8 0x60949064906292b092b690b4b9649063))).map Grid.toRows)
private def box27034_2_gram196_run0 : Option (Grid 12) := box27034_2_gram196_run0Rows.map Grid.ofRows
private theorem box27034_2_gram196_run0_eq : (box27034_2_gram194_right.bind (run row27034Orientation.signs 8 0x60949064906292b092b690b4b9649063)) = box27034_2_gram196_run0 := by decide +kernel

private theorem box27034_2_gram196_run : box27034_2_gram194_right.bind (run row27034Orientation.signs 8 0x60949064906292b092b690b4b9649063) = box27034_2_gram196_run0 :=
  box27034_2_gram196_run0_eq

def box27034_2_gram196 : Tree 12 := .close 8 0x60949064906292b092b690b4b9649063
private theorem box27034_2_gram196_checked : box27034_2_gram196.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram194_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram196_run (by decide +kernel)

def box27034_2_gram194 : Tree 12 := .split 4 0x9364b460b2606340 4 6 (-181253358242384) box27034_2_gram195 box27034_2_gram196
private theorem box27034_2_gram194_checked : box27034_2_gram194.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram190_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram194_run box27034_2_gram194_left_eq box27034_2_gram194_right_eq box27034_2_gram195_checked box27034_2_gram196_checked

def box27034_2_gram190 : Tree 12 := .split 1 0xb410 0 6 (133967693008527) box27034_2_gram191 box27034_2_gram194
private theorem box27034_2_gram190_checked : box27034_2_gram190.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram189_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram190_run box27034_2_gram190_left_eq box27034_2_gram190_right_eq box27034_2_gram191_checked box27034_2_gram194_checked

private def box27034_2_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram189_right.bind (run row27034Orientation.signs 3 0xb310b140b410))).map Grid.toRows)
private def box27034_2_gram197_run0 : Option (Grid 12) := box27034_2_gram197_run0Rows.map Grid.ofRows
private theorem box27034_2_gram197_run0_eq : (box27034_2_gram189_right.bind (run row27034Orientation.signs 3 0xb310b140b410)) = box27034_2_gram197_run0 := by decide +kernel

private theorem box27034_2_gram197_run : box27034_2_gram189_right.bind (run row27034Orientation.signs 3 0xb310b140b410) = box27034_2_gram197_run0 :=
  box27034_2_gram197_run0_eq

private def box27034_2_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram197_run0 0 0 0 6 (133967693008527) false).map Grid.toRows)
private def box27034_2_gram197_left : Option (Grid 12) := box27034_2_gram197_leftRows.map Grid.ofRows
private theorem box27034_2_gram197_left_eq : splitChild? row27034Orientation.signs box27034_2_gram197_run0 0 0 0 6 (133967693008527) false = box27034_2_gram197_left := by decide +kernel

private def box27034_2_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram197_run0 0 0 0 6 (133967693008527) true).map Grid.toRows)
private def box27034_2_gram197_right : Option (Grid 12) := box27034_2_gram197_rightRows.map Grid.ofRows
private theorem box27034_2_gram197_right_eq : splitChild? row27034Orientation.signs box27034_2_gram197_run0 0 0 0 6 (133967693008527) true = box27034_2_gram197_right := by decide +kernel

private def box27034_2_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram197_left.bind (run row27034Orientation.signs 3 0x90b69062b260))).map Grid.toRows)
private def box27034_2_gram198_run0 : Option (Grid 12) := box27034_2_gram198_run0Rows.map Grid.ofRows
private theorem box27034_2_gram198_run0_eq : (box27034_2_gram197_left.bind (run row27034Orientation.signs 3 0x90b69062b260)) = box27034_2_gram198_run0 := by decide +kernel

private theorem box27034_2_gram198_run : box27034_2_gram197_left.bind (run row27034Orientation.signs 3 0x90b69062b260) = box27034_2_gram198_run0 :=
  box27034_2_gram198_run0_eq

private def box27034_2_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram198_run0 0 0 4 6 (-181253358242384) false).map Grid.toRows)
private def box27034_2_gram198_left : Option (Grid 12) := box27034_2_gram198_leftRows.map Grid.ofRows
private theorem box27034_2_gram198_left_eq : splitChild? row27034Orientation.signs box27034_2_gram198_run0 0 0 4 6 (-181253358242384) false = box27034_2_gram198_left := by decide +kernel

private def box27034_2_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram198_run0 0 0 4 6 (-181253358242384) true).map Grid.toRows)
private def box27034_2_gram198_right : Option (Grid 12) := box27034_2_gram198_rightRows.map Grid.ofRows
private theorem box27034_2_gram198_right_eq : splitChild? row27034Orientation.signs box27034_2_gram198_run0 0 0 4 6 (-181253358242384) true = box27034_2_gram198_right := by decide +kernel

private def box27034_2_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram198_left.bind (run row27034Orientation.signs 16 0x109491439162906292b090b4b9649364906321b0b140b4966394936463406140))).map Grid.toRows)
private def box27034_2_gram199_run0 : Option (Grid 12) := box27034_2_gram199_run0Rows.map Grid.ofRows
private theorem box27034_2_gram199_run0_eq : (box27034_2_gram198_left.bind (run row27034Orientation.signs 16 0x109491439162906292b090b4b9649364906321b0b140b4966394936463406140)) = box27034_2_gram199_run0 := by decide +kernel

private theorem box27034_2_gram199_run : box27034_2_gram198_left.bind (run row27034Orientation.signs 16 0x109491439162906292b090b4b9649364906321b0b140b4966394936463406140) = box27034_2_gram199_run0 :=
  box27034_2_gram199_run0_eq

def box27034_2_gram199 : Tree 12 := .close 16 0x109491439162906292b090b4b9649364906321b0b140b4966394936463406140
private theorem box27034_2_gram199_checked : box27034_2_gram199.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram198_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram199_run (by decide +kernel)

private def box27034_2_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram198_right.bind (run row27034Orientation.signs 5 0xb92092b690b4b964b460))).map Grid.toRows)
private def box27034_2_gram200_run0 : Option (Grid 12) := box27034_2_gram200_run0Rows.map Grid.ofRows
private theorem box27034_2_gram200_run0_eq : (box27034_2_gram198_right.bind (run row27034Orientation.signs 5 0xb92092b690b4b964b460)) = box27034_2_gram200_run0 := by decide +kernel

private theorem box27034_2_gram200_run : box27034_2_gram198_right.bind (run row27034Orientation.signs 5 0xb92092b690b4b964b460) = box27034_2_gram200_run0 :=
  box27034_2_gram200_run0_eq

def box27034_2_gram200 : Tree 12 := .close 5 0xb92092b690b4b964b460
private theorem box27034_2_gram200_checked : box27034_2_gram200.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram198_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram200_run (by decide +kernel)

def box27034_2_gram198 : Tree 12 := .split 3 0x90b69062b260 4 6 (-181253358242384) box27034_2_gram199 box27034_2_gram200
private theorem box27034_2_gram198_checked : box27034_2_gram198.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram197_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram198_run box27034_2_gram198_left_eq box27034_2_gram198_right_eq box27034_2_gram199_checked box27034_2_gram200_checked

private def box27034_2_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram197_right.bind (run row27034Orientation.signs 13 0xb420429692b0906292b0906292b690b6b963936421b0b2606340))).map Grid.toRows)
private def box27034_2_gram201_run0 : Option (Grid 12) := box27034_2_gram201_run0Rows.map Grid.ofRows
private theorem box27034_2_gram201_run0_eq : (box27034_2_gram197_right.bind (run row27034Orientation.signs 13 0xb420429692b0906292b0906292b690b6b963936421b0b2606340)) = box27034_2_gram201_run0 := by decide +kernel

private theorem box27034_2_gram201_run : box27034_2_gram197_right.bind (run row27034Orientation.signs 13 0xb420429692b0906292b0906292b690b6b963936421b0b2606340) = box27034_2_gram201_run0 :=
  box27034_2_gram201_run0_eq

private def box27034_2_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram201_run0 0 0 4 6 (-181253358242384) false).map Grid.toRows)
private def box27034_2_gram201_left : Option (Grid 12) := box27034_2_gram201_leftRows.map Grid.ofRows
private theorem box27034_2_gram201_left_eq : splitChild? row27034Orientation.signs box27034_2_gram201_run0 0 0 4 6 (-181253358242384) false = box27034_2_gram201_left := by decide +kernel

private def box27034_2_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram201_run0 0 0 4 6 (-181253358242384) true).map Grid.toRows)
private def box27034_2_gram201_right : Option (Grid 12) := box27034_2_gram201_rightRows.map Grid.ofRows
private theorem box27034_2_gram201_right_eq : splitChild? row27034Orientation.signs box27034_2_gram201_run0 0 0 4 6 (-181253358242384) true = box27034_2_gram201_right := by decide +kernel

private def box27034_2_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram201_left.bind (run row27034Orientation.signs 12 0x3194916292b021b0b140b42090b64296b9649062b4606140))).map Grid.toRows)
private def box27034_2_gram202_run0 : Option (Grid 12) := box27034_2_gram202_run0Rows.map Grid.ofRows
private theorem box27034_2_gram202_run0_eq : (box27034_2_gram201_left.bind (run row27034Orientation.signs 12 0x3194916292b021b0b140b42090b64296b9649062b4606140)) = box27034_2_gram202_run0 := by decide +kernel

private theorem box27034_2_gram202_run : box27034_2_gram201_left.bind (run row27034Orientation.signs 12 0x3194916292b021b0b140b42090b64296b9649062b4606140) = box27034_2_gram202_run0 :=
  box27034_2_gram202_run0_eq

def box27034_2_gram202 : Tree 12 := .close 12 0x3194916292b021b0b140b42090b64296b9649062b4606140
private theorem box27034_2_gram202_checked : box27034_2_gram202.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram201_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram202_run (by decide +kernel)

private def box27034_2_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram201_right.bind (run row27034Orientation.signs 6 0x429692b4b9644231b4603210))).map Grid.toRows)
private def box27034_2_gram203_run0 : Option (Grid 12) := box27034_2_gram203_run0Rows.map Grid.ofRows
private theorem box27034_2_gram203_run0_eq : (box27034_2_gram201_right.bind (run row27034Orientation.signs 6 0x429692b4b9644231b4603210)) = box27034_2_gram203_run0 := by decide +kernel

private theorem box27034_2_gram203_run : box27034_2_gram201_right.bind (run row27034Orientation.signs 6 0x429692b4b9644231b4603210) = box27034_2_gram203_run0 :=
  box27034_2_gram203_run0_eq

def box27034_2_gram203 : Tree 12 := .close 6 0x429692b4b9644231b4603210
private theorem box27034_2_gram203_checked : box27034_2_gram203.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram201_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram203_run (by decide +kernel)

def box27034_2_gram201 : Tree 12 := .split 13 0xb420429692b0906292b0906292b690b6b963936421b0b2606340 4 6 (-181253358242384) box27034_2_gram202 box27034_2_gram203
private theorem box27034_2_gram201_checked : box27034_2_gram201.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram197_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram201_run box27034_2_gram201_left_eq box27034_2_gram201_right_eq box27034_2_gram202_checked box27034_2_gram203_checked

def box27034_2_gram197 : Tree 12 := .split 3 0xb310b140b410 0 6 (133967693008527) box27034_2_gram198 box27034_2_gram201
private theorem box27034_2_gram197_checked : box27034_2_gram197.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram189_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram197_run box27034_2_gram197_left_eq box27034_2_gram197_right_eq box27034_2_gram198_checked box27034_2_gram201_checked

def box27034_2_gram189 : Tree 12 := .split 2 0xb4966394 0 11 (37967376557969) box27034_2_gram190 box27034_2_gram197
private theorem box27034_2_gram189_checked : box27034_2_gram189.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram188_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram189_run box27034_2_gram189_left_eq box27034_2_gram189_right_eq box27034_2_gram190_checked box27034_2_gram197_checked

private def box27034_2_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram188_right.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_2_gram204_run0 : Option (Grid 12) := box27034_2_gram204_run0Rows.map Grid.ofRows
private theorem box27034_2_gram204_run0_eq : (box27034_2_gram188_right.bind (run row27034Orientation.signs 1 0x4296)) = box27034_2_gram204_run0 := by decide +kernel

private theorem box27034_2_gram204_run : box27034_2_gram188_right.bind (run row27034Orientation.signs 1 0x4296) = box27034_2_gram204_run0 :=
  box27034_2_gram204_run0_eq

private def box27034_2_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram204_run0 0 0 0 11 (37967376557969) false).map Grid.toRows)
private def box27034_2_gram204_left : Option (Grid 12) := box27034_2_gram204_leftRows.map Grid.ofRows
private theorem box27034_2_gram204_left_eq : splitChild? row27034Orientation.signs box27034_2_gram204_run0 0 0 0 11 (37967376557969) false = box27034_2_gram204_left := by decide +kernel

private def box27034_2_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram204_run0 0 0 0 11 (37967376557969) true).map Grid.toRows)
private def box27034_2_gram204_right : Option (Grid 12) := box27034_2_gram204_rightRows.map Grid.ofRows
private theorem box27034_2_gram204_right_eq : splitChild? row27034Orientation.signs box27034_2_gram204_run0 0 0 0 11 (37967376557969) true = box27034_2_gram204_right := by decide +kernel

private def box27034_2_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram204_left.bind (run row27034Orientation.signs 2 0xb260b410))).map Grid.toRows)
private def box27034_2_gram205_run0 : Option (Grid 12) := box27034_2_gram205_run0Rows.map Grid.ofRows
private theorem box27034_2_gram205_run0_eq : (box27034_2_gram204_left.bind (run row27034Orientation.signs 2 0xb260b410)) = box27034_2_gram205_run0 := by decide +kernel

private theorem box27034_2_gram205_run : box27034_2_gram204_left.bind (run row27034Orientation.signs 2 0xb260b410) = box27034_2_gram205_run0 :=
  box27034_2_gram205_run0_eq

private def box27034_2_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram205_run0 0 0 4 6 (-133967693008528) false).map Grid.toRows)
private def box27034_2_gram205_left : Option (Grid 12) := box27034_2_gram205_leftRows.map Grid.ofRows
private theorem box27034_2_gram205_left_eq : splitChild? row27034Orientation.signs box27034_2_gram205_run0 0 0 4 6 (-133967693008528) false = box27034_2_gram205_left := by decide +kernel

private def box27034_2_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram205_run0 0 0 4 6 (-133967693008528) true).map Grid.toRows)
private def box27034_2_gram205_right : Option (Grid 12) := box27034_2_gram205_rightRows.map Grid.ofRows
private theorem box27034_2_gram205_right_eq : splitChild? row27034Orientation.signs box27034_2_gram205_run0 0 0 4 6 (-133967693008528) true = box27034_2_gram205_right := by decide +kernel

private def box27034_2_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram205_left.bind (run row27034Orientation.signs 7 0x6420429692b6b96442b0b496b460))).map Grid.toRows)
private def box27034_2_gram206_run0 : Option (Grid 12) := box27034_2_gram206_run0Rows.map Grid.ofRows
private theorem box27034_2_gram206_run0_eq : (box27034_2_gram205_left.bind (run row27034Orientation.signs 7 0x6420429692b6b96442b0b496b460)) = box27034_2_gram206_run0 := by decide +kernel

private theorem box27034_2_gram206_run : box27034_2_gram205_left.bind (run row27034Orientation.signs 7 0x6420429692b6b96442b0b496b460) = box27034_2_gram206_run0 :=
  box27034_2_gram206_run0_eq

def box27034_2_gram206 : Tree 12 := .close 7 0x6420429692b6b96442b0b496b460
private theorem box27034_2_gram206_checked : box27034_2_gram206.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram205_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram206_run (by decide +kernel)

private def box27034_2_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram205_right.bind (run row27034Orientation.signs 10 0xb09490649062604292b64296b964926442b0b460))).map Grid.toRows)
private def box27034_2_gram207_run0 : Option (Grid 12) := box27034_2_gram207_run0Rows.map Grid.ofRows
private theorem box27034_2_gram207_run0_eq : (box27034_2_gram205_right.bind (run row27034Orientation.signs 10 0xb09490649062604292b64296b964926442b0b460)) = box27034_2_gram207_run0 := by decide +kernel

private theorem box27034_2_gram207_run : box27034_2_gram205_right.bind (run row27034Orientation.signs 10 0xb09490649062604292b64296b964926442b0b460) = box27034_2_gram207_run0 :=
  box27034_2_gram207_run0_eq

def box27034_2_gram207 : Tree 12 := .close 10 0xb09490649062604292b64296b964926442b0b460
private theorem box27034_2_gram207_checked : box27034_2_gram207.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram205_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram207_run (by decide +kernel)

def box27034_2_gram205 : Tree 12 := .split 2 0xb260b410 4 6 (-133967693008528) box27034_2_gram206 box27034_2_gram207
private theorem box27034_2_gram205_checked : box27034_2_gram205.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram204_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram205_run box27034_2_gram205_left_eq box27034_2_gram205_right_eq box27034_2_gram206_checked box27034_2_gram207_checked

private def box27034_2_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram204_right.bind (run row27034Orientation.signs 6 0x42b0421021b0b260b140b410))).map Grid.toRows)
private def box27034_2_gram208_run0 : Option (Grid 12) := box27034_2_gram208_run0Rows.map Grid.ofRows
private theorem box27034_2_gram208_run0_eq : (box27034_2_gram204_right.bind (run row27034Orientation.signs 6 0x42b0421021b0b260b140b410)) = box27034_2_gram208_run0 := by decide +kernel

private theorem box27034_2_gram208_run : box27034_2_gram204_right.bind (run row27034Orientation.signs 6 0x42b0421021b0b260b140b410) = box27034_2_gram208_run0 :=
  box27034_2_gram208_run0_eq

private def box27034_2_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram208_run0 0 0 4 6 (-133967693008528) false).map Grid.toRows)
private def box27034_2_gram208_left : Option (Grid 12) := box27034_2_gram208_leftRows.map Grid.ofRows
private theorem box27034_2_gram208_left_eq : splitChild? row27034Orientation.signs box27034_2_gram208_run0 0 0 4 6 (-133967693008528) false = box27034_2_gram208_left := by decide +kernel

private def box27034_2_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram208_run0 0 0 4 6 (-133967693008528) true).map Grid.toRows)
private def box27034_2_gram208_right : Option (Grid 12) := box27034_2_gram208_rightRows.map Grid.ofRows
private theorem box27034_2_gram208_right_eq : splitChild? row27034Orientation.signs box27034_2_gram208_run0 0 0 4 6 (-133967693008528) true = box27034_2_gram208_right := by decide +kernel

private def box27034_2_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram208_left.bind (run row27034Orientation.signs 17 0x64204296923121b0b140b4204296923191433210936421b0b140b496639442606340))).map Grid.toRows)
private def box27034_2_gram209_run0 : Option (Grid 12) := box27034_2_gram209_run0Rows.map Grid.ofRows
private theorem box27034_2_gram209_run0_eq : (box27034_2_gram208_left.bind (run row27034Orientation.signs 17 0x64204296923121b0b140b4204296923191433210936421b0b140b496639442606340)) = box27034_2_gram209_run0 := by decide +kernel

private theorem box27034_2_gram209_run : box27034_2_gram208_left.bind (run row27034Orientation.signs 17 0x64204296923121b0b140b4204296923191433210936421b0b140b496639442606340) = box27034_2_gram209_run0 :=
  box27034_2_gram209_run0_eq

def box27034_2_gram209 : Tree 12 := .close 17 0x64204296923121b0b140b4204296923191433210936421b0b140b496639442606340
private theorem box27034_2_gram209_checked : box27034_2_gram209.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram208_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram209_run (by decide +kernel)

private def box27034_2_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram208_right.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_2_gram210_run0 : Option (Grid 12) := box27034_2_gram210_run0Rows.map Grid.ofRows
private theorem box27034_2_gram210_run0_eq : (box27034_2_gram208_right.bind (run row27034Orientation.signs 1 0x4296)) = box27034_2_gram210_run0 := by decide +kernel

private theorem box27034_2_gram210_run : box27034_2_gram208_right.bind (run row27034Orientation.signs 1 0x4296) = box27034_2_gram210_run0 :=
  box27034_2_gram210_run0_eq

private def box27034_2_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram210_run0 0 0 0 6 (133967693008527) false).map Grid.toRows)
private def box27034_2_gram210_left : Option (Grid 12) := box27034_2_gram210_leftRows.map Grid.ofRows
private theorem box27034_2_gram210_left_eq : splitChild? row27034Orientation.signs box27034_2_gram210_run0 0 0 0 6 (133967693008527) false = box27034_2_gram210_left := by decide +kernel

private def box27034_2_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram210_run0 0 0 0 6 (133967693008527) true).map Grid.toRows)
private def box27034_2_gram210_right : Option (Grid 12) := box27034_2_gram210_rightRows.map Grid.ofRows
private theorem box27034_2_gram210_right_eq : splitChild? row27034Orientation.signs box27034_2_gram210_run0 0 0 0 6 (133967693008527) true = box27034_2_gram210_right := by decide +kernel

private def box27034_2_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram210_left.bind (run row27034Orientation.signs 6 0xb294b964926442b0b460b260))).map Grid.toRows)
private def box27034_2_gram211_run0 : Option (Grid 12) := box27034_2_gram211_run0Rows.map Grid.ofRows
private theorem box27034_2_gram211_run0_eq : (box27034_2_gram210_left.bind (run row27034Orientation.signs 6 0xb294b964926442b0b460b260)) = box27034_2_gram211_run0 := by decide +kernel

private theorem box27034_2_gram211_run : box27034_2_gram210_left.bind (run row27034Orientation.signs 6 0xb294b964926442b0b460b260) = box27034_2_gram211_run0 :=
  box27034_2_gram211_run0_eq

def box27034_2_gram211 : Tree 12 := .close 6 0xb294b964926442b0b460b260
private theorem box27034_2_gram211_checked : box27034_2_gram211.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram210_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram211_run (by decide +kernel)

private def box27034_2_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram210_right.bind (run row27034Orientation.signs 6 0x92769264764242b0b460b260))).map Grid.toRows)
private def box27034_2_gram212_run0 : Option (Grid 12) := box27034_2_gram212_run0Rows.map Grid.ofRows
private theorem box27034_2_gram212_run0_eq : (box27034_2_gram210_right.bind (run row27034Orientation.signs 6 0x92769264764242b0b460b260)) = box27034_2_gram212_run0 := by decide +kernel

private theorem box27034_2_gram212_run : box27034_2_gram210_right.bind (run row27034Orientation.signs 6 0x92769264764242b0b460b260) = box27034_2_gram212_run0 :=
  box27034_2_gram212_run0_eq

def box27034_2_gram212 : Tree 12 := .close 6 0x92769264764242b0b460b260
private theorem box27034_2_gram212_checked : box27034_2_gram212.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram210_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram212_run (by decide +kernel)

def box27034_2_gram210 : Tree 12 := .split 1 0x4296 0 6 (133967693008527) box27034_2_gram211 box27034_2_gram212
private theorem box27034_2_gram210_checked : box27034_2_gram210.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram208_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram210_run box27034_2_gram210_left_eq box27034_2_gram210_right_eq box27034_2_gram211_checked box27034_2_gram212_checked

def box27034_2_gram208 : Tree 12 := .split 6 0x42b0421021b0b260b140b410 4 6 (-133967693008528) box27034_2_gram209 box27034_2_gram210
private theorem box27034_2_gram208_checked : box27034_2_gram208.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram204_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram208_run box27034_2_gram208_left_eq box27034_2_gram208_right_eq box27034_2_gram209_checked box27034_2_gram210_checked

def box27034_2_gram204 : Tree 12 := .split 1 0x4296 0 11 (37967376557969) box27034_2_gram205 box27034_2_gram208
private theorem box27034_2_gram204_checked : box27034_2_gram204.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram188_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram204_run box27034_2_gram204_left_eq box27034_2_gram204_right_eq box27034_2_gram205_checked box27034_2_gram208_checked

def box27034_2_gram188 : Tree 12 := .split 1 0x9062 4 6 (-157610525625456) box27034_2_gram189 box27034_2_gram204
private theorem box27034_2_gram188_checked : box27034_2_gram188.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram187_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram188_run box27034_2_gram188_left_eq box27034_2_gram188_right_eq box27034_2_gram189_checked box27034_2_gram204_checked

private def box27034_2_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram187_right.bind (run row27034Orientation.signs 3 0xb140b4606120))).map Grid.toRows)
private def box27034_2_gram213_run0 : Option (Grid 12) := box27034_2_gram213_run0Rows.map Grid.ofRows
private theorem box27034_2_gram213_run0_eq : (box27034_2_gram187_right.bind (run row27034Orientation.signs 3 0xb140b4606120)) = box27034_2_gram213_run0 := by decide +kernel

private theorem box27034_2_gram213_run : box27034_2_gram187_right.bind (run row27034Orientation.signs 3 0xb140b4606120) = box27034_2_gram213_run0 :=
  box27034_2_gram213_run0_eq

private def box27034_2_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram213_run0 0 0 4 6 (-157610525625456) false).map Grid.toRows)
private def box27034_2_gram213_left : Option (Grid 12) := box27034_2_gram213_leftRows.map Grid.ofRows
private theorem box27034_2_gram213_left_eq : splitChild? row27034Orientation.signs box27034_2_gram213_run0 0 0 4 6 (-157610525625456) false = box27034_2_gram213_left := by decide +kernel

private def box27034_2_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram213_run0 0 0 4 6 (-157610525625456) true).map Grid.toRows)
private def box27034_2_gram213_right : Option (Grid 12) := box27034_2_gram213_rightRows.map Grid.ofRows
private theorem box27034_2_gram213_right_eq : splitChild? row27034Orientation.signs box27034_2_gram213_run0 0 0 4 6 (-157610525625456) true = box27034_2_gram213_right := by decide +kernel

private def box27034_2_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram213_left.bind (run row27034Orientation.signs 32 0x92b6b96360b2b26121b0b1406140b3106310936460b2b062b26121b0b460b1406140631060b2b062b26121b0b460b140614060b2b261b4602160b140614060b2b062b2612160b14061406394b460))).map Grid.toRows)
private def box27034_2_gram214_run0 : Option (Grid 12) := box27034_2_gram214_run0Rows.map Grid.ofRows
private theorem box27034_2_gram214_run0_eq : (box27034_2_gram213_left.bind (run row27034Orientation.signs 32 0x92b6b96360b2b26121b0b1406140b3106310936460b2b062b26121b0b460b1406140631060b2b062b26121b0b460b140614060b2b261b4602160b140614060b2b062b2612160b14061406394b460)) = box27034_2_gram214_run0 := by decide +kernel

private def box27034_2_gram214_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram214_run0.bind (run row27034Orientation.signs 7 0x92b6b96360b2b26121b0b1406140))).map Grid.toRows)
private def box27034_2_gram214_run32 : Option (Grid 12) := box27034_2_gram214_run32Rows.map Grid.ofRows
private theorem box27034_2_gram214_run32_eq : (box27034_2_gram214_run0.bind (run row27034Orientation.signs 7 0x92b6b96360b2b26121b0b1406140)) = box27034_2_gram214_run32 := by decide +kernel

private theorem box27034_2_gram214_run : box27034_2_gram213_left.bind (run row27034Orientation.signs 39 0x92b6b96360b2b26121b0b1406140b3106310936460b2b062b26121b0b460b1406140631060b2b062b26121b0b460b140614060b2b261b4602160b140614060b2b062b2612160b14061406394b460) = box27034_2_gram214_run32 :=
  run_from_eq row27034Orientation.signs 32 7 0x92b6b96360b2b26121b0b1406140b3106310936460b2b062b26121b0b460b1406140631060b2b062b26121b0b460b140614060b2b261b4602160b140614060b2b062b2612160b14061406394b460 box27034_2_gram214_run0_eq (box27034_2_gram214_run32_eq)

private def box27034_2_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram214_run32 0 0 4 6 (-181253358242384) false).map Grid.toRows)
private def box27034_2_gram214_left : Option (Grid 12) := box27034_2_gram214_leftRows.map Grid.ofRows
private theorem box27034_2_gram214_left_eq : splitChild? row27034Orientation.signs box27034_2_gram214_run32 0 0 4 6 (-181253358242384) false = box27034_2_gram214_left := by decide +kernel

private def box27034_2_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram214_run32 0 0 4 6 (-181253358242384) true).map Grid.toRows)
private def box27034_2_gram214_right : Option (Grid 12) := box27034_2_gram214_rightRows.map Grid.ofRows
private theorem box27034_2_gram214_right_eq : splitChild? row27034Orientation.signs box27034_2_gram214_run32 0 0 4 6 (-181253358242384) true = box27034_2_gram214_right := by decide +kernel

private def box27034_2_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram214_left.bind (run row27034Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27034_2_gram215_run0 : Option (Grid 12) := box27034_2_gram215_run0Rows.map Grid.ofRows
private theorem box27034_2_gram215_run0_eq : (box27034_2_gram214_left.bind (run row27034Orientation.signs 1 0x6041)) = box27034_2_gram215_run0 := by decide +kernel

private theorem box27034_2_gram215_run : box27034_2_gram214_left.bind (run row27034Orientation.signs 1 0x6041) = box27034_2_gram215_run0 :=
  box27034_2_gram215_run0_eq

def box27034_2_gram215 : Tree 12 := .close 1 0x6041
private theorem box27034_2_gram215_checked : box27034_2_gram215.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram214_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram215_run (by decide +kernel)

private def box27034_2_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram214_right.bind (run row27034Orientation.signs 19 0x42303210429632969364423192b092b6429690b4b9649063b0629062b26121b0b4606140b410))).map Grid.toRows)
private def box27034_2_gram216_run0 : Option (Grid 12) := box27034_2_gram216_run0Rows.map Grid.ofRows
private theorem box27034_2_gram216_run0_eq : (box27034_2_gram214_right.bind (run row27034Orientation.signs 19 0x42303210429632969364423192b092b6429690b4b9649063b0629062b26121b0b4606140b410)) = box27034_2_gram216_run0 := by decide +kernel

private theorem box27034_2_gram216_run : box27034_2_gram214_right.bind (run row27034Orientation.signs 19 0x42303210429632969364423192b092b6429690b4b9649063b0629062b26121b0b4606140b410) = box27034_2_gram216_run0 :=
  box27034_2_gram216_run0_eq

def box27034_2_gram216 : Tree 12 := .close 19 0x42303210429632969364423192b092b6429690b4b9649063b0629062b26121b0b4606140b410
private theorem box27034_2_gram216_checked : box27034_2_gram216.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram214_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram216_run (by decide +kernel)

def box27034_2_gram214 : Tree 12 := .split 39 0x92b6b96360b2b26121b0b1406140b3106310936460b2b062b26121b0b460b1406140631060b2b062b26121b0b460b140614060b2b261b4602160b140614060b2b062b2612160b14061406394b460 4 6 (-181253358242384) box27034_2_gram215 box27034_2_gram216
private theorem box27034_2_gram214_checked : box27034_2_gram214.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram213_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram214_run box27034_2_gram214_left_eq box27034_2_gram214_right_eq box27034_2_gram215_checked box27034_2_gram216_checked

private theorem box27034_2_gram217_run : box27034_2_gram213_right.bind (run row27034Orientation.signs 0 0x0) = box27034_2_gram213_right :=
  run_from_zero row27034Orientation.signs 0 box27034_2_gram213_right

private def box27034_2_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram213_right 0 0 0 6 (181253358242383) false).map Grid.toRows)
private def box27034_2_gram217_left : Option (Grid 12) := box27034_2_gram217_leftRows.map Grid.ofRows
private theorem box27034_2_gram217_left_eq : splitChild? row27034Orientation.signs box27034_2_gram213_right 0 0 0 6 (181253358242383) false = box27034_2_gram217_left := by decide +kernel

private def box27034_2_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram213_right 0 0 0 6 (181253358242383) true).map Grid.toRows)
private def box27034_2_gram217_right : Option (Grid 12) := box27034_2_gram217_rightRows.map Grid.ofRows
private theorem box27034_2_gram217_right_eq : splitChild? row27034Orientation.signs box27034_2_gram213_right 0 0 0 6 (181253358242383) true = box27034_2_gram217_right := by decide +kernel

private def box27034_2_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram217_left.bind (run row27034Orientation.signs 6 0x42b063104210b26021606140))).map Grid.toRows)
private def box27034_2_gram218_run0 : Option (Grid 12) := box27034_2_gram218_run0Rows.map Grid.ofRows
private theorem box27034_2_gram218_run0_eq : (box27034_2_gram217_left.bind (run row27034Orientation.signs 6 0x42b063104210b26021606140)) = box27034_2_gram218_run0 := by decide +kernel

private theorem box27034_2_gram218_run : box27034_2_gram217_left.bind (run row27034Orientation.signs 6 0x42b063104210b26021606140) = box27034_2_gram218_run0 :=
  box27034_2_gram218_run0_eq

private def box27034_2_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram218_run0 0 0 4 6 (-133967693008528) false).map Grid.toRows)
private def box27034_2_gram218_left : Option (Grid 12) := box27034_2_gram218_leftRows.map Grid.ofRows
private theorem box27034_2_gram218_left_eq : splitChild? row27034Orientation.signs box27034_2_gram218_run0 0 0 4 6 (-133967693008528) false = box27034_2_gram218_left := by decide +kernel

private def box27034_2_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram218_run0 0 0 4 6 (-133967693008528) true).map Grid.toRows)
private def box27034_2_gram218_right : Option (Grid 12) := box27034_2_gram218_rightRows.map Grid.ofRows
private theorem box27034_2_gram218_right_eq : splitChild? row27034Orientation.signs box27034_2_gram218_run0 0 0 4 6 (-133967693008528) true = box27034_2_gram218_right := by decide +kernel

private def box27034_2_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram218_left.bind (run row27034Orientation.signs 13 0x6240429692319364914363403210639493644260216063406140))).map Grid.toRows)
private def box27034_2_gram219_run0 : Option (Grid 12) := box27034_2_gram219_run0Rows.map Grid.ofRows
private theorem box27034_2_gram219_run0_eq : (box27034_2_gram218_left.bind (run row27034Orientation.signs 13 0x6240429692319364914363403210639493644260216063406140)) = box27034_2_gram219_run0 := by decide +kernel

private theorem box27034_2_gram219_run : box27034_2_gram218_left.bind (run row27034Orientation.signs 13 0x6240429692319364914363403210639493644260216063406140) = box27034_2_gram219_run0 :=
  box27034_2_gram219_run0_eq

def box27034_2_gram219 : Tree 12 := .close 13 0x6240429692319364914363403210639493644260216063406140
private theorem box27034_2_gram219_checked : box27034_2_gram219.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram218_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram219_run (by decide +kernel)

private def box27034_2_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram218_right.bind (run row27034Orientation.signs 8 0x42969231321093649164426063406140))).map Grid.toRows)
private def box27034_2_gram220_run0 : Option (Grid 12) := box27034_2_gram220_run0Rows.map Grid.ofRows
private theorem box27034_2_gram220_run0_eq : (box27034_2_gram218_right.bind (run row27034Orientation.signs 8 0x42969231321093649164426063406140)) = box27034_2_gram220_run0 := by decide +kernel

private theorem box27034_2_gram220_run : box27034_2_gram218_right.bind (run row27034Orientation.signs 8 0x42969231321093649164426063406140) = box27034_2_gram220_run0 :=
  box27034_2_gram220_run0_eq

def box27034_2_gram220 : Tree 12 := .close 8 0x42969231321093649164426063406140
private theorem box27034_2_gram220_checked : box27034_2_gram220.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram218_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram220_run (by decide +kernel)

def box27034_2_gram218 : Tree 12 := .split 6 0x42b063104210b26021606140 4 6 (-133967693008528) box27034_2_gram219 box27034_2_gram220
private theorem box27034_2_gram218_checked : box27034_2_gram218.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram217_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram218_run box27034_2_gram218_left_eq box27034_2_gram218_right_eq box27034_2_gram219_checked box27034_2_gram220_checked

private def box27034_2_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram217_right.bind (run row27034Orientation.signs 25 0x429692b3b963423121b0b260b160b31063103210936460b2b06221b0b260b1406140631060b2b062b261b460216061406120))).map Grid.toRows)
private def box27034_2_gram221_run0 : Option (Grid 12) := box27034_2_gram221_run0Rows.map Grid.ofRows
private theorem box27034_2_gram221_run0_eq : (box27034_2_gram217_right.bind (run row27034Orientation.signs 25 0x429692b3b963423121b0b260b160b31063103210936460b2b06221b0b260b1406140631060b2b062b261b460216061406120)) = box27034_2_gram221_run0 := by decide +kernel

private theorem box27034_2_gram221_run : box27034_2_gram217_right.bind (run row27034Orientation.signs 25 0x429692b3b963423121b0b260b160b31063103210936460b2b06221b0b260b1406140631060b2b062b261b460216061406120) = box27034_2_gram221_run0 :=
  box27034_2_gram221_run0_eq

def box27034_2_gram221 : Tree 12 := .close 25 0x429692b3b963423121b0b260b160b31063103210936460b2b06221b0b260b1406140631060b2b062b261b460216061406120
private theorem box27034_2_gram221_checked : box27034_2_gram221.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram217_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram221_run (by decide +kernel)

def box27034_2_gram217 : Tree 12 := .split 0 0x0 0 6 (181253358242383) box27034_2_gram218 box27034_2_gram221
private theorem box27034_2_gram217_checked : box27034_2_gram217.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram213_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram217_run box27034_2_gram217_left_eq box27034_2_gram217_right_eq box27034_2_gram218_checked box27034_2_gram221_checked

def box27034_2_gram213 : Tree 12 := .split 3 0xb140b4606120 4 6 (-157610525625456) box27034_2_gram214 box27034_2_gram217
private theorem box27034_2_gram213_checked : box27034_2_gram213.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram187_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram213_run box27034_2_gram213_left_eq box27034_2_gram213_right_eq box27034_2_gram214_checked box27034_2_gram217_checked

def box27034_2_gram187 : Tree 12 := .split 0 0x0 0 6 (157610525625455) box27034_2_gram188 box27034_2_gram213
private theorem box27034_2_gram187_checked : box27034_2_gram187.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram186_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram187_run box27034_2_gram187_left_eq box27034_2_gram187_right_eq box27034_2_gram188_checked box27034_2_gram213_checked

private theorem box27034_2_gram222_run : box27034_2_gram186_right.bind (run row27034Orientation.signs 0 0x0) = box27034_2_gram186_right :=
  run_from_zero row27034Orientation.signs 0 box27034_2_gram186_right

private def box27034_2_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram186_right 0 0 0 6 (157610525625455) false).map Grid.toRows)
private def box27034_2_gram222_left : Option (Grid 12) := box27034_2_gram222_leftRows.map Grid.ofRows
private theorem box27034_2_gram222_left_eq : splitChild? row27034Orientation.signs box27034_2_gram186_right 0 0 0 6 (157610525625455) false = box27034_2_gram222_left := by decide +kernel

private def box27034_2_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram186_right 0 0 0 6 (157610525625455) true).map Grid.toRows)
private def box27034_2_gram222_right : Option (Grid 12) := box27034_2_gram222_rightRows.map Grid.ofRows
private theorem box27034_2_gram222_right_eq : splitChild? row27034Orientation.signs box27034_2_gram186_right 0 0 0 6 (157610525625455) true = box27034_2_gram222_right := by decide +kernel

private theorem box27034_2_gram223_run : box27034_2_gram222_left.bind (run row27034Orientation.signs 0 0x0) = box27034_2_gram222_left :=
  run_from_zero row27034Orientation.signs 0 box27034_2_gram222_left

private def box27034_2_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram222_left 0 0 4 6 (-157610525625456) false).map Grid.toRows)
private def box27034_2_gram223_left : Option (Grid 12) := box27034_2_gram223_leftRows.map Grid.ofRows
private theorem box27034_2_gram223_left_eq : splitChild? row27034Orientation.signs box27034_2_gram222_left 0 0 4 6 (-157610525625456) false = box27034_2_gram223_left := by decide +kernel

private def box27034_2_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram222_left 0 0 4 6 (-157610525625456) true).map Grid.toRows)
private def box27034_2_gram223_right : Option (Grid 12) := box27034_2_gram223_rightRows.map Grid.ofRows
private theorem box27034_2_gram223_right_eq : splitChild? row27034Orientation.signs box27034_2_gram222_left 0 0 4 6 (-157610525625456) true = box27034_2_gram223_right := by decide +kernel

private def box27034_2_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram223_left.bind (run row27034Orientation.signs 3 0xb49642966394))).map Grid.toRows)
private def box27034_2_gram224_run0 : Option (Grid 12) := box27034_2_gram224_run0Rows.map Grid.ofRows
private theorem box27034_2_gram224_run0_eq : (box27034_2_gram223_left.bind (run row27034Orientation.signs 3 0xb49642966394)) = box27034_2_gram224_run0 := by decide +kernel

private theorem box27034_2_gram224_run : box27034_2_gram223_left.bind (run row27034Orientation.signs 3 0xb49642966394) = box27034_2_gram224_run0 :=
  box27034_2_gram224_run0_eq

private def box27034_2_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram224_run0 0 0 0 11 (85661323501209) false).map Grid.toRows)
private def box27034_2_gram224_left : Option (Grid 12) := box27034_2_gram224_leftRows.map Grid.ofRows
private theorem box27034_2_gram224_left_eq : splitChild? row27034Orientation.signs box27034_2_gram224_run0 0 0 0 11 (85661323501209) false = box27034_2_gram224_left := by decide +kernel

private def box27034_2_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram224_run0 0 0 0 11 (85661323501209) true).map Grid.toRows)
private def box27034_2_gram224_right : Option (Grid 12) := box27034_2_gram224_rightRows.map Grid.ofRows
private theorem box27034_2_gram224_right_eq : splitChild? row27034Orientation.signs box27034_2_gram224_run0 0 0 0 11 (85661323501209) true = box27034_2_gram224_right := by decide +kernel

private def box27034_2_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram224_left.bind (run row27034Orientation.signs 2 0xb140b310))).map Grid.toRows)
private def box27034_2_gram225_run0 : Option (Grid 12) := box27034_2_gram225_run0Rows.map Grid.ofRows
private theorem box27034_2_gram225_run0_eq : (box27034_2_gram224_left.bind (run row27034Orientation.signs 2 0xb140b310)) = box27034_2_gram225_run0 := by decide +kernel

private theorem box27034_2_gram225_run : box27034_2_gram224_left.bind (run row27034Orientation.signs 2 0xb140b310) = box27034_2_gram225_run0 :=
  box27034_2_gram225_run0_eq

private def box27034_2_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram225_run0 0 0 0 6 (133967693008527) false).map Grid.toRows)
private def box27034_2_gram225_left : Option (Grid 12) := box27034_2_gram225_leftRows.map Grid.ofRows
private theorem box27034_2_gram225_left_eq : splitChild? row27034Orientation.signs box27034_2_gram225_run0 0 0 0 6 (133967693008527) false = box27034_2_gram225_left := by decide +kernel

private def box27034_2_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram225_run0 0 0 0 6 (133967693008527) true).map Grid.toRows)
private def box27034_2_gram225_right : Option (Grid 12) := box27034_2_gram225_rightRows.map Grid.ofRows
private theorem box27034_2_gram225_right_eq : splitChild? row27034Orientation.signs box27034_2_gram225_run0 0 0 0 6 (133967693008527) true = box27034_2_gram225_right := by decide +kernel

private def box27034_2_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram225_left.bind (run row27034Orientation.signs 3 0x9364b2606340))).map Grid.toRows)
private def box27034_2_gram226_run0 : Option (Grid 12) := box27034_2_gram226_run0Rows.map Grid.ofRows
private theorem box27034_2_gram226_run0_eq : (box27034_2_gram225_left.bind (run row27034Orientation.signs 3 0x9364b2606340)) = box27034_2_gram226_run0 := by decide +kernel

private theorem box27034_2_gram226_run : box27034_2_gram225_left.bind (run row27034Orientation.signs 3 0x9364b2606340) = box27034_2_gram226_run0 :=
  box27034_2_gram226_run0_eq

private def box27034_2_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram226_run0 0 0 4 6 (-181253358242384) false).map Grid.toRows)
private def box27034_2_gram226_left : Option (Grid 12) := box27034_2_gram226_leftRows.map Grid.ofRows
private theorem box27034_2_gram226_left_eq : splitChild? row27034Orientation.signs box27034_2_gram226_run0 0 0 4 6 (-181253358242384) false = box27034_2_gram226_left := by decide +kernel

private def box27034_2_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram226_run0 0 0 4 6 (-181253358242384) true).map Grid.toRows)
private def box27034_2_gram226_right : Option (Grid 12) := box27034_2_gram226_rightRows.map Grid.ofRows
private theorem box27034_2_gram226_right_eq : splitChild? row27034Orientation.signs box27034_2_gram226_run0 0 0 4 6 (-181253358242384) true = box27034_2_gram226_right := by decide +kernel

private def box27034_2_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram226_left.bind (run row27034Orientation.signs 11 0x429692b3b9634231b3103210936421b0b140b4966394))).map Grid.toRows)
private def box27034_2_gram227_run0 : Option (Grid 12) := box27034_2_gram227_run0Rows.map Grid.ofRows
private theorem box27034_2_gram227_run0_eq : (box27034_2_gram226_left.bind (run row27034Orientation.signs 11 0x429692b3b9634231b3103210936421b0b140b4966394)) = box27034_2_gram227_run0 := by decide +kernel

private theorem box27034_2_gram227_run : box27034_2_gram226_left.bind (run row27034Orientation.signs 11 0x429692b3b9634231b3103210936421b0b140b4966394) = box27034_2_gram227_run0 :=
  box27034_2_gram227_run0_eq

def box27034_2_gram227 : Tree 12 := .close 11 0x429692b3b9634231b3103210936421b0b140b4966394
private theorem box27034_2_gram227_checked : box27034_2_gram227.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram226_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram227_run (by decide +kernel)

private def box27034_2_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram226_right.bind (run row27034Orientation.signs 17 0x609490649053904390629541504154b0b460b41092b69364b96350b1b16063406140))).map Grid.toRows)
private def box27034_2_gram228_run0 : Option (Grid 12) := box27034_2_gram228_run0Rows.map Grid.ofRows
private theorem box27034_2_gram228_run0_eq : (box27034_2_gram226_right.bind (run row27034Orientation.signs 17 0x609490649053904390629541504154b0b460b41092b69364b96350b1b16063406140)) = box27034_2_gram228_run0 := by decide +kernel

private theorem box27034_2_gram228_run : box27034_2_gram226_right.bind (run row27034Orientation.signs 17 0x609490649053904390629541504154b0b460b41092b69364b96350b1b16063406140) = box27034_2_gram228_run0 :=
  box27034_2_gram228_run0_eq

def box27034_2_gram228 : Tree 12 := .close 17 0x609490649053904390629541504154b0b460b41092b69364b96350b1b16063406140
private theorem box27034_2_gram228_checked : box27034_2_gram228.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram226_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram228_run (by decide +kernel)

def box27034_2_gram226 : Tree 12 := .split 3 0x9364b2606340 4 6 (-181253358242384) box27034_2_gram227 box27034_2_gram228
private theorem box27034_2_gram226_checked : box27034_2_gram226.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram225_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram226_run box27034_2_gram226_left_eq box27034_2_gram226_right_eq box27034_2_gram227_checked box27034_2_gram228_checked

private def box27034_2_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram225_right.bind (run row27034Orientation.signs 9 0xb410b3104231b1203210936421b0b2606340))).map Grid.toRows)
private def box27034_2_gram229_run0 : Option (Grid 12) := box27034_2_gram229_run0Rows.map Grid.ofRows
private theorem box27034_2_gram229_run0_eq : (box27034_2_gram225_right.bind (run row27034Orientation.signs 9 0xb410b3104231b1203210936421b0b2606340)) = box27034_2_gram229_run0 := by decide +kernel

private theorem box27034_2_gram229_run : box27034_2_gram225_right.bind (run row27034Orientation.signs 9 0xb410b3104231b1203210936421b0b2606340) = box27034_2_gram229_run0 :=
  box27034_2_gram229_run0_eq

private def box27034_2_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram229_run0 0 0 4 6 (-181253358242384) false).map Grid.toRows)
private def box27034_2_gram229_left : Option (Grid 12) := box27034_2_gram229_leftRows.map Grid.ofRows
private theorem box27034_2_gram229_left_eq : splitChild? row27034Orientation.signs box27034_2_gram229_run0 0 0 4 6 (-181253358242384) false = box27034_2_gram229_left := by decide +kernel

private def box27034_2_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram229_run0 0 0 4 6 (-181253358242384) true).map Grid.toRows)
private def box27034_2_gram229_right : Option (Grid 12) := box27034_2_gram229_rightRows.map Grid.ofRows
private theorem box27034_2_gram229_right_eq : splitChild? row27034Orientation.signs box27034_2_gram229_run0 0 0 4 6 (-181253358242384) true = box27034_2_gram229_right := by decide +kernel

private def box27034_2_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram229_left.bind (run row27034Orientation.signs 13 0x429692b492b3b963423121b0b340b140b4964296936492b3b963))).map Grid.toRows)
private def box27034_2_gram230_run0 : Option (Grid 12) := box27034_2_gram230_run0Rows.map Grid.ofRows
private theorem box27034_2_gram230_run0_eq : (box27034_2_gram229_left.bind (run row27034Orientation.signs 13 0x429692b492b3b963423121b0b340b140b4964296936492b3b963)) = box27034_2_gram230_run0 := by decide +kernel

private theorem box27034_2_gram230_run : box27034_2_gram229_left.bind (run row27034Orientation.signs 13 0x429692b492b3b963423121b0b340b140b4964296936492b3b963) = box27034_2_gram230_run0 :=
  box27034_2_gram230_run0_eq

def box27034_2_gram230 : Tree 12 := .close 13 0x429692b492b3b963423121b0b340b140b4964296936492b3b963
private theorem box27034_2_gram230_checked : box27034_2_gram230.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram229_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram230_run (by decide +kernel)

private def box27034_2_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram229_right.bind (run row27034Orientation.signs 9 0x6294926492b3423121404296936492b3b963))).map Grid.toRows)
private def box27034_2_gram231_run0 : Option (Grid 12) := box27034_2_gram231_run0Rows.map Grid.ofRows
private theorem box27034_2_gram231_run0_eq : (box27034_2_gram229_right.bind (run row27034Orientation.signs 9 0x6294926492b3423121404296936492b3b963)) = box27034_2_gram231_run0 := by decide +kernel

private theorem box27034_2_gram231_run : box27034_2_gram229_right.bind (run row27034Orientation.signs 9 0x6294926492b3423121404296936492b3b963) = box27034_2_gram231_run0 :=
  box27034_2_gram231_run0_eq

def box27034_2_gram231 : Tree 12 := .close 9 0x6294926492b3423121404296936492b3b963
private theorem box27034_2_gram231_checked : box27034_2_gram231.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram229_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram231_run (by decide +kernel)

def box27034_2_gram229 : Tree 12 := .split 9 0xb410b3104231b1203210936421b0b2606340 4 6 (-181253358242384) box27034_2_gram230 box27034_2_gram231
private theorem box27034_2_gram229_checked : box27034_2_gram229.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram225_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram229_run box27034_2_gram229_left_eq box27034_2_gram229_right_eq box27034_2_gram230_checked box27034_2_gram231_checked

def box27034_2_gram225 : Tree 12 := .split 2 0xb140b310 0 6 (133967693008527) box27034_2_gram226 box27034_2_gram229
private theorem box27034_2_gram225_checked : box27034_2_gram225.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram224_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram225_run box27034_2_gram225_left_eq box27034_2_gram225_right_eq box27034_2_gram226_checked box27034_2_gram229_checked

private def box27034_2_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram224_right.bind (run row27034Orientation.signs 1 0xb140))).map Grid.toRows)
private def box27034_2_gram232_run0 : Option (Grid 12) := box27034_2_gram232_run0Rows.map Grid.ofRows
private theorem box27034_2_gram232_run0_eq : (box27034_2_gram224_right.bind (run row27034Orientation.signs 1 0xb140)) = box27034_2_gram232_run0 := by decide +kernel

private theorem box27034_2_gram232_run : box27034_2_gram224_right.bind (run row27034Orientation.signs 1 0xb140) = box27034_2_gram232_run0 :=
  box27034_2_gram232_run0_eq

private def box27034_2_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram232_run0 0 0 0 6 (133967693008527) false).map Grid.toRows)
private def box27034_2_gram232_left : Option (Grid 12) := box27034_2_gram232_leftRows.map Grid.ofRows
private theorem box27034_2_gram232_left_eq : splitChild? row27034Orientation.signs box27034_2_gram232_run0 0 0 0 6 (133967693008527) false = box27034_2_gram232_left := by decide +kernel

private def box27034_2_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram232_run0 0 0 0 6 (133967693008527) true).map Grid.toRows)
private def box27034_2_gram232_right : Option (Grid 12) := box27034_2_gram232_rightRows.map Grid.ofRows
private theorem box27034_2_gram232_right_eq : splitChild? row27034Orientation.signs box27034_2_gram232_run0 0 0 0 6 (133967693008527) true = box27034_2_gram232_right := by decide +kernel

private def box27034_2_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram232_left.bind (run row27034Orientation.signs 9 0x4231b410b310321021b0b1209364b2606340))).map Grid.toRows)
private def box27034_2_gram233_run0 : Option (Grid 12) := box27034_2_gram233_run0Rows.map Grid.ofRows
private theorem box27034_2_gram233_run0_eq : (box27034_2_gram232_left.bind (run row27034Orientation.signs 9 0x4231b410b310321021b0b1209364b2606340)) = box27034_2_gram233_run0 := by decide +kernel

private theorem box27034_2_gram233_run : box27034_2_gram232_left.bind (run row27034Orientation.signs 9 0x4231b410b310321021b0b1209364b2606340) = box27034_2_gram233_run0 :=
  box27034_2_gram233_run0_eq

private def box27034_2_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram233_run0 0 0 4 6 (-181253358242384) false).map Grid.toRows)
private def box27034_2_gram233_left : Option (Grid 12) := box27034_2_gram233_leftRows.map Grid.ofRows
private theorem box27034_2_gram233_left_eq : splitChild? row27034Orientation.signs box27034_2_gram233_run0 0 0 4 6 (-181253358242384) false = box27034_2_gram233_left := by decide +kernel

private def box27034_2_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram233_run0 0 0 4 6 (-181253358242384) true).map Grid.toRows)
private def box27034_2_gram233_right : Option (Grid 12) := box27034_2_gram233_rightRows.map Grid.ofRows
private theorem box27034_2_gram233_right_eq : splitChild? row27034Orientation.signs box27034_2_gram233_run0 0 0 4 6 (-181253358242384) true = box27034_2_gram233_right := by decide +kernel

private def box27034_2_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram233_left.bind (run row27034Orientation.signs 13 0x62406420429692b492b3b963b4964296936492b3b96342606340))).map Grid.toRows)
private def box27034_2_gram234_run0 : Option (Grid 12) := box27034_2_gram234_run0Rows.map Grid.ofRows
private theorem box27034_2_gram234_run0_eq : (box27034_2_gram233_left.bind (run row27034Orientation.signs 13 0x62406420429692b492b3b963b4964296936492b3b96342606340)) = box27034_2_gram234_run0 := by decide +kernel

private theorem box27034_2_gram234_run : box27034_2_gram233_left.bind (run row27034Orientation.signs 13 0x62406420429692b492b3b963b4964296936492b3b96342606340) = box27034_2_gram234_run0 :=
  box27034_2_gram234_run0_eq

def box27034_2_gram234 : Tree 12 := .close 13 0x62406420429692b492b3b963b4964296936492b3b96342606340
private theorem box27034_2_gram234_checked : box27034_2_gram234.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram233_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram234_run (by decide +kernel)

private def box27034_2_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram233_right.bind (run row27034Orientation.signs 6 0x6420429692b3b96342606340))).map Grid.toRows)
private def box27034_2_gram235_run0 : Option (Grid 12) := box27034_2_gram235_run0Rows.map Grid.ofRows
private theorem box27034_2_gram235_run0_eq : (box27034_2_gram233_right.bind (run row27034Orientation.signs 6 0x6420429692b3b96342606340)) = box27034_2_gram235_run0 := by decide +kernel

private theorem box27034_2_gram235_run : box27034_2_gram233_right.bind (run row27034Orientation.signs 6 0x6420429692b3b96342606340) = box27034_2_gram235_run0 :=
  box27034_2_gram235_run0_eq

def box27034_2_gram235 : Tree 12 := .close 6 0x6420429692b3b96342606340
private theorem box27034_2_gram235_checked : box27034_2_gram235.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram233_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram235_run (by decide +kernel)

def box27034_2_gram233 : Tree 12 := .split 9 0x4231b410b310321021b0b1209364b2606340 4 6 (-181253358242384) box27034_2_gram234 box27034_2_gram235
private theorem box27034_2_gram233_checked : box27034_2_gram233.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram232_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram233_run box27034_2_gram233_left_eq box27034_2_gram233_right_eq box27034_2_gram234_checked box27034_2_gram235_checked

private def box27034_2_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram232_right.bind (run row27034Orientation.signs 20 0x42303210429692b432412140b420b410429692b3b9634231b3103210936421b0b260b16063406120))).map Grid.toRows)
private def box27034_2_gram236_run0 : Option (Grid 12) := box27034_2_gram236_run0Rows.map Grid.ofRows
private theorem box27034_2_gram236_run0_eq : (box27034_2_gram232_right.bind (run row27034Orientation.signs 20 0x42303210429692b432412140b420b410429692b3b9634231b3103210936421b0b260b16063406120)) = box27034_2_gram236_run0 := by decide +kernel

private theorem box27034_2_gram236_run : box27034_2_gram232_right.bind (run row27034Orientation.signs 20 0x42303210429692b432412140b420b410429692b3b9634231b3103210936421b0b260b16063406120) = box27034_2_gram236_run0 :=
  box27034_2_gram236_run0_eq

def box27034_2_gram236 : Tree 12 := .close 20 0x42303210429692b432412140b420b410429692b3b9634231b3103210936421b0b260b16063406120
private theorem box27034_2_gram236_checked : box27034_2_gram236.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram232_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram236_run (by decide +kernel)

def box27034_2_gram232 : Tree 12 := .split 1 0xb140 0 6 (133967693008527) box27034_2_gram233 box27034_2_gram236
private theorem box27034_2_gram232_checked : box27034_2_gram232.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram224_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram232_run box27034_2_gram232_left_eq box27034_2_gram232_right_eq box27034_2_gram233_checked box27034_2_gram236_checked

def box27034_2_gram224 : Tree 12 := .split 3 0xb49642966394 0 11 (85661323501209) box27034_2_gram225 box27034_2_gram232
private theorem box27034_2_gram224_checked : box27034_2_gram224.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram223_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram224_run box27034_2_gram224_left_eq box27034_2_gram224_right_eq box27034_2_gram225_checked box27034_2_gram232_checked

private theorem box27034_2_gram237_run : box27034_2_gram223_right.bind (run row27034Orientation.signs 0 0x0) = box27034_2_gram223_right :=
  run_from_zero row27034Orientation.signs 0 box27034_2_gram223_right

private def box27034_2_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram223_right 0 0 0 11 (85661323501209) false).map Grid.toRows)
private def box27034_2_gram237_left : Option (Grid 12) := box27034_2_gram237_leftRows.map Grid.ofRows
private theorem box27034_2_gram237_left_eq : splitChild? row27034Orientation.signs box27034_2_gram223_right 0 0 0 11 (85661323501209) false = box27034_2_gram237_left := by decide +kernel

private def box27034_2_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram223_right 0 0 0 11 (85661323501209) true).map Grid.toRows)
private def box27034_2_gram237_right : Option (Grid 12) := box27034_2_gram237_rightRows.map Grid.ofRows
private theorem box27034_2_gram237_right_eq : splitChild? row27034Orientation.signs box27034_2_gram223_right 0 0 0 11 (85661323501209) true = box27034_2_gram237_right := by decide +kernel

private def box27034_2_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram237_left.bind (run row27034Orientation.signs 7 0x42b04210321021b0b260b140b410))).map Grid.toRows)
private def box27034_2_gram238_run0 : Option (Grid 12) := box27034_2_gram238_run0Rows.map Grid.ofRows
private theorem box27034_2_gram238_run0_eq : (box27034_2_gram237_left.bind (run row27034Orientation.signs 7 0x42b04210321021b0b260b140b410)) = box27034_2_gram238_run0 := by decide +kernel

private theorem box27034_2_gram238_run : box27034_2_gram237_left.bind (run row27034Orientation.signs 7 0x42b04210321021b0b260b140b410) = box27034_2_gram238_run0 :=
  box27034_2_gram238_run0_eq

private def box27034_2_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram238_run0 0 0 4 6 (-133967693008528) false).map Grid.toRows)
private def box27034_2_gram238_left : Option (Grid 12) := box27034_2_gram238_leftRows.map Grid.ofRows
private theorem box27034_2_gram238_left_eq : splitChild? row27034Orientation.signs box27034_2_gram238_run0 0 0 4 6 (-133967693008528) false = box27034_2_gram238_left := by decide +kernel

private def box27034_2_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram238_run0 0 0 4 6 (-133967693008528) true).map Grid.toRows)
private def box27034_2_gram238_right : Option (Grid 12) := box27034_2_gram238_rightRows.map Grid.ofRows
private theorem box27034_2_gram238_right_eq : splitChild? row27034Orientation.signs box27034_2_gram238_run0 0 0 4 6 (-133967693008528) true = box27034_2_gram238_right := by decide +kernel

private def box27034_2_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram238_left.bind (run row27034Orientation.signs 13 0x406260424296923191433210936421b0b140b496639442606340))).map Grid.toRows)
private def box27034_2_gram239_run0 : Option (Grid 12) := box27034_2_gram239_run0Rows.map Grid.ofRows
private theorem box27034_2_gram239_run0_eq : (box27034_2_gram238_left.bind (run row27034Orientation.signs 13 0x406260424296923191433210936421b0b140b496639442606340)) = box27034_2_gram239_run0 := by decide +kernel

private theorem box27034_2_gram239_run : box27034_2_gram238_left.bind (run row27034Orientation.signs 13 0x406260424296923191433210936421b0b140b496639442606340) = box27034_2_gram239_run0 :=
  box27034_2_gram239_run0_eq

def box27034_2_gram239 : Tree 12 := .close 13 0x406260424296923191433210936421b0b140b496639442606340
private theorem box27034_2_gram239_checked : box27034_2_gram239.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram238_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram239_run (by decide +kernel)

private def box27034_2_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram238_right.bind (run row27034Orientation.signs 2 0x93646340))).map Grid.toRows)
private def box27034_2_gram240_run0 : Option (Grid 12) := box27034_2_gram240_run0Rows.map Grid.ofRows
private theorem box27034_2_gram240_run0_eq : (box27034_2_gram238_right.bind (run row27034Orientation.signs 2 0x93646340)) = box27034_2_gram240_run0 := by decide +kernel

private theorem box27034_2_gram240_run : box27034_2_gram238_right.bind (run row27034Orientation.signs 2 0x93646340) = box27034_2_gram240_run0 :=
  box27034_2_gram240_run0_eq

private def box27034_2_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram240_run0 0 0 0 6 (133967693008527) false).map Grid.toRows)
private def box27034_2_gram240_left : Option (Grid 12) := box27034_2_gram240_leftRows.map Grid.ofRows
private theorem box27034_2_gram240_left_eq : splitChild? row27034Orientation.signs box27034_2_gram240_run0 0 0 0 6 (133967693008527) false = box27034_2_gram240_left := by decide +kernel

private def box27034_2_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram240_run0 0 0 0 6 (133967693008527) true).map Grid.toRows)
private def box27034_2_gram240_right : Option (Grid 12) := box27034_2_gram240_rightRows.map Grid.ofRows
private theorem box27034_2_gram240_right_eq : splitChild? row27034Orientation.signs box27034_2_gram240_run0 0 0 0 6 (133967693008527) true = box27034_2_gram240_right := by decide +kernel

private def box27034_2_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram240_left.bind (run row27034Orientation.signs 6 0xb294b964926442b0b460b260))).map Grid.toRows)
private def box27034_2_gram241_run0 : Option (Grid 12) := box27034_2_gram241_run0Rows.map Grid.ofRows
private theorem box27034_2_gram241_run0_eq : (box27034_2_gram240_left.bind (run row27034Orientation.signs 6 0xb294b964926442b0b460b260)) = box27034_2_gram241_run0 := by decide +kernel

private theorem box27034_2_gram241_run : box27034_2_gram240_left.bind (run row27034Orientation.signs 6 0xb294b964926442b0b460b260) = box27034_2_gram241_run0 :=
  box27034_2_gram241_run0_eq

def box27034_2_gram241 : Tree 12 := .close 6 0xb294b964926442b0b460b260
private theorem box27034_2_gram241_checked : box27034_2_gram241.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram240_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram241_run (by decide +kernel)

private def box27034_2_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram240_right.bind (run row27034Orientation.signs 11 0x429692b3b963b321b2604260b1602160634061406120))).map Grid.toRows)
private def box27034_2_gram242_run0 : Option (Grid 12) := box27034_2_gram242_run0Rows.map Grid.ofRows
private theorem box27034_2_gram242_run0_eq : (box27034_2_gram240_right.bind (run row27034Orientation.signs 11 0x429692b3b963b321b2604260b1602160634061406120)) = box27034_2_gram242_run0 := by decide +kernel

private theorem box27034_2_gram242_run : box27034_2_gram240_right.bind (run row27034Orientation.signs 11 0x429692b3b963b321b2604260b1602160634061406120) = box27034_2_gram242_run0 :=
  box27034_2_gram242_run0_eq

def box27034_2_gram242 : Tree 12 := .close 11 0x429692b3b963b321b2604260b1602160634061406120
private theorem box27034_2_gram242_checked : box27034_2_gram242.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram240_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram242_run (by decide +kernel)

def box27034_2_gram240 : Tree 12 := .split 2 0x93646340 0 6 (133967693008527) box27034_2_gram241 box27034_2_gram242
private theorem box27034_2_gram240_checked : box27034_2_gram240.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram238_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram240_run box27034_2_gram240_left_eq box27034_2_gram240_right_eq box27034_2_gram241_checked box27034_2_gram242_checked

def box27034_2_gram238 : Tree 12 := .split 7 0x42b04210321021b0b260b140b410 4 6 (-133967693008528) box27034_2_gram239 box27034_2_gram240
private theorem box27034_2_gram238_checked : box27034_2_gram238.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram237_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram238_run box27034_2_gram238_left_eq box27034_2_gram238_right_eq box27034_2_gram239_checked box27034_2_gram240_checked

private def box27034_2_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram237_right.bind (run row27034Orientation.signs 6 0x42314210321021b0b260b310))).map Grid.toRows)
private def box27034_2_gram243_run0 : Option (Grid 12) := box27034_2_gram243_run0Rows.map Grid.ofRows
private theorem box27034_2_gram243_run0_eq : (box27034_2_gram237_right.bind (run row27034Orientation.signs 6 0x42314210321021b0b260b310)) = box27034_2_gram243_run0 := by decide +kernel

private theorem box27034_2_gram243_run : box27034_2_gram237_right.bind (run row27034Orientation.signs 6 0x42314210321021b0b260b310) = box27034_2_gram243_run0 :=
  box27034_2_gram243_run0_eq

private def box27034_2_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram243_run0 0 0 4 6 (-133967693008528) false).map Grid.toRows)
private def box27034_2_gram243_left : Option (Grid 12) := box27034_2_gram243_leftRows.map Grid.ofRows
private theorem box27034_2_gram243_left_eq : splitChild? row27034Orientation.signs box27034_2_gram243_run0 0 0 4 6 (-133967693008528) false = box27034_2_gram243_left := by decide +kernel

private def box27034_2_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram243_run0 0 0 4 6 (-133967693008528) true).map Grid.toRows)
private def box27034_2_gram243_right : Option (Grid 12) := box27034_2_gram243_rightRows.map Grid.ofRows
private theorem box27034_2_gram243_right_eq : splitChild? row27034Orientation.signs box27034_2_gram243_run0 0 0 4 6 (-133967693008528) true = box27034_2_gram243_right := by decide +kernel

private def box27034_2_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram243_left.bind (run row27034Orientation.signs 14 0x406260424260429692b3b96332109364423121b0b140b49663946340))).map Grid.toRows)
private def box27034_2_gram244_run0 : Option (Grid 12) := box27034_2_gram244_run0Rows.map Grid.ofRows
private theorem box27034_2_gram244_run0_eq : (box27034_2_gram243_left.bind (run row27034Orientation.signs 14 0x406260424260429692b3b96332109364423121b0b140b49663946340)) = box27034_2_gram244_run0 := by decide +kernel

private theorem box27034_2_gram244_run : box27034_2_gram243_left.bind (run row27034Orientation.signs 14 0x406260424260429692b3b96332109364423121b0b140b49663946340) = box27034_2_gram244_run0 :=
  box27034_2_gram244_run0_eq

def box27034_2_gram244 : Tree 12 := .close 14 0x406260424260429692b3b96332109364423121b0b140b49663946340
private theorem box27034_2_gram244_checked : box27034_2_gram244.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram243_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram244_run (by decide +kernel)

private def box27034_2_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram243_right.bind (run row27034Orientation.signs 3 0x429693646340))).map Grid.toRows)
private def box27034_2_gram245_run0 : Option (Grid 12) := box27034_2_gram245_run0Rows.map Grid.ofRows
private theorem box27034_2_gram245_run0_eq : (box27034_2_gram243_right.bind (run row27034Orientation.signs 3 0x429693646340)) = box27034_2_gram245_run0 := by decide +kernel

private theorem box27034_2_gram245_run : box27034_2_gram243_right.bind (run row27034Orientation.signs 3 0x429693646340) = box27034_2_gram245_run0 :=
  box27034_2_gram245_run0_eq

private def box27034_2_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram245_run0 0 0 0 6 (133967693008527) false).map Grid.toRows)
private def box27034_2_gram245_left : Option (Grid 12) := box27034_2_gram245_leftRows.map Grid.ofRows
private theorem box27034_2_gram245_left_eq : splitChild? row27034Orientation.signs box27034_2_gram245_run0 0 0 0 6 (133967693008527) false = box27034_2_gram245_left := by decide +kernel

private def box27034_2_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram245_run0 0 0 0 6 (133967693008527) true).map Grid.toRows)
private def box27034_2_gram245_right : Option (Grid 12) := box27034_2_gram245_rightRows.map Grid.ofRows
private theorem box27034_2_gram245_right_eq : splitChild? row27034Orientation.signs box27034_2_gram245_run0 0 0 0 6 (133967693008527) true = box27034_2_gram245_right := by decide +kernel

private def box27034_2_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram245_left.bind (run row27034Orientation.signs 12 0xb294926492b3b963b463b321b2604260b160216063406140))).map Grid.toRows)
private def box27034_2_gram246_run0 : Option (Grid 12) := box27034_2_gram246_run0Rows.map Grid.ofRows
private theorem box27034_2_gram246_run0_eq : (box27034_2_gram245_left.bind (run row27034Orientation.signs 12 0xb294926492b3b963b463b321b2604260b160216063406140)) = box27034_2_gram246_run0 := by decide +kernel

private theorem box27034_2_gram246_run : box27034_2_gram245_left.bind (run row27034Orientation.signs 12 0xb294926492b3b963b463b321b2604260b160216063406140) = box27034_2_gram246_run0 :=
  box27034_2_gram246_run0_eq

def box27034_2_gram246 : Tree 12 := .close 12 0xb294926492b3b963b463b321b2604260b160216063406140
private theorem box27034_2_gram246_checked : box27034_2_gram246.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram245_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram246_run (by decide +kernel)

private def box27034_2_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram245_right.bind (run row27034Orientation.signs 6 0x429692b3b963b26042606340))).map Grid.toRows)
private def box27034_2_gram247_run0 : Option (Grid 12) := box27034_2_gram247_run0Rows.map Grid.ofRows
private theorem box27034_2_gram247_run0_eq : (box27034_2_gram245_right.bind (run row27034Orientation.signs 6 0x429692b3b963b26042606340)) = box27034_2_gram247_run0 := by decide +kernel

private theorem box27034_2_gram247_run : box27034_2_gram245_right.bind (run row27034Orientation.signs 6 0x429692b3b963b26042606340) = box27034_2_gram247_run0 :=
  box27034_2_gram247_run0_eq

def box27034_2_gram247 : Tree 12 := .close 6 0x429692b3b963b26042606340
private theorem box27034_2_gram247_checked : box27034_2_gram247.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram245_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram247_run (by decide +kernel)

def box27034_2_gram245 : Tree 12 := .split 3 0x429693646340 0 6 (133967693008527) box27034_2_gram246 box27034_2_gram247
private theorem box27034_2_gram245_checked : box27034_2_gram245.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram243_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram245_run box27034_2_gram245_left_eq box27034_2_gram245_right_eq box27034_2_gram246_checked box27034_2_gram247_checked

def box27034_2_gram243 : Tree 12 := .split 6 0x42314210321021b0b260b310 4 6 (-133967693008528) box27034_2_gram244 box27034_2_gram245
private theorem box27034_2_gram243_checked : box27034_2_gram243.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram237_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram243_run box27034_2_gram243_left_eq box27034_2_gram243_right_eq box27034_2_gram244_checked box27034_2_gram245_checked

def box27034_2_gram237 : Tree 12 := .split 0 0x0 0 11 (85661323501209) box27034_2_gram238 box27034_2_gram243
private theorem box27034_2_gram237_checked : box27034_2_gram237.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram223_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram237_run box27034_2_gram237_left_eq box27034_2_gram237_right_eq box27034_2_gram238_checked box27034_2_gram243_checked

def box27034_2_gram223 : Tree 12 := .split 0 0x0 4 6 (-157610525625456) box27034_2_gram224 box27034_2_gram237
private theorem box27034_2_gram223_checked : box27034_2_gram223.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram222_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram223_run box27034_2_gram223_left_eq box27034_2_gram223_right_eq box27034_2_gram224_checked box27034_2_gram237_checked

private def box27034_2_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram222_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_2_gram248_run0 : Option (Grid 12) := box27034_2_gram248_run0Rows.map Grid.ofRows
private theorem box27034_2_gram248_run0_eq : (box27034_2_gram222_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_2_gram248_run0 := by decide +kernel

private theorem box27034_2_gram248_run : box27034_2_gram222_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_2_gram248_run0 :=
  box27034_2_gram248_run0_eq

private def box27034_2_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram248_run0 0 0 4 6 (-157610525625456) false).map Grid.toRows)
private def box27034_2_gram248_left : Option (Grid 12) := box27034_2_gram248_leftRows.map Grid.ofRows
private theorem box27034_2_gram248_left_eq : splitChild? row27034Orientation.signs box27034_2_gram248_run0 0 0 4 6 (-157610525625456) false = box27034_2_gram248_left := by decide +kernel

private def box27034_2_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram248_run0 0 0 4 6 (-157610525625456) true).map Grid.toRows)
private def box27034_2_gram248_right : Option (Grid 12) := box27034_2_gram248_rightRows.map Grid.ofRows
private theorem box27034_2_gram248_right_eq : splitChild? row27034Orientation.signs box27034_2_gram248_run0 0 0 4 6 (-157610525625456) true = box27034_2_gram248_right := by decide +kernel

private def box27034_2_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram248_left.bind (run row27034Orientation.signs 5 0x90639364b49663946340))).map Grid.toRows)
private def box27034_2_gram249_run0 : Option (Grid 12) := box27034_2_gram249_run0Rows.map Grid.ofRows
private theorem box27034_2_gram249_run0_eq : (box27034_2_gram248_left.bind (run row27034Orientation.signs 5 0x90639364b49663946340)) = box27034_2_gram249_run0 := by decide +kernel

private theorem box27034_2_gram249_run : box27034_2_gram248_left.bind (run row27034Orientation.signs 5 0x90639364b49663946340) = box27034_2_gram249_run0 :=
  box27034_2_gram249_run0_eq

private def box27034_2_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram249_run0 0 0 0 11 (85661323501209) false).map Grid.toRows)
private def box27034_2_gram249_left : Option (Grid 12) := box27034_2_gram249_leftRows.map Grid.ofRows
private theorem box27034_2_gram249_left_eq : splitChild? row27034Orientation.signs box27034_2_gram249_run0 0 0 0 11 (85661323501209) false = box27034_2_gram249_left := by decide +kernel

private def box27034_2_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram249_run0 0 0 0 11 (85661323501209) true).map Grid.toRows)
private def box27034_2_gram249_right : Option (Grid 12) := box27034_2_gram249_rightRows.map Grid.ofRows
private theorem box27034_2_gram249_right_eq : splitChild? row27034Orientation.signs box27034_2_gram249_run0 0 0 0 11 (85661323501209) true = box27034_2_gram249_right := by decide +kernel

private def box27034_2_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram249_left.bind (run row27034Orientation.signs 6 0x92b6b96321b0b260b140b310))).map Grid.toRows)
private def box27034_2_gram250_run0 : Option (Grid 12) := box27034_2_gram250_run0Rows.map Grid.ofRows
private theorem box27034_2_gram250_run0_eq : (box27034_2_gram249_left.bind (run row27034Orientation.signs 6 0x92b6b96321b0b260b140b310)) = box27034_2_gram250_run0 := by decide +kernel

private theorem box27034_2_gram250_run : box27034_2_gram249_left.bind (run row27034Orientation.signs 6 0x92b6b96321b0b260b140b310) = box27034_2_gram250_run0 :=
  box27034_2_gram250_run0_eq

private def box27034_2_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram250_run0 0 0 0 6 (181253358242383) false).map Grid.toRows)
private def box27034_2_gram250_left : Option (Grid 12) := box27034_2_gram250_leftRows.map Grid.ofRows
private theorem box27034_2_gram250_left_eq : splitChild? row27034Orientation.signs box27034_2_gram250_run0 0 0 0 6 (181253358242383) false = box27034_2_gram250_left := by decide +kernel

private def box27034_2_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram250_run0 0 0 0 6 (181253358242383) true).map Grid.toRows)
private def box27034_2_gram250_right : Option (Grid 12) := box27034_2_gram250_rightRows.map Grid.ofRows
private theorem box27034_2_gram250_right_eq : splitChild? row27034Orientation.signs box27034_2_gram250_run0 0 0 0 6 (181253358242383) true = box27034_2_gram250_right := by decide +kernel

private def box27034_2_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram250_left.bind (run row27034Orientation.signs 18 0x3240321042963241423192b021b0b140b420b120429692b3b96390639062b26063103210))).map Grid.toRows)
private def box27034_2_gram251_run0 : Option (Grid 12) := box27034_2_gram251_run0Rows.map Grid.ofRows
private theorem box27034_2_gram251_run0_eq : (box27034_2_gram250_left.bind (run row27034Orientation.signs 18 0x3240321042963241423192b021b0b140b420b120429692b3b96390639062b26063103210)) = box27034_2_gram251_run0 := by decide +kernel

private theorem box27034_2_gram251_run : box27034_2_gram250_left.bind (run row27034Orientation.signs 18 0x3240321042963241423192b021b0b140b420b120429692b3b96390639062b26063103210) = box27034_2_gram251_run0 :=
  box27034_2_gram251_run0_eq

def box27034_2_gram251 : Tree 12 := .close 18 0x3240321042963241423192b021b0b140b420b120429692b3b96390639062b26063103210
private theorem box27034_2_gram251_checked : box27034_2_gram251.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram250_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram251_run (by decide +kernel)

private def box27034_2_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram250_right.bind (run row27034Orientation.signs 1 0x6130))).map Grid.toRows)
private def box27034_2_gram252_run0 : Option (Grid 12) := box27034_2_gram252_run0Rows.map Grid.ofRows
private theorem box27034_2_gram252_run0_eq : (box27034_2_gram250_right.bind (run row27034Orientation.signs 1 0x6130)) = box27034_2_gram252_run0 := by decide +kernel

private theorem box27034_2_gram252_run : box27034_2_gram250_right.bind (run row27034Orientation.signs 1 0x6130) = box27034_2_gram252_run0 :=
  box27034_2_gram252_run0_eq

def box27034_2_gram252 : Tree 12 := .close 1 0x6130
private theorem box27034_2_gram252_checked : box27034_2_gram252.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram250_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram252_run (by decide +kernel)

def box27034_2_gram250 : Tree 12 := .split 6 0x92b6b96321b0b260b140b310 0 6 (181253358242383) box27034_2_gram251 box27034_2_gram252
private theorem box27034_2_gram250_checked : box27034_2_gram250.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram249_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram250_run box27034_2_gram250_left_eq box27034_2_gram250_right_eq box27034_2_gram251_checked box27034_2_gram252_checked

private def box27034_2_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram249_right.bind (run row27034Orientation.signs 32 0x429692b3b2614231642161402140423032104296324192b0214042969062423192b021403210429692b3b963906242312140b310429692b3b963423121b0b120b3103210429621b0b260b140))).map Grid.toRows)
private def box27034_2_gram253_run0 : Option (Grid 12) := box27034_2_gram253_run0Rows.map Grid.ofRows
private theorem box27034_2_gram253_run0_eq : (box27034_2_gram249_right.bind (run row27034Orientation.signs 32 0x429692b3b2614231642161402140423032104296324192b0214042969062423192b021403210429692b3b963906242312140b310429692b3b963423121b0b120b3103210429621b0b260b140)) = box27034_2_gram253_run0 := by decide +kernel

private def box27034_2_gram253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram253_run0.bind (run row27034Orientation.signs 6 0x429692b3b261423164216140))).map Grid.toRows)
private def box27034_2_gram253_run32 : Option (Grid 12) := box27034_2_gram253_run32Rows.map Grid.ofRows
private theorem box27034_2_gram253_run32_eq : (box27034_2_gram253_run0.bind (run row27034Orientation.signs 6 0x429692b3b261423164216140)) = box27034_2_gram253_run32 := by decide +kernel

private theorem box27034_2_gram253_run : box27034_2_gram249_right.bind (run row27034Orientation.signs 38 0x429692b3b2614231642161402140423032104296324192b0214042969062423192b021403210429692b3b963906242312140b310429692b3b963423121b0b120b3103210429621b0b260b140) = box27034_2_gram253_run32 :=
  run_from_eq row27034Orientation.signs 32 6 0x429692b3b2614231642161402140423032104296324192b0214042969062423192b021403210429692b3b963906242312140b310429692b3b963423121b0b120b3103210429621b0b260b140 box27034_2_gram253_run0_eq (box27034_2_gram253_run32_eq)

def box27034_2_gram253 : Tree 12 := .close 38 0x429692b3b2614231642161402140423032104296324192b0214042969062423192b021403210429692b3b963906242312140b310429692b3b963423121b0b120b3103210429621b0b260b140
private theorem box27034_2_gram253_checked : box27034_2_gram253.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram249_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram253_run (by decide +kernel)

def box27034_2_gram249 : Tree 12 := .split 5 0x90639364b49663946340 0 11 (85661323501209) box27034_2_gram250 box27034_2_gram253
private theorem box27034_2_gram249_checked : box27034_2_gram249.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram248_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram249_run box27034_2_gram249_left_eq box27034_2_gram249_right_eq box27034_2_gram250_checked box27034_2_gram253_checked

private theorem box27034_2_gram254_run : box27034_2_gram248_right.bind (run row27034Orientation.signs 0 0x0) = box27034_2_gram248_right :=
  run_from_zero row27034Orientation.signs 0 box27034_2_gram248_right

private def box27034_2_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram248_right 0 0 0 11 (85661323501209) false).map Grid.toRows)
private def box27034_2_gram254_left : Option (Grid 12) := box27034_2_gram254_leftRows.map Grid.ofRows
private theorem box27034_2_gram254_left_eq : splitChild? row27034Orientation.signs box27034_2_gram248_right 0 0 0 11 (85661323501209) false = box27034_2_gram254_left := by decide +kernel

private def box27034_2_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram248_right 0 0 0 11 (85661323501209) true).map Grid.toRows)
private def box27034_2_gram254_right : Option (Grid 12) := box27034_2_gram254_rightRows.map Grid.ofRows
private theorem box27034_2_gram254_right_eq : splitChild? row27034Orientation.signs box27034_2_gram248_right 0 0 0 11 (85661323501209) true = box27034_2_gram254_right := by decide +kernel

private def box27034_2_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram254_left.bind (run row27034Orientation.signs 4 0x421021b0b260b140))).map Grid.toRows)
private def box27034_2_gram255_run0 : Option (Grid 12) := box27034_2_gram255_run0Rows.map Grid.ofRows
private theorem box27034_2_gram255_run0_eq : (box27034_2_gram254_left.bind (run row27034Orientation.signs 4 0x421021b0b260b140)) = box27034_2_gram255_run0 := by decide +kernel

private theorem box27034_2_gram255_run : box27034_2_gram254_left.bind (run row27034Orientation.signs 4 0x421021b0b260b140) = box27034_2_gram255_run0 :=
  box27034_2_gram255_run0_eq

private def box27034_2_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram255_run0 0 0 0 6 (181253358242383) false).map Grid.toRows)
private def box27034_2_gram255_left : Option (Grid 12) := box27034_2_gram255_leftRows.map Grid.ofRows
private theorem box27034_2_gram255_left_eq : splitChild? row27034Orientation.signs box27034_2_gram255_run0 0 0 0 6 (181253358242383) false = box27034_2_gram255_left := by decide +kernel

private def box27034_2_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram255_run0 0 0 0 6 (181253358242383) true).map Grid.toRows)
private def box27034_2_gram255_right : Option (Grid 12) := box27034_2_gram255_rightRows.map Grid.ofRows
private theorem box27034_2_gram255_right_eq : splitChild? row27034Orientation.signs box27034_2_gram255_run0 0 0 0 6 (181253358242383) true = box27034_2_gram255_right := by decide +kernel

private def box27034_2_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram255_left.bind (run row27034Orientation.signs 11 0x42b0b410b3109364b1206310321021b0b26063406140))).map Grid.toRows)
private def box27034_2_gram256_run0 : Option (Grid 12) := box27034_2_gram256_run0Rows.map Grid.ofRows
private theorem box27034_2_gram256_run0_eq : (box27034_2_gram255_left.bind (run row27034Orientation.signs 11 0x42b0b410b3109364b1206310321021b0b26063406140)) = box27034_2_gram256_run0 := by decide +kernel

private theorem box27034_2_gram256_run : box27034_2_gram255_left.bind (run row27034Orientation.signs 11 0x42b0b410b3109364b1206310321021b0b26063406140) = box27034_2_gram256_run0 :=
  box27034_2_gram256_run0_eq

private def box27034_2_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram256_run0 0 0 4 6 (-133967693008528) false).map Grid.toRows)
private def box27034_2_gram256_left : Option (Grid 12) := box27034_2_gram256_leftRows.map Grid.ofRows
private theorem box27034_2_gram256_left_eq : splitChild? row27034Orientation.signs box27034_2_gram256_run0 0 0 4 6 (-133967693008528) false = box27034_2_gram256_left := by decide +kernel

private def box27034_2_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram256_run0 0 0 4 6 (-133967693008528) true).map Grid.toRows)
private def box27034_2_gram256_right : Option (Grid 12) := box27034_2_gram256_rightRows.map Grid.ofRows
private theorem box27034_2_gram256_right_eq : splitChild? row27034Orientation.signs box27034_2_gram256_run0 0 0 4 6 (-133967693008528) true = box27034_2_gram256_right := by decide +kernel

private def box27034_2_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram256_left.bind (run row27034Orientation.signs 8 0x6240429692b3b9636394936442606340))).map Grid.toRows)
private def box27034_2_gram257_run0 : Option (Grid 12) := box27034_2_gram257_run0Rows.map Grid.ofRows
private theorem box27034_2_gram257_run0_eq : (box27034_2_gram256_left.bind (run row27034Orientation.signs 8 0x6240429692b3b9636394936442606340)) = box27034_2_gram257_run0 := by decide +kernel

private theorem box27034_2_gram257_run : box27034_2_gram256_left.bind (run row27034Orientation.signs 8 0x6240429692b3b9636394936442606340) = box27034_2_gram257_run0 :=
  box27034_2_gram257_run0_eq

def box27034_2_gram257 : Tree 12 := .close 8 0x6240429692b3b9636394936442606340
private theorem box27034_2_gram257_checked : box27034_2_gram257.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram256_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram257_run (by decide +kernel)

private def box27034_2_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram256_right.bind (run row27034Orientation.signs 14 0x926492b3b96342b0b460b410b3104296936492b3b963b16063406140))).map Grid.toRows)
private def box27034_2_gram258_run0 : Option (Grid 12) := box27034_2_gram258_run0Rows.map Grid.ofRows
private theorem box27034_2_gram258_run0_eq : (box27034_2_gram256_right.bind (run row27034Orientation.signs 14 0x926492b3b96342b0b460b410b3104296936492b3b963b16063406140)) = box27034_2_gram258_run0 := by decide +kernel

private theorem box27034_2_gram258_run : box27034_2_gram256_right.bind (run row27034Orientation.signs 14 0x926492b3b96342b0b460b410b3104296936492b3b963b16063406140) = box27034_2_gram258_run0 :=
  box27034_2_gram258_run0_eq

def box27034_2_gram258 : Tree 12 := .close 14 0x926492b3b96342b0b460b410b3104296936492b3b963b16063406140
private theorem box27034_2_gram258_checked : box27034_2_gram258.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram256_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram258_run (by decide +kernel)

def box27034_2_gram256 : Tree 12 := .split 11 0x42b0b410b3109364b1206310321021b0b26063406140 4 6 (-133967693008528) box27034_2_gram257 box27034_2_gram258
private theorem box27034_2_gram256_checked : box27034_2_gram256.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram255_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram256_run box27034_2_gram256_left_eq box27034_2_gram256_right_eq box27034_2_gram257_checked box27034_2_gram258_checked

private def box27034_2_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram255_right.bind (run row27034Orientation.signs 16 0x321060b2423121b0b260b140321060b221b0b460b260b14060b2b460b2606120))).map Grid.toRows)
private def box27034_2_gram259_run0 : Option (Grid 12) := box27034_2_gram259_run0Rows.map Grid.ofRows
private theorem box27034_2_gram259_run0_eq : (box27034_2_gram255_right.bind (run row27034Orientation.signs 16 0x321060b2423121b0b260b140321060b221b0b460b260b14060b2b460b2606120)) = box27034_2_gram259_run0 := by decide +kernel

private theorem box27034_2_gram259_run : box27034_2_gram255_right.bind (run row27034Orientation.signs 16 0x321060b2423121b0b260b140321060b221b0b460b260b14060b2b460b2606120) = box27034_2_gram259_run0 :=
  box27034_2_gram259_run0_eq

private def box27034_2_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram259_run0 0 0 4 6 (-133967693008528) false).map Grid.toRows)
private def box27034_2_gram259_left : Option (Grid 12) := box27034_2_gram259_leftRows.map Grid.ofRows
private theorem box27034_2_gram259_left_eq : splitChild? row27034Orientation.signs box27034_2_gram259_run0 0 0 4 6 (-133967693008528) false = box27034_2_gram259_left := by decide +kernel

private def box27034_2_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram259_run0 0 0 4 6 (-133967693008528) true).map Grid.toRows)
private def box27034_2_gram259_right : Option (Grid 12) := box27034_2_gram259_rightRows.map Grid.ofRows
private theorem box27034_2_gram259_right_eq : splitChild? row27034Orientation.signs box27034_2_gram259_run0 0 0 4 6 (-133967693008528) true = box27034_2_gram259_right := by decide +kernel

private def box27034_2_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram259_left.bind (run row27034Orientation.signs 15 0x42303210429632969364923121b0b1406394936491646321b46063406140))).map Grid.toRows)
private def box27034_2_gram260_run0 : Option (Grid 12) := box27034_2_gram260_run0Rows.map Grid.ofRows
private theorem box27034_2_gram260_run0_eq : (box27034_2_gram259_left.bind (run row27034Orientation.signs 15 0x42303210429632969364923121b0b1406394936491646321b46063406140)) = box27034_2_gram260_run0 := by decide +kernel

private theorem box27034_2_gram260_run : box27034_2_gram259_left.bind (run row27034Orientation.signs 15 0x42303210429632969364923121b0b1406394936491646321b46063406140) = box27034_2_gram260_run0 :=
  box27034_2_gram260_run0_eq

def box27034_2_gram260 : Tree 12 := .close 15 0x42303210429632969364923121b0b1406394936491646321b46063406140
private theorem box27034_2_gram260_checked : box27034_2_gram260.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram259_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram260_run (by decide +kernel)

private def box27034_2_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram259_right.bind (run row27034Orientation.signs 5 0x42969231936491646340))).map Grid.toRows)
private def box27034_2_gram261_run0 : Option (Grid 12) := box27034_2_gram261_run0Rows.map Grid.ofRows
private theorem box27034_2_gram261_run0_eq : (box27034_2_gram259_right.bind (run row27034Orientation.signs 5 0x42969231936491646340)) = box27034_2_gram261_run0 := by decide +kernel

private theorem box27034_2_gram261_run : box27034_2_gram259_right.bind (run row27034Orientation.signs 5 0x42969231936491646340) = box27034_2_gram261_run0 :=
  box27034_2_gram261_run0_eq

def box27034_2_gram261 : Tree 12 := .close 5 0x42969231936491646340
private theorem box27034_2_gram261_checked : box27034_2_gram261.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram259_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram261_run (by decide +kernel)

def box27034_2_gram259 : Tree 12 := .split 16 0x321060b2423121b0b260b140321060b221b0b460b260b14060b2b460b2606120 4 6 (-133967693008528) box27034_2_gram260 box27034_2_gram261
private theorem box27034_2_gram259_checked : box27034_2_gram259.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram255_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram259_run box27034_2_gram259_left_eq box27034_2_gram259_right_eq box27034_2_gram260_checked box27034_2_gram261_checked

def box27034_2_gram255 : Tree 12 := .split 4 0x421021b0b260b140 0 6 (181253358242383) box27034_2_gram256 box27034_2_gram259
private theorem box27034_2_gram255_checked : box27034_2_gram255.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram254_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram255_run box27034_2_gram255_left_eq box27034_2_gram255_right_eq box27034_2_gram256_checked box27034_2_gram259_checked

private def box27034_2_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram254_right.bind (run row27034Orientation.signs 6 0x42314210321021b0b260b140))).map Grid.toRows)
private def box27034_2_gram262_run0 : Option (Grid 12) := box27034_2_gram262_run0Rows.map Grid.ofRows
private theorem box27034_2_gram262_run0_eq : (box27034_2_gram254_right.bind (run row27034Orientation.signs 6 0x42314210321021b0b260b140)) = box27034_2_gram262_run0 := by decide +kernel

private theorem box27034_2_gram262_run : box27034_2_gram254_right.bind (run row27034Orientation.signs 6 0x42314210321021b0b260b140) = box27034_2_gram262_run0 :=
  box27034_2_gram262_run0_eq

private def box27034_2_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram262_run0 0 0 0 6 (181253358242383) false).map Grid.toRows)
private def box27034_2_gram262_left : Option (Grid 12) := box27034_2_gram262_leftRows.map Grid.ofRows
private theorem box27034_2_gram262_left_eq : splitChild? row27034Orientation.signs box27034_2_gram262_run0 0 0 0 6 (181253358242383) false = box27034_2_gram262_left := by decide +kernel

private def box27034_2_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram262_run0 0 0 0 6 (181253358242383) true).map Grid.toRows)
private def box27034_2_gram262_right : Option (Grid 12) := box27034_2_gram262_rightRows.map Grid.ofRows
private theorem box27034_2_gram262_right_eq : splitChild? row27034Orientation.signs box27034_2_gram262_run0 0 0 0 6 (181253358242383) true = box27034_2_gram262_right := by decide +kernel

private def box27034_2_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram262_left.bind (run row27034Orientation.signs 6 0xb3109364b1206310b2606140))).map Grid.toRows)
private def box27034_2_gram263_run0 : Option (Grid 12) := box27034_2_gram263_run0Rows.map Grid.ofRows
private theorem box27034_2_gram263_run0_eq : (box27034_2_gram262_left.bind (run row27034Orientation.signs 6 0xb3109364b1206310b2606140)) = box27034_2_gram263_run0 := by decide +kernel

private theorem box27034_2_gram263_run : box27034_2_gram262_left.bind (run row27034Orientation.signs 6 0xb3109364b1206310b2606140) = box27034_2_gram263_run0 :=
  box27034_2_gram263_run0_eq

private def box27034_2_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram263_run0 0 0 4 6 (-133967693008528) false).map Grid.toRows)
private def box27034_2_gram263_left : Option (Grid 12) := box27034_2_gram263_leftRows.map Grid.ofRows
private theorem box27034_2_gram263_left_eq : splitChild? row27034Orientation.signs box27034_2_gram263_run0 0 0 4 6 (-133967693008528) false = box27034_2_gram263_left := by decide +kernel

private def box27034_2_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram263_run0 0 0 4 6 (-133967693008528) true).map Grid.toRows)
private def box27034_2_gram263_right : Option (Grid 12) := box27034_2_gram263_rightRows.map Grid.ofRows
private theorem box27034_2_gram263_right_eq : splitChild? row27034Orientation.signs box27034_2_gram263_run0 0 0 4 6 (-133967693008528) true = box27034_2_gram263_right := by decide +kernel

private def box27034_2_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram263_left.bind (run row27034Orientation.signs 7 0x429692b3b9636394936442606340))).map Grid.toRows)
private def box27034_2_gram264_run0 : Option (Grid 12) := box27034_2_gram264_run0Rows.map Grid.ofRows
private theorem box27034_2_gram264_run0_eq : (box27034_2_gram263_left.bind (run row27034Orientation.signs 7 0x429692b3b9636394936442606340)) = box27034_2_gram264_run0 := by decide +kernel

private theorem box27034_2_gram264_run : box27034_2_gram263_left.bind (run row27034Orientation.signs 7 0x429692b3b9636394936442606340) = box27034_2_gram264_run0 :=
  box27034_2_gram264_run0_eq

def box27034_2_gram264 : Tree 12 := .close 7 0x429692b3b9636394936442606340
private theorem box27034_2_gram264_checked : box27034_2_gram264.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram263_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram264_run (by decide +kernel)

private def box27034_2_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram263_right.bind (run row27034Orientation.signs 5 0x429692b3b96342606340))).map Grid.toRows)
private def box27034_2_gram265_run0 : Option (Grid 12) := box27034_2_gram265_run0Rows.map Grid.ofRows
private theorem box27034_2_gram265_run0_eq : (box27034_2_gram263_right.bind (run row27034Orientation.signs 5 0x429692b3b96342606340)) = box27034_2_gram265_run0 := by decide +kernel

private theorem box27034_2_gram265_run : box27034_2_gram263_right.bind (run row27034Orientation.signs 5 0x429692b3b96342606340) = box27034_2_gram265_run0 :=
  box27034_2_gram265_run0_eq

def box27034_2_gram265 : Tree 12 := .close 5 0x429692b3b96342606340
private theorem box27034_2_gram265_checked : box27034_2_gram265.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram263_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram265_run (by decide +kernel)

def box27034_2_gram263 : Tree 12 := .split 6 0xb3109364b1206310b2606140 4 6 (-133967693008528) box27034_2_gram264 box27034_2_gram265
private theorem box27034_2_gram263_checked : box27034_2_gram263.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram262_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram263_run box27034_2_gram263_left_eq box27034_2_gram263_right_eq box27034_2_gram264_checked box27034_2_gram265_checked

private def box27034_2_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram262_right.bind (run row27034Orientation.signs 7 0x4231b310321021b0b120b2606120))).map Grid.toRows)
private def box27034_2_gram266_run0 : Option (Grid 12) := box27034_2_gram266_run0Rows.map Grid.ofRows
private theorem box27034_2_gram266_run0_eq : (box27034_2_gram262_right.bind (run row27034Orientation.signs 7 0x4231b310321021b0b120b2606120)) = box27034_2_gram266_run0 := by decide +kernel

private theorem box27034_2_gram266_run : box27034_2_gram262_right.bind (run row27034Orientation.signs 7 0x4231b310321021b0b120b2606120) = box27034_2_gram266_run0 :=
  box27034_2_gram266_run0_eq

private def box27034_2_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram266_run0 0 0 4 6 (-133967693008528) false).map Grid.toRows)
private def box27034_2_gram266_left : Option (Grid 12) := box27034_2_gram266_leftRows.map Grid.ofRows
private theorem box27034_2_gram266_left_eq : splitChild? row27034Orientation.signs box27034_2_gram266_run0 0 0 4 6 (-133967693008528) false = box27034_2_gram266_left := by decide +kernel

private def box27034_2_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram266_run0 0 0 4 6 (-133967693008528) true).map Grid.toRows)
private def box27034_2_gram266_right : Option (Grid 12) := box27034_2_gram266_rightRows.map Grid.ofRows
private theorem box27034_2_gram266_right_eq : splitChild? row27034Orientation.signs box27034_2_gram266_run0 0 0 4 6 (-133967693008528) true = box27034_2_gram266_right := by decide +kernel

private def box27034_2_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram266_left.bind (run row27034Orientation.signs 13 0x429692b3b963423121b0b140321063949364b460216063406140))).map Grid.toRows)
private def box27034_2_gram267_run0 : Option (Grid 12) := box27034_2_gram267_run0Rows.map Grid.ofRows
private theorem box27034_2_gram267_run0_eq : (box27034_2_gram266_left.bind (run row27034Orientation.signs 13 0x429692b3b963423121b0b140321063949364b460216063406140)) = box27034_2_gram267_run0 := by decide +kernel

private theorem box27034_2_gram267_run : box27034_2_gram266_left.bind (run row27034Orientation.signs 13 0x429692b3b963423121b0b140321063949364b460216063406140) = box27034_2_gram267_run0 :=
  box27034_2_gram267_run0_eq

def box27034_2_gram267 : Tree 12 := .close 13 0x429692b3b963423121b0b140321063949364b460216063406140
private theorem box27034_2_gram267_checked : box27034_2_gram267.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram266_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram267_run (by decide +kernel)

private def box27034_2_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram266_right.bind (run row27034Orientation.signs 5 0x429692b3b96393646340))).map Grid.toRows)
private def box27034_2_gram268_run0 : Option (Grid 12) := box27034_2_gram268_run0Rows.map Grid.ofRows
private theorem box27034_2_gram268_run0_eq : (box27034_2_gram266_right.bind (run row27034Orientation.signs 5 0x429692b3b96393646340)) = box27034_2_gram268_run0 := by decide +kernel

private theorem box27034_2_gram268_run : box27034_2_gram266_right.bind (run row27034Orientation.signs 5 0x429692b3b96393646340) = box27034_2_gram268_run0 :=
  box27034_2_gram268_run0_eq

def box27034_2_gram268 : Tree 12 := .close 5 0x429692b3b96393646340
private theorem box27034_2_gram268_checked : box27034_2_gram268.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram266_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram268_run (by decide +kernel)

def box27034_2_gram266 : Tree 12 := .split 7 0x4231b310321021b0b120b2606120 4 6 (-133967693008528) box27034_2_gram267 box27034_2_gram268
private theorem box27034_2_gram266_checked : box27034_2_gram266.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram262_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram266_run box27034_2_gram266_left_eq box27034_2_gram266_right_eq box27034_2_gram267_checked box27034_2_gram268_checked

def box27034_2_gram262 : Tree 12 := .split 6 0x42314210321021b0b260b140 0 6 (181253358242383) box27034_2_gram263 box27034_2_gram266
private theorem box27034_2_gram262_checked : box27034_2_gram262.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram254_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram262_run box27034_2_gram262_left_eq box27034_2_gram262_right_eq box27034_2_gram263_checked box27034_2_gram266_checked

def box27034_2_gram254 : Tree 12 := .split 0 0x0 0 11 (85661323501209) box27034_2_gram255 box27034_2_gram262
private theorem box27034_2_gram254_checked : box27034_2_gram254.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram248_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram254_run box27034_2_gram254_left_eq box27034_2_gram254_right_eq box27034_2_gram255_checked box27034_2_gram262_checked

def box27034_2_gram248 : Tree 12 := .split 1 0x6120 4 6 (-157610525625456) box27034_2_gram249 box27034_2_gram254
private theorem box27034_2_gram248_checked : box27034_2_gram248.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram222_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram248_run box27034_2_gram248_left_eq box27034_2_gram248_right_eq box27034_2_gram249_checked box27034_2_gram254_checked

def box27034_2_gram222 : Tree 12 := .split 0 0x0 0 6 (157610525625455) box27034_2_gram223 box27034_2_gram248
private theorem box27034_2_gram222_checked : box27034_2_gram222.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram186_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram222_run box27034_2_gram222_left_eq box27034_2_gram222_right_eq box27034_2_gram223_checked box27034_2_gram248_checked

def box27034_2_gram186 : Tree 12 := .split 2 0xb4966394 0 11 (61814350029589) box27034_2_gram187 box27034_2_gram222
theorem box27034_2_gram186_checked : box27034_2_gram186.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram185_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram186_run box27034_2_gram186_left_eq box27034_2_gram186_right_eq box27034_2_gram187_checked box27034_2_gram222_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
