module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box03.Bounds

/-! # Gram checks for row 27034 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_3_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram195_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_3_gram196_run0 : Option (Grid 12) := box27034_3_gram196_run0Rows.map Grid.ofRows
private theorem box27034_3_gram196_run0_eq : (box27034_3_gram195_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_3_gram196_run0 := by decide +kernel

private theorem box27034_3_gram196_run : box27034_3_gram195_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_3_gram196_run0 :=
  box27034_3_gram196_run0_eq

private def box27034_3_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram196_run0 0 0 0 11 (62473175381809) false).map Grid.toRows)
private def box27034_3_gram196_left : Option (Grid 12) := box27034_3_gram196_leftRows.map Grid.ofRows
private theorem box27034_3_gram196_left_eq : splitChild? row27034Orientation.signs box27034_3_gram196_run0 0 0 0 11 (62473175381809) false = box27034_3_gram196_left := by decide +kernel

private def box27034_3_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram196_run0 0 0 0 11 (62473175381809) true).map Grid.toRows)
private def box27034_3_gram196_right : Option (Grid 12) := box27034_3_gram196_rightRows.map Grid.ofRows
private theorem box27034_3_gram196_right_eq : splitChild? row27034Orientation.signs box27034_3_gram196_run0 0 0 0 11 (62473175381809) true = box27034_3_gram196_right := by decide +kernel

private theorem box27034_3_gram197_run : box27034_3_gram196_left.bind (run row27034Orientation.signs 0 0x0) = box27034_3_gram196_left :=
  run_from_zero row27034Orientation.signs 0 box27034_3_gram196_left

private def box27034_3_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram196_left 0 0 0 6 (158156286363844) false).map Grid.toRows)
private def box27034_3_gram197_left : Option (Grid 12) := box27034_3_gram197_leftRows.map Grid.ofRows
private theorem box27034_3_gram197_left_eq : splitChild? row27034Orientation.signs box27034_3_gram196_left 0 0 0 6 (158156286363844) false = box27034_3_gram197_left := by decide +kernel

private def box27034_3_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram196_left 0 0 0 6 (158156286363844) true).map Grid.toRows)
private def box27034_3_gram197_right : Option (Grid 12) := box27034_3_gram197_rightRows.map Grid.ofRows
private theorem box27034_3_gram197_right_eq : splitChild? row27034Orientation.signs box27034_3_gram196_left 0 0 0 6 (158156286363844) true = box27034_3_gram197_right := by decide +kernel

private def box27034_3_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram197_left.bind (run row27034Orientation.signs 1 0x9062))).map Grid.toRows)
private def box27034_3_gram198_run0 : Option (Grid 12) := box27034_3_gram198_run0Rows.map Grid.ofRows
private theorem box27034_3_gram198_run0_eq : (box27034_3_gram197_left.bind (run row27034Orientation.signs 1 0x9062)) = box27034_3_gram198_run0 := by decide +kernel

private theorem box27034_3_gram198_run : box27034_3_gram197_left.bind (run row27034Orientation.signs 1 0x9062) = box27034_3_gram198_run0 :=
  box27034_3_gram198_run0_eq

private def box27034_3_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram198_run0 0 0 4 6 (-158156286363845) false).map Grid.toRows)
private def box27034_3_gram198_left : Option (Grid 12) := box27034_3_gram198_leftRows.map Grid.ofRows
private theorem box27034_3_gram198_left_eq : splitChild? row27034Orientation.signs box27034_3_gram198_run0 0 0 4 6 (-158156286363845) false = box27034_3_gram198_left := by decide +kernel

private def box27034_3_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram198_run0 0 0 4 6 (-158156286363845) true).map Grid.toRows)
private def box27034_3_gram198_right : Option (Grid 12) := box27034_3_gram198_rightRows.map Grid.ofRows
private theorem box27034_3_gram198_right_eq : splitChild? row27034Orientation.signs box27034_3_gram198_run0 0 0 4 6 (-158156286363845) true = box27034_3_gram198_right := by decide +kernel

private def box27034_3_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram198_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_3_gram199_run0 : Option (Grid 12) := box27034_3_gram199_run0Rows.map Grid.ofRows
private theorem box27034_3_gram199_run0_eq : (box27034_3_gram198_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_3_gram199_run0 := by decide +kernel

private theorem box27034_3_gram199_run : box27034_3_gram198_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_3_gram199_run0 :=
  box27034_3_gram199_run0_eq

private def box27034_3_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram199_run0 0 0 0 11 (38674433484403) false).map Grid.toRows)
private def box27034_3_gram199_left : Option (Grid 12) := box27034_3_gram199_leftRows.map Grid.ofRows
private theorem box27034_3_gram199_left_eq : splitChild? row27034Orientation.signs box27034_3_gram199_run0 0 0 0 11 (38674433484403) false = box27034_3_gram199_left := by decide +kernel

private def box27034_3_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram199_run0 0 0 0 11 (38674433484403) true).map Grid.toRows)
private def box27034_3_gram199_right : Option (Grid 12) := box27034_3_gram199_rightRows.map Grid.ofRows
private theorem box27034_3_gram199_right_eq : splitChild? row27034Orientation.signs box27034_3_gram199_run0 0 0 0 11 (38674433484403) true = box27034_3_gram199_right := by decide +kernel

private def box27034_3_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram199_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_3_gram200_run0 : Option (Grid 12) := box27034_3_gram200_run0Rows.map Grid.ofRows
private theorem box27034_3_gram200_run0_eq : (box27034_3_gram199_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_3_gram200_run0 := by decide +kernel

private theorem box27034_3_gram200_run : box27034_3_gram199_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_3_gram200_run0 :=
  box27034_3_gram200_run0_eq

private def box27034_3_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram200_run0 0 0 0 6 (134601616162643) false).map Grid.toRows)
private def box27034_3_gram200_left : Option (Grid 12) := box27034_3_gram200_leftRows.map Grid.ofRows
private theorem box27034_3_gram200_left_eq : splitChild? row27034Orientation.signs box27034_3_gram200_run0 0 0 0 6 (134601616162643) false = box27034_3_gram200_left := by decide +kernel

private def box27034_3_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram200_run0 0 0 0 6 (134601616162643) true).map Grid.toRows)
private def box27034_3_gram200_right : Option (Grid 12) := box27034_3_gram200_rightRows.map Grid.ofRows
private theorem box27034_3_gram200_right_eq : splitChild? row27034Orientation.signs box27034_3_gram200_run0 0 0 0 6 (134601616162643) true = box27034_3_gram200_right := by decide +kernel

private def box27034_3_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram200_left.bind (run row27034Orientation.signs 3 0x90b69062b260))).map Grid.toRows)
private def box27034_3_gram201_run0 : Option (Grid 12) := box27034_3_gram201_run0Rows.map Grid.ofRows
private theorem box27034_3_gram201_run0_eq : (box27034_3_gram200_left.bind (run row27034Orientation.signs 3 0x90b69062b260)) = box27034_3_gram201_run0 := by decide +kernel

private theorem box27034_3_gram201_run : box27034_3_gram200_left.bind (run row27034Orientation.signs 3 0x90b69062b260) = box27034_3_gram201_run0 :=
  box27034_3_gram201_run0_eq

private def box27034_3_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram201_run0 0 0 4 6 (-181710956565045) false).map Grid.toRows)
private def box27034_3_gram201_left : Option (Grid 12) := box27034_3_gram201_leftRows.map Grid.ofRows
private theorem box27034_3_gram201_left_eq : splitChild? row27034Orientation.signs box27034_3_gram201_run0 0 0 4 6 (-181710956565045) false = box27034_3_gram201_left := by decide +kernel

private def box27034_3_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram201_run0 0 0 4 6 (-181710956565045) true).map Grid.toRows)
private def box27034_3_gram201_right : Option (Grid 12) := box27034_3_gram201_rightRows.map Grid.ofRows
private theorem box27034_3_gram201_right_eq : splitChild? row27034Orientation.signs box27034_3_gram201_run0 0 0 4 6 (-181710956565045) true = box27034_3_gram201_right := by decide +kernel

private def box27034_3_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram201_left.bind (run row27034Orientation.signs 10 0xb940b92090b4b094906292b090b6b496b964b460))).map Grid.toRows)
private def box27034_3_gram202_run0 : Option (Grid 12) := box27034_3_gram202_run0Rows.map Grid.ofRows
private theorem box27034_3_gram202_run0_eq : (box27034_3_gram201_left.bind (run row27034Orientation.signs 10 0xb940b92090b4b094906292b090b6b496b964b460)) = box27034_3_gram202_run0 := by decide +kernel

private theorem box27034_3_gram202_run : box27034_3_gram201_left.bind (run row27034Orientation.signs 10 0xb940b92090b4b094906292b090b6b496b964b460) = box27034_3_gram202_run0 :=
  box27034_3_gram202_run0_eq

def box27034_3_gram202 : Tree 12 := .close 10 0xb940b92090b4b094906292b090b6b496b964b460
private theorem box27034_3_gram202_checked : box27034_3_gram202.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram201_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram202_run (by decide +kernel)

private def box27034_3_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram201_right.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460))).map Grid.toRows)
private def box27034_3_gram203_run0 : Option (Grid 12) := box27034_3_gram203_run0Rows.map Grid.ofRows
private theorem box27034_3_gram203_run0_eq : (box27034_3_gram201_right.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460)) = box27034_3_gram203_run0 := by decide +kernel

private theorem box27034_3_gram203_run : box27034_3_gram201_right.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460) = box27034_3_gram203_run0 :=
  box27034_3_gram203_run0_eq

def box27034_3_gram203 : Tree 12 := .close 6 0xb960b92092b690b4b964b460
private theorem box27034_3_gram203_checked : box27034_3_gram203.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram201_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram203_run (by decide +kernel)

def box27034_3_gram201 : Tree 12 := .split 3 0x90b69062b260 4 6 (-181710956565045) box27034_3_gram202 box27034_3_gram203
private theorem box27034_3_gram201_checked : box27034_3_gram201.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram200_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram201_run box27034_3_gram201_left_eq box27034_3_gram201_right_eq box27034_3_gram202_checked box27034_3_gram203_checked

private def box27034_3_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram200_right.bind (run row27034Orientation.signs 3 0x90b6b460b260))).map Grid.toRows)
private def box27034_3_gram204_run0 : Option (Grid 12) := box27034_3_gram204_run0Rows.map Grid.ofRows
private theorem box27034_3_gram204_run0_eq : (box27034_3_gram200_right.bind (run row27034Orientation.signs 3 0x90b6b460b260)) = box27034_3_gram204_run0 := by decide +kernel

private theorem box27034_3_gram204_run : box27034_3_gram200_right.bind (run row27034Orientation.signs 3 0x90b6b460b260) = box27034_3_gram204_run0 :=
  box27034_3_gram204_run0_eq

private def box27034_3_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram204_run0 0 0 4 6 (-181710956565045) false).map Grid.toRows)
private def box27034_3_gram204_left : Option (Grid 12) := box27034_3_gram204_leftRows.map Grid.ofRows
private theorem box27034_3_gram204_left_eq : splitChild? row27034Orientation.signs box27034_3_gram204_run0 0 0 4 6 (-181710956565045) false = box27034_3_gram204_left := by decide +kernel

private def box27034_3_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram204_run0 0 0 4 6 (-181710956565045) true).map Grid.toRows)
private def box27034_3_gram204_right : Option (Grid 12) := box27034_3_gram204_rightRows.map Grid.ofRows
private theorem box27034_3_gram204_right_eq : splitChild? row27034Orientation.signs box27034_3_gram204_run0 0 0 4 6 (-181710956565045) true = box27034_3_gram204_right := by decide +kernel

private def box27034_3_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram204_left.bind (run row27034Orientation.signs 5 0xb094906292b6b964b460))).map Grid.toRows)
private def box27034_3_gram205_run0 : Option (Grid 12) := box27034_3_gram205_run0Rows.map Grid.ofRows
private theorem box27034_3_gram205_run0_eq : (box27034_3_gram204_left.bind (run row27034Orientation.signs 5 0xb094906292b6b964b460)) = box27034_3_gram205_run0 := by decide +kernel

private theorem box27034_3_gram205_run : box27034_3_gram204_left.bind (run row27034Orientation.signs 5 0xb094906292b6b964b460) = box27034_3_gram205_run0 :=
  box27034_3_gram205_run0_eq

def box27034_3_gram205 : Tree 12 := .close 5 0xb094906292b6b964b460
private theorem box27034_3_gram205_checked : box27034_3_gram205.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram204_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram205_run (by decide +kernel)

private def box27034_3_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram204_right.bind (run row27034Orientation.signs 7 0x60949064906292b092b690b4b964))).map Grid.toRows)
private def box27034_3_gram206_run0 : Option (Grid 12) := box27034_3_gram206_run0Rows.map Grid.ofRows
private theorem box27034_3_gram206_run0_eq : (box27034_3_gram204_right.bind (run row27034Orientation.signs 7 0x60949064906292b092b690b4b964)) = box27034_3_gram206_run0 := by decide +kernel

private theorem box27034_3_gram206_run : box27034_3_gram204_right.bind (run row27034Orientation.signs 7 0x60949064906292b092b690b4b964) = box27034_3_gram206_run0 :=
  box27034_3_gram206_run0_eq

def box27034_3_gram206 : Tree 12 := .close 7 0x60949064906292b092b690b4b964
private theorem box27034_3_gram206_checked : box27034_3_gram206.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram204_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram206_run (by decide +kernel)

def box27034_3_gram204 : Tree 12 := .split 3 0x90b6b460b260 4 6 (-181710956565045) box27034_3_gram205 box27034_3_gram206
private theorem box27034_3_gram204_checked : box27034_3_gram204.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram200_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram204_run box27034_3_gram204_left_eq box27034_3_gram204_right_eq box27034_3_gram205_checked box27034_3_gram206_checked

def box27034_3_gram200 : Tree 12 := .split 1 0xb410 0 6 (134601616162643) box27034_3_gram201 box27034_3_gram204
private theorem box27034_3_gram200_checked : box27034_3_gram200.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram199_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram200_run box27034_3_gram200_left_eq box27034_3_gram200_right_eq box27034_3_gram201_checked box27034_3_gram204_checked

private def box27034_3_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram199_right.bind (run row27034Orientation.signs 3 0xb310b140b410))).map Grid.toRows)
private def box27034_3_gram207_run0 : Option (Grid 12) := box27034_3_gram207_run0Rows.map Grid.ofRows
private theorem box27034_3_gram207_run0_eq : (box27034_3_gram199_right.bind (run row27034Orientation.signs 3 0xb310b140b410)) = box27034_3_gram207_run0 := by decide +kernel

private theorem box27034_3_gram207_run : box27034_3_gram199_right.bind (run row27034Orientation.signs 3 0xb310b140b410) = box27034_3_gram207_run0 :=
  box27034_3_gram207_run0_eq

private def box27034_3_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram207_run0 0 0 0 6 (134601616162643) false).map Grid.toRows)
private def box27034_3_gram207_left : Option (Grid 12) := box27034_3_gram207_leftRows.map Grid.ofRows
private theorem box27034_3_gram207_left_eq : splitChild? row27034Orientation.signs box27034_3_gram207_run0 0 0 0 6 (134601616162643) false = box27034_3_gram207_left := by decide +kernel

private def box27034_3_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram207_run0 0 0 0 6 (134601616162643) true).map Grid.toRows)
private def box27034_3_gram207_right : Option (Grid 12) := box27034_3_gram207_rightRows.map Grid.ofRows
private theorem box27034_3_gram207_right_eq : splitChild? row27034Orientation.signs box27034_3_gram207_run0 0 0 0 6 (134601616162643) true = box27034_3_gram207_right := by decide +kernel

private def box27034_3_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram207_left.bind (run row27034Orientation.signs 3 0x90b69062b260))).map Grid.toRows)
private def box27034_3_gram208_run0 : Option (Grid 12) := box27034_3_gram208_run0Rows.map Grid.ofRows
private theorem box27034_3_gram208_run0_eq : (box27034_3_gram207_left.bind (run row27034Orientation.signs 3 0x90b69062b260)) = box27034_3_gram208_run0 := by decide +kernel

private theorem box27034_3_gram208_run : box27034_3_gram207_left.bind (run row27034Orientation.signs 3 0x90b69062b260) = box27034_3_gram208_run0 :=
  box27034_3_gram208_run0_eq

private def box27034_3_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram208_run0 0 0 4 6 (-181710956565045) false).map Grid.toRows)
private def box27034_3_gram208_left : Option (Grid 12) := box27034_3_gram208_leftRows.map Grid.ofRows
private theorem box27034_3_gram208_left_eq : splitChild? row27034Orientation.signs box27034_3_gram208_run0 0 0 4 6 (-181710956565045) false = box27034_3_gram208_left := by decide +kernel

private def box27034_3_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram208_run0 0 0 4 6 (-181710956565045) true).map Grid.toRows)
private def box27034_3_gram208_right : Option (Grid 12) := box27034_3_gram208_rightRows.map Grid.ofRows
private theorem box27034_3_gram208_right_eq : splitChild? row27034Orientation.signs box27034_3_gram208_run0 0 0 4 6 (-181710956565045) true = box27034_3_gram208_right := by decide +kernel

private def box27034_3_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram208_left.bind (run row27034Orientation.signs 16 0x109491439162906292b090b4b9649364906321b0b140b4966394936463406140))).map Grid.toRows)
private def box27034_3_gram209_run0 : Option (Grid 12) := box27034_3_gram209_run0Rows.map Grid.ofRows
private theorem box27034_3_gram209_run0_eq : (box27034_3_gram208_left.bind (run row27034Orientation.signs 16 0x109491439162906292b090b4b9649364906321b0b140b4966394936463406140)) = box27034_3_gram209_run0 := by decide +kernel

private theorem box27034_3_gram209_run : box27034_3_gram208_left.bind (run row27034Orientation.signs 16 0x109491439162906292b090b4b9649364906321b0b140b4966394936463406140) = box27034_3_gram209_run0 :=
  box27034_3_gram209_run0_eq

def box27034_3_gram209 : Tree 12 := .close 16 0x109491439162906292b090b4b9649364906321b0b140b4966394936463406140
private theorem box27034_3_gram209_checked : box27034_3_gram209.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram208_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram209_run (by decide +kernel)

private def box27034_3_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram208_right.bind (run row27034Orientation.signs 5 0xb92092b690b4b964b460))).map Grid.toRows)
private def box27034_3_gram210_run0 : Option (Grid 12) := box27034_3_gram210_run0Rows.map Grid.ofRows
private theorem box27034_3_gram210_run0_eq : (box27034_3_gram208_right.bind (run row27034Orientation.signs 5 0xb92092b690b4b964b460)) = box27034_3_gram210_run0 := by decide +kernel

private theorem box27034_3_gram210_run : box27034_3_gram208_right.bind (run row27034Orientation.signs 5 0xb92092b690b4b964b460) = box27034_3_gram210_run0 :=
  box27034_3_gram210_run0_eq

def box27034_3_gram210 : Tree 12 := .close 5 0xb92092b690b4b964b460
private theorem box27034_3_gram210_checked : box27034_3_gram210.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram208_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram210_run (by decide +kernel)

def box27034_3_gram208 : Tree 12 := .split 3 0x90b69062b260 4 6 (-181710956565045) box27034_3_gram209 box27034_3_gram210
private theorem box27034_3_gram208_checked : box27034_3_gram208.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram207_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram208_run box27034_3_gram208_left_eq box27034_3_gram208_right_eq box27034_3_gram209_checked box27034_3_gram210_checked

private def box27034_3_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram207_right.bind (run row27034Orientation.signs 32 0x429692b4b9634230b4206320429692b03240b9643241423121b0b140b4203210429692b021b0b140b42090b64296b96392b0b31090b6b963b140b420b310429692b0b140b4204296906292b0906292b690b6b9639364b2606340))).map Grid.toRows)
private def box27034_3_gram211_run0 : Option (Grid 12) := box27034_3_gram211_run0Rows.map Grid.ofRows
private theorem box27034_3_gram211_run0_eq : (box27034_3_gram207_right.bind (run row27034Orientation.signs 32 0x429692b4b9634230b4206320429692b03240b9643241423121b0b140b4203210429692b021b0b140b42090b64296b96392b0b31090b6b963b140b420b310429692b0b140b4204296906292b0906292b690b6b9639364b2606340)) = box27034_3_gram211_run0 := by decide +kernel

private def box27034_3_gram211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram211_run0.bind (run row27034Orientation.signs 13 0x429692b4b9634230b4206320429692b03240b9643241423121b0))).map Grid.toRows)
private def box27034_3_gram211_run32 : Option (Grid 12) := box27034_3_gram211_run32Rows.map Grid.ofRows
private theorem box27034_3_gram211_run32_eq : (box27034_3_gram211_run0.bind (run row27034Orientation.signs 13 0x429692b4b9634230b4206320429692b03240b9643241423121b0)) = box27034_3_gram211_run32 := by decide +kernel

private theorem box27034_3_gram211_run : box27034_3_gram207_right.bind (run row27034Orientation.signs 45 0x429692b4b9634230b4206320429692b03240b9643241423121b0b140b4203210429692b021b0b140b42090b64296b96392b0b31090b6b963b140b420b310429692b0b140b4204296906292b0906292b690b6b9639364b2606340) = box27034_3_gram211_run32 :=
  run_from_eq row27034Orientation.signs 32 13 0x429692b4b9634230b4206320429692b03240b9643241423121b0b140b4203210429692b021b0b140b42090b64296b96392b0b31090b6b963b140b420b310429692b0b140b4204296906292b0906292b690b6b9639364b2606340 box27034_3_gram211_run0_eq (box27034_3_gram211_run32_eq)

def box27034_3_gram211 : Tree 12 := .close 45 0x429692b4b9634230b4206320429692b03240b9643241423121b0b140b4203210429692b021b0b140b42090b64296b96392b0b31090b6b963b140b420b310429692b0b140b4204296906292b0906292b690b6b9639364b2606340
private theorem box27034_3_gram211_checked : box27034_3_gram211.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram207_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram211_run (by decide +kernel)

def box27034_3_gram207 : Tree 12 := .split 3 0xb310b140b410 0 6 (134601616162643) box27034_3_gram208 box27034_3_gram211
private theorem box27034_3_gram207_checked : box27034_3_gram207.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram199_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram207_run box27034_3_gram207_left_eq box27034_3_gram207_right_eq box27034_3_gram208_checked box27034_3_gram211_checked

def box27034_3_gram199 : Tree 12 := .split 2 0xb4966394 0 11 (38674433484403) box27034_3_gram200 box27034_3_gram207
private theorem box27034_3_gram199_checked : box27034_3_gram199.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram198_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram199_run box27034_3_gram199_left_eq box27034_3_gram199_right_eq box27034_3_gram200_checked box27034_3_gram207_checked

private theorem box27034_3_gram212_run : box27034_3_gram198_right.bind (run row27034Orientation.signs 0 0x0) = box27034_3_gram198_right :=
  run_from_zero row27034Orientation.signs 0 box27034_3_gram198_right

private def box27034_3_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram198_right 0 0 0 11 (38674433484403) false).map Grid.toRows)
private def box27034_3_gram212_left : Option (Grid 12) := box27034_3_gram212_leftRows.map Grid.ofRows
private theorem box27034_3_gram212_left_eq : splitChild? row27034Orientation.signs box27034_3_gram198_right 0 0 0 11 (38674433484403) false = box27034_3_gram212_left := by decide +kernel

private def box27034_3_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram198_right 0 0 0 11 (38674433484403) true).map Grid.toRows)
private def box27034_3_gram212_right : Option (Grid 12) := box27034_3_gram212_rightRows.map Grid.ofRows
private theorem box27034_3_gram212_right_eq : splitChild? row27034Orientation.signs box27034_3_gram198_right 0 0 0 11 (38674433484403) true = box27034_3_gram212_right := by decide +kernel

private def box27034_3_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram212_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_3_gram213_run0 : Option (Grid 12) := box27034_3_gram213_run0Rows.map Grid.ofRows
private theorem box27034_3_gram213_run0_eq : (box27034_3_gram212_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_3_gram213_run0 := by decide +kernel

private theorem box27034_3_gram213_run : box27034_3_gram212_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_3_gram213_run0 :=
  box27034_3_gram213_run0_eq

private def box27034_3_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram213_run0 0 0 0 6 (134601616162643) false).map Grid.toRows)
private def box27034_3_gram213_left : Option (Grid 12) := box27034_3_gram213_leftRows.map Grid.ofRows
private theorem box27034_3_gram213_left_eq : splitChild? row27034Orientation.signs box27034_3_gram213_run0 0 0 0 6 (134601616162643) false = box27034_3_gram213_left := by decide +kernel

private def box27034_3_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram213_run0 0 0 0 6 (134601616162643) true).map Grid.toRows)
private def box27034_3_gram213_right : Option (Grid 12) := box27034_3_gram213_rightRows.map Grid.ofRows
private theorem box27034_3_gram213_right_eq : splitChild? row27034Orientation.signs box27034_3_gram213_run0 0 0 0 6 (134601616162643) true = box27034_3_gram213_right := by decide +kernel

private def box27034_3_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram213_left.bind (run row27034Orientation.signs 10 0xb09690b4b964b94290b6b496b94242b0b460b260))).map Grid.toRows)
private def box27034_3_gram214_run0 : Option (Grid 12) := box27034_3_gram214_run0Rows.map Grid.ofRows
private theorem box27034_3_gram214_run0_eq : (box27034_3_gram213_left.bind (run row27034Orientation.signs 10 0xb09690b4b964b94290b6b496b94242b0b460b260)) = box27034_3_gram214_run0 := by decide +kernel

private theorem box27034_3_gram214_run : box27034_3_gram213_left.bind (run row27034Orientation.signs 10 0xb09690b4b964b94290b6b496b94242b0b460b260) = box27034_3_gram214_run0 :=
  box27034_3_gram214_run0_eq

def box27034_3_gram214 : Tree 12 := .close 10 0xb09690b4b964b94290b6b496b94242b0b460b260
private theorem box27034_3_gram214_checked : box27034_3_gram214.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram213_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram214_run (by decide +kernel)

private def box27034_3_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram213_right.bind (run row27034Orientation.signs 16 0x6240429692b3b963b3109364b34063403240b140631042b0b460b26061406120))).map Grid.toRows)
private def box27034_3_gram215_run0 : Option (Grid 12) := box27034_3_gram215_run0Rows.map Grid.ofRows
private theorem box27034_3_gram215_run0_eq : (box27034_3_gram213_right.bind (run row27034Orientation.signs 16 0x6240429692b3b963b3109364b34063403240b140631042b0b460b26061406120)) = box27034_3_gram215_run0 := by decide +kernel

private theorem box27034_3_gram215_run : box27034_3_gram213_right.bind (run row27034Orientation.signs 16 0x6240429692b3b963b3109364b34063403240b140631042b0b460b26061406120) = box27034_3_gram215_run0 :=
  box27034_3_gram215_run0_eq

def box27034_3_gram215 : Tree 12 := .close 16 0x6240429692b3b963b3109364b34063403240b140631042b0b460b26061406120
private theorem box27034_3_gram215_checked : box27034_3_gram215.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram213_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram215_run (by decide +kernel)

def box27034_3_gram213 : Tree 12 := .split 1 0xb410 0 6 (134601616162643) box27034_3_gram214 box27034_3_gram215
private theorem box27034_3_gram213_checked : box27034_3_gram213.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram212_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram213_run box27034_3_gram213_left_eq box27034_3_gram213_right_eq box27034_3_gram214_checked box27034_3_gram215_checked

private def box27034_3_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram212_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_3_gram216_run0 : Option (Grid 12) := box27034_3_gram216_run0Rows.map Grid.ofRows
private theorem box27034_3_gram216_run0_eq : (box27034_3_gram212_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_3_gram216_run0 := by decide +kernel

private theorem box27034_3_gram216_run : box27034_3_gram212_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_3_gram216_run0 :=
  box27034_3_gram216_run0_eq

private def box27034_3_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram216_run0 0 0 0 6 (134601616162643) false).map Grid.toRows)
private def box27034_3_gram216_left : Option (Grid 12) := box27034_3_gram216_leftRows.map Grid.ofRows
private theorem box27034_3_gram216_left_eq : splitChild? row27034Orientation.signs box27034_3_gram216_run0 0 0 0 6 (134601616162643) false = box27034_3_gram216_left := by decide +kernel

private def box27034_3_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram216_run0 0 0 0 6 (134601616162643) true).map Grid.toRows)
private def box27034_3_gram216_right : Option (Grid 12) := box27034_3_gram216_rightRows.map Grid.ofRows
private theorem box27034_3_gram216_right_eq : splitChild? row27034Orientation.signs box27034_3_gram216_run0 0 0 0 6 (134601616162643) true = box27034_3_gram216_right := by decide +kernel

private def box27034_3_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram216_left.bind (run row27034Orientation.signs 9 0xb094b96490b6b496b964b94242b0b460b260))).map Grid.toRows)
private def box27034_3_gram217_run0 : Option (Grid 12) := box27034_3_gram217_run0Rows.map Grid.ofRows
private theorem box27034_3_gram217_run0_eq : (box27034_3_gram216_left.bind (run row27034Orientation.signs 9 0xb094b96490b6b496b964b94242b0b460b260)) = box27034_3_gram217_run0 := by decide +kernel

private theorem box27034_3_gram217_run : box27034_3_gram216_left.bind (run row27034Orientation.signs 9 0xb094b96490b6b496b964b94242b0b460b260) = box27034_3_gram217_run0 :=
  box27034_3_gram217_run0_eq

def box27034_3_gram217 : Tree 12 := .close 9 0xb094b96490b6b496b964b94242b0b460b260
private theorem box27034_3_gram217_checked : box27034_3_gram217.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram216_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram217_run (by decide +kernel)

private def box27034_3_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram216_right.bind (run row27034Orientation.signs 14 0x429692b3b963b3403240936442b0b460b4106310b260b16061406120))).map Grid.toRows)
private def box27034_3_gram218_run0 : Option (Grid 12) := box27034_3_gram218_run0Rows.map Grid.ofRows
private theorem box27034_3_gram218_run0_eq : (box27034_3_gram216_right.bind (run row27034Orientation.signs 14 0x429692b3b963b3403240936442b0b460b4106310b260b16061406120)) = box27034_3_gram218_run0 := by decide +kernel

private theorem box27034_3_gram218_run : box27034_3_gram216_right.bind (run row27034Orientation.signs 14 0x429692b3b963b3403240936442b0b460b4106310b260b16061406120) = box27034_3_gram218_run0 :=
  box27034_3_gram218_run0_eq

def box27034_3_gram218 : Tree 12 := .close 14 0x429692b3b963b3403240936442b0b460b4106310b260b16061406120
private theorem box27034_3_gram218_checked : box27034_3_gram218.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram216_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram218_run (by decide +kernel)

def box27034_3_gram216 : Tree 12 := .split 1 0xb410 0 6 (134601616162643) box27034_3_gram217 box27034_3_gram218
private theorem box27034_3_gram216_checked : box27034_3_gram216.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram212_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram216_run box27034_3_gram216_left_eq box27034_3_gram216_right_eq box27034_3_gram217_checked box27034_3_gram218_checked

def box27034_3_gram212 : Tree 12 := .split 0 0x0 0 11 (38674433484403) box27034_3_gram213 box27034_3_gram216
private theorem box27034_3_gram212_checked : box27034_3_gram212.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram198_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram212_run box27034_3_gram212_left_eq box27034_3_gram212_right_eq box27034_3_gram213_checked box27034_3_gram216_checked

def box27034_3_gram198 : Tree 12 := .split 1 0x9062 4 6 (-158156286363845) box27034_3_gram199 box27034_3_gram212
private theorem box27034_3_gram198_checked : box27034_3_gram198.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram197_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram198_run box27034_3_gram198_left_eq box27034_3_gram198_right_eq box27034_3_gram199_checked box27034_3_gram212_checked

private def box27034_3_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram197_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_3_gram219_run0 : Option (Grid 12) := box27034_3_gram219_run0Rows.map Grid.ofRows
private theorem box27034_3_gram219_run0_eq : (box27034_3_gram197_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_3_gram219_run0 := by decide +kernel

private theorem box27034_3_gram219_run : box27034_3_gram197_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_3_gram219_run0 :=
  box27034_3_gram219_run0_eq

private def box27034_3_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram219_run0 0 0 4 6 (-158156286363845) false).map Grid.toRows)
private def box27034_3_gram219_left : Option (Grid 12) := box27034_3_gram219_leftRows.map Grid.ofRows
private theorem box27034_3_gram219_left_eq : splitChild? row27034Orientation.signs box27034_3_gram219_run0 0 0 4 6 (-158156286363845) false = box27034_3_gram219_left := by decide +kernel

private def box27034_3_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram219_run0 0 0 4 6 (-158156286363845) true).map Grid.toRows)
private def box27034_3_gram219_right : Option (Grid 12) := box27034_3_gram219_rightRows.map Grid.ofRows
private theorem box27034_3_gram219_right_eq : splitChild? row27034Orientation.signs box27034_3_gram219_run0 0 0 4 6 (-158156286363845) true = box27034_3_gram219_right := by decide +kernel

private def box27034_3_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram219_left.bind (run row27034Orientation.signs 32 0x324042963296423192b0321092b6b9639063b0629062b26121b092b642969364b96360b2b261643121b0b1406140b3106310936460b2b062b261643121b0b460b1406140631060b2b062b26121b0b460b140614060b2b062b26121b0b140b062b26121b0b460b140614060b2b062b261b4602160b140614060b2b062b2612160b1406394b4606140))).map Grid.toRows)
private def box27034_3_gram220_run0 : Option (Grid 12) := box27034_3_gram220_run0Rows.map Grid.ofRows
private theorem box27034_3_gram220_run0_eq : (box27034_3_gram219_left.bind (run row27034Orientation.signs 32 0x324042963296423192b0321092b6b9639063b0629062b26121b092b642969364b96360b2b261643121b0b1406140b3106310936460b2b062b261643121b0b460b1406140631060b2b062b26121b0b460b140614060b2b062b26121b0b140b062b26121b0b460b140614060b2b062b261b4602160b140614060b2b062b2612160b1406394b4606140)) = box27034_3_gram220_run0 := by decide +kernel

private def box27034_3_gram220_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram220_run0.bind (run row27034Orientation.signs 32 0x324042963296423192b0321092b6b9639063b0629062b26121b092b642969364b96360b2b261643121b0b1406140b3106310936460b2b062b261643121b0b460b1406140631060b2))).map Grid.toRows)
private def box27034_3_gram220_run32 : Option (Grid 12) := box27034_3_gram220_run32Rows.map Grid.ofRows
private theorem box27034_3_gram220_run32_eq : (box27034_3_gram220_run0.bind (run row27034Orientation.signs 32 0x324042963296423192b0321092b6b9639063b0629062b26121b092b642969364b96360b2b261643121b0b1406140b3106310936460b2b062b261643121b0b460b1406140631060b2)) = box27034_3_gram220_run32 := by decide +kernel

private def box27034_3_gram220_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram220_run32.bind (run row27034Orientation.signs 4 0x3240429632964231))).map Grid.toRows)
private def box27034_3_gram220_run64 : Option (Grid 12) := box27034_3_gram220_run64Rows.map Grid.ofRows
private theorem box27034_3_gram220_run64_eq : (box27034_3_gram220_run32.bind (run row27034Orientation.signs 4 0x3240429632964231)) = box27034_3_gram220_run64 := by decide +kernel

private theorem box27034_3_gram220_run : box27034_3_gram219_left.bind (run row27034Orientation.signs 68 0x324042963296423192b0321092b6b9639063b0629062b26121b092b642969364b96360b2b261643121b0b1406140b3106310936460b2b062b261643121b0b460b1406140631060b2b062b26121b0b460b140614060b2b062b26121b0b140b062b26121b0b460b140614060b2b062b261b4602160b140614060b2b062b2612160b1406394b4606140) = box27034_3_gram220_run64 :=
  run_from_eq row27034Orientation.signs 32 36 0x324042963296423192b0321092b6b9639063b0629062b26121b092b642969364b96360b2b261643121b0b1406140b3106310936460b2b062b261643121b0b460b1406140631060b2b062b26121b0b460b140614060b2b062b26121b0b140b062b26121b0b460b140614060b2b062b261b4602160b140614060b2b062b2612160b1406394b4606140 box27034_3_gram220_run0_eq (run_from_eq row27034Orientation.signs 32 4 0x324042963296423192b0321092b6b9639063b0629062b26121b092b642969364b96360b2b261643121b0b1406140b3106310936460b2b062b261643121b0b460b1406140631060b2 box27034_3_gram220_run32_eq (box27034_3_gram220_run64_eq))

def box27034_3_gram220 : Tree 12 := .close 68 0x324042963296423192b0321092b6b9639063b0629062b26121b092b642969364b96360b2b261643121b0b1406140b3106310936460b2b062b261643121b0b460b1406140631060b2b062b26121b0b460b140614060b2b062b26121b0b140b062b26121b0b460b140614060b2b062b261b4602160b140614060b2b062b2612160b1406394b4606140
private theorem box27034_3_gram220_checked : box27034_3_gram220.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram219_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram220_run (by decide +kernel)

private theorem box27034_3_gram221_run : box27034_3_gram219_right.bind (run row27034Orientation.signs 0 0x0) = box27034_3_gram219_right :=
  run_from_zero row27034Orientation.signs 0 box27034_3_gram219_right

private def box27034_3_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram219_right 0 0 0 6 (181710956565044) false).map Grid.toRows)
private def box27034_3_gram221_left : Option (Grid 12) := box27034_3_gram221_leftRows.map Grid.ofRows
private theorem box27034_3_gram221_left_eq : splitChild? row27034Orientation.signs box27034_3_gram219_right 0 0 0 6 (181710956565044) false = box27034_3_gram221_left := by decide +kernel

private def box27034_3_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram219_right 0 0 0 6 (181710956565044) true).map Grid.toRows)
private def box27034_3_gram221_right : Option (Grid 12) := box27034_3_gram221_rightRows.map Grid.ofRows
private theorem box27034_3_gram221_right_eq : splitChild? row27034Orientation.signs box27034_3_gram219_right 0 0 0 6 (181710956565044) true = box27034_3_gram221_right := by decide +kernel

private def box27034_3_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram221_left.bind (run row27034Orientation.signs 5 0x42b0b260421021606140))).map Grid.toRows)
private def box27034_3_gram222_run0 : Option (Grid 12) := box27034_3_gram222_run0Rows.map Grid.ofRows
private theorem box27034_3_gram222_run0_eq : (box27034_3_gram221_left.bind (run row27034Orientation.signs 5 0x42b0b260421021606140)) = box27034_3_gram222_run0 := by decide +kernel

private theorem box27034_3_gram222_run : box27034_3_gram221_left.bind (run row27034Orientation.signs 5 0x42b0b260421021606140) = box27034_3_gram222_run0 :=
  box27034_3_gram222_run0_eq

private def box27034_3_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram222_run0 0 0 4 6 (-134601616162645) false).map Grid.toRows)
private def box27034_3_gram222_left : Option (Grid 12) := box27034_3_gram222_leftRows.map Grid.ofRows
private theorem box27034_3_gram222_left_eq : splitChild? row27034Orientation.signs box27034_3_gram222_run0 0 0 4 6 (-134601616162645) false = box27034_3_gram222_left := by decide +kernel

private def box27034_3_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram222_run0 0 0 4 6 (-134601616162645) true).map Grid.toRows)
private def box27034_3_gram222_right : Option (Grid 12) := box27034_3_gram222_rightRows.map Grid.ofRows
private theorem box27034_3_gram222_right_eq : splitChild? row27034Orientation.signs box27034_3_gram222_run0 0 0 4 6 (-134601616162645) true = box27034_3_gram222_right := by decide +kernel

private def box27034_3_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram222_left.bind (run row27034Orientation.signs 10 0x4296923191439364634032106394426021606140))).map Grid.toRows)
private def box27034_3_gram223_run0 : Option (Grid 12) := box27034_3_gram223_run0Rows.map Grid.ofRows
private theorem box27034_3_gram223_run0_eq : (box27034_3_gram222_left.bind (run row27034Orientation.signs 10 0x4296923191439364634032106394426021606140)) = box27034_3_gram223_run0 := by decide +kernel

private theorem box27034_3_gram223_run : box27034_3_gram222_left.bind (run row27034Orientation.signs 10 0x4296923191439364634032106394426021606140) = box27034_3_gram223_run0 :=
  box27034_3_gram223_run0_eq

def box27034_3_gram223 : Tree 12 := .close 10 0x4296923191439364634032106394426021606140
private theorem box27034_3_gram223_checked : box27034_3_gram223.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram222_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram223_run (by decide +kernel)

private def box27034_3_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram222_right.bind (run row27034Orientation.signs 9 0x429692313210936491644260216063406140))).map Grid.toRows)
private def box27034_3_gram224_run0 : Option (Grid 12) := box27034_3_gram224_run0Rows.map Grid.ofRows
private theorem box27034_3_gram224_run0_eq : (box27034_3_gram222_right.bind (run row27034Orientation.signs 9 0x429692313210936491644260216063406140)) = box27034_3_gram224_run0 := by decide +kernel

private theorem box27034_3_gram224_run : box27034_3_gram222_right.bind (run row27034Orientation.signs 9 0x429692313210936491644260216063406140) = box27034_3_gram224_run0 :=
  box27034_3_gram224_run0_eq

def box27034_3_gram224 : Tree 12 := .close 9 0x429692313210936491644260216063406140
private theorem box27034_3_gram224_checked : box27034_3_gram224.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram222_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram224_run (by decide +kernel)

def box27034_3_gram222 : Tree 12 := .split 5 0x42b0b260421021606140 4 6 (-134601616162645) box27034_3_gram223 box27034_3_gram224
private theorem box27034_3_gram222_checked : box27034_3_gram222.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram221_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram222_run box27034_3_gram222_left_eq box27034_3_gram222_right_eq box27034_3_gram223_checked box27034_3_gram224_checked

private def box27034_3_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram221_right.bind (run row27034Orientation.signs 27 0x429692b3b963423121b0b260b160b140b31063103210936460b2b162b062b460b26021606140631060b2b062b261b160216061406120))).map Grid.toRows)
private def box27034_3_gram225_run0 : Option (Grid 12) := box27034_3_gram225_run0Rows.map Grid.ofRows
private theorem box27034_3_gram225_run0_eq : (box27034_3_gram221_right.bind (run row27034Orientation.signs 27 0x429692b3b963423121b0b260b160b140b31063103210936460b2b162b062b460b26021606140631060b2b062b261b160216061406120)) = box27034_3_gram225_run0 := by decide +kernel

private theorem box27034_3_gram225_run : box27034_3_gram221_right.bind (run row27034Orientation.signs 27 0x429692b3b963423121b0b260b160b140b31063103210936460b2b162b062b460b26021606140631060b2b062b261b160216061406120) = box27034_3_gram225_run0 :=
  box27034_3_gram225_run0_eq

def box27034_3_gram225 : Tree 12 := .close 27 0x429692b3b963423121b0b260b160b140b31063103210936460b2b162b062b460b26021606140631060b2b062b261b160216061406120
private theorem box27034_3_gram225_checked : box27034_3_gram225.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram221_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram225_run (by decide +kernel)

def box27034_3_gram221 : Tree 12 := .split 0 0x0 0 6 (181710956565044) box27034_3_gram222 box27034_3_gram225
private theorem box27034_3_gram221_checked : box27034_3_gram221.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram219_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram221_run box27034_3_gram221_left_eq box27034_3_gram221_right_eq box27034_3_gram222_checked box27034_3_gram225_checked

def box27034_3_gram219 : Tree 12 := .split 1 0x6120 4 6 (-158156286363845) box27034_3_gram220 box27034_3_gram221
private theorem box27034_3_gram219_checked : box27034_3_gram219.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram197_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram219_run box27034_3_gram219_left_eq box27034_3_gram219_right_eq box27034_3_gram220_checked box27034_3_gram221_checked

def box27034_3_gram197 : Tree 12 := .split 0 0x0 0 6 (158156286363844) box27034_3_gram198 box27034_3_gram219
private theorem box27034_3_gram197_checked : box27034_3_gram197.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram196_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram197_run box27034_3_gram197_left_eq box27034_3_gram197_right_eq box27034_3_gram198_checked box27034_3_gram219_checked

private theorem box27034_3_gram226_run : box27034_3_gram196_right.bind (run row27034Orientation.signs 0 0x0) = box27034_3_gram196_right :=
  run_from_zero row27034Orientation.signs 0 box27034_3_gram196_right

private def box27034_3_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram196_right 0 0 0 6 (158156286363844) false).map Grid.toRows)
private def box27034_3_gram226_left : Option (Grid 12) := box27034_3_gram226_leftRows.map Grid.ofRows
private theorem box27034_3_gram226_left_eq : splitChild? row27034Orientation.signs box27034_3_gram196_right 0 0 0 6 (158156286363844) false = box27034_3_gram226_left := by decide +kernel

private def box27034_3_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram196_right 0 0 0 6 (158156286363844) true).map Grid.toRows)
private def box27034_3_gram226_right : Option (Grid 12) := box27034_3_gram226_rightRows.map Grid.ofRows
private theorem box27034_3_gram226_right_eq : splitChild? row27034Orientation.signs box27034_3_gram196_right 0 0 0 6 (158156286363844) true = box27034_3_gram226_right := by decide +kernel

private theorem box27034_3_gram227_run : box27034_3_gram226_left.bind (run row27034Orientation.signs 0 0x0) = box27034_3_gram226_left :=
  run_from_zero row27034Orientation.signs 0 box27034_3_gram226_left

private def box27034_3_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram226_left 0 0 4 6 (-158156286363845) false).map Grid.toRows)
private def box27034_3_gram227_left : Option (Grid 12) := box27034_3_gram227_leftRows.map Grid.ofRows
private theorem box27034_3_gram227_left_eq : splitChild? row27034Orientation.signs box27034_3_gram226_left 0 0 4 6 (-158156286363845) false = box27034_3_gram227_left := by decide +kernel

private def box27034_3_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram226_left 0 0 4 6 (-158156286363845) true).map Grid.toRows)
private def box27034_3_gram227_right : Option (Grid 12) := box27034_3_gram227_rightRows.map Grid.ofRows
private theorem box27034_3_gram227_right_eq : splitChild? row27034Orientation.signs box27034_3_gram226_left 0 0 4 6 (-158156286363845) true = box27034_3_gram227_right := by decide +kernel

private def box27034_3_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram227_left.bind (run row27034Orientation.signs 3 0xb49642966394))).map Grid.toRows)
private def box27034_3_gram228_run0 : Option (Grid 12) := box27034_3_gram228_run0Rows.map Grid.ofRows
private theorem box27034_3_gram228_run0_eq : (box27034_3_gram227_left.bind (run row27034Orientation.signs 3 0xb49642966394)) = box27034_3_gram228_run0 := by decide +kernel

private theorem box27034_3_gram228_run : box27034_3_gram227_left.bind (run row27034Orientation.signs 3 0xb49642966394) = box27034_3_gram228_run0 :=
  box27034_3_gram228_run0_eq

private def box27034_3_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram228_run0 0 0 0 11 (86271917279215) false).map Grid.toRows)
private def box27034_3_gram228_left : Option (Grid 12) := box27034_3_gram228_leftRows.map Grid.ofRows
private theorem box27034_3_gram228_left_eq : splitChild? row27034Orientation.signs box27034_3_gram228_run0 0 0 0 11 (86271917279215) false = box27034_3_gram228_left := by decide +kernel

private def box27034_3_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram228_run0 0 0 0 11 (86271917279215) true).map Grid.toRows)
private def box27034_3_gram228_right : Option (Grid 12) := box27034_3_gram228_rightRows.map Grid.ofRows
private theorem box27034_3_gram228_right_eq : splitChild? row27034Orientation.signs box27034_3_gram228_run0 0 0 0 11 (86271917279215) true = box27034_3_gram228_right := by decide +kernel

private def box27034_3_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram228_left.bind (run row27034Orientation.signs 2 0xb140b310))).map Grid.toRows)
private def box27034_3_gram229_run0 : Option (Grid 12) := box27034_3_gram229_run0Rows.map Grid.ofRows
private theorem box27034_3_gram229_run0_eq : (box27034_3_gram228_left.bind (run row27034Orientation.signs 2 0xb140b310)) = box27034_3_gram229_run0 := by decide +kernel

private theorem box27034_3_gram229_run : box27034_3_gram228_left.bind (run row27034Orientation.signs 2 0xb140b310) = box27034_3_gram229_run0 :=
  box27034_3_gram229_run0_eq

private def box27034_3_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram229_run0 0 0 0 6 (134601616162643) false).map Grid.toRows)
private def box27034_3_gram229_left : Option (Grid 12) := box27034_3_gram229_leftRows.map Grid.ofRows
private theorem box27034_3_gram229_left_eq : splitChild? row27034Orientation.signs box27034_3_gram229_run0 0 0 0 6 (134601616162643) false = box27034_3_gram229_left := by decide +kernel

private def box27034_3_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram229_run0 0 0 0 6 (134601616162643) true).map Grid.toRows)
private def box27034_3_gram229_right : Option (Grid 12) := box27034_3_gram229_rightRows.map Grid.ofRows
private theorem box27034_3_gram229_right_eq : splitChild? row27034Orientation.signs box27034_3_gram229_run0 0 0 0 6 (134601616162643) true = box27034_3_gram229_right := by decide +kernel

private def box27034_3_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram229_left.bind (run row27034Orientation.signs 3 0x9364b2606340))).map Grid.toRows)
private def box27034_3_gram230_run0 : Option (Grid 12) := box27034_3_gram230_run0Rows.map Grid.ofRows
private theorem box27034_3_gram230_run0_eq : (box27034_3_gram229_left.bind (run row27034Orientation.signs 3 0x9364b2606340)) = box27034_3_gram230_run0 := by decide +kernel

private theorem box27034_3_gram230_run : box27034_3_gram229_left.bind (run row27034Orientation.signs 3 0x9364b2606340) = box27034_3_gram230_run0 :=
  box27034_3_gram230_run0_eq

private def box27034_3_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram230_run0 0 0 4 6 (-181710956565045) false).map Grid.toRows)
private def box27034_3_gram230_left : Option (Grid 12) := box27034_3_gram230_leftRows.map Grid.ofRows
private theorem box27034_3_gram230_left_eq : splitChild? row27034Orientation.signs box27034_3_gram230_run0 0 0 4 6 (-181710956565045) false = box27034_3_gram230_left := by decide +kernel

private def box27034_3_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram230_run0 0 0 4 6 (-181710956565045) true).map Grid.toRows)
private def box27034_3_gram230_right : Option (Grid 12) := box27034_3_gram230_rightRows.map Grid.ofRows
private theorem box27034_3_gram230_right_eq : splitChild? row27034Orientation.signs box27034_3_gram230_run0 0 0 4 6 (-181710956565045) true = box27034_3_gram230_right := by decide +kernel

private def box27034_3_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram230_left.bind (run row27034Orientation.signs 12 0x429692b3b9634231b3103210936421b0b140b49663946340))).map Grid.toRows)
private def box27034_3_gram231_run0 : Option (Grid 12) := box27034_3_gram231_run0Rows.map Grid.ofRows
private theorem box27034_3_gram231_run0_eq : (box27034_3_gram230_left.bind (run row27034Orientation.signs 12 0x429692b3b9634231b3103210936421b0b140b49663946340)) = box27034_3_gram231_run0 := by decide +kernel

private theorem box27034_3_gram231_run : box27034_3_gram230_left.bind (run row27034Orientation.signs 12 0x429692b3b9634231b3103210936421b0b140b49663946340) = box27034_3_gram231_run0 :=
  box27034_3_gram231_run0_eq

def box27034_3_gram231 : Tree 12 := .close 12 0x429692b3b9634231b3103210936421b0b140b49663946340
private theorem box27034_3_gram231_checked : box27034_3_gram231.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram230_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram231_run (by decide +kernel)

private def box27034_3_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram230_right.bind (run row27034Orientation.signs 9 0xb094b96490639062b46092b6b963b4636340))).map Grid.toRows)
private def box27034_3_gram232_run0 : Option (Grid 12) := box27034_3_gram232_run0Rows.map Grid.ofRows
private theorem box27034_3_gram232_run0_eq : (box27034_3_gram230_right.bind (run row27034Orientation.signs 9 0xb094b96490639062b46092b6b963b4636340)) = box27034_3_gram232_run0 := by decide +kernel

private theorem box27034_3_gram232_run : box27034_3_gram230_right.bind (run row27034Orientation.signs 9 0xb094b96490639062b46092b6b963b4636340) = box27034_3_gram232_run0 :=
  box27034_3_gram232_run0_eq

def box27034_3_gram232 : Tree 12 := .close 9 0xb094b96490639062b46092b6b963b4636340
private theorem box27034_3_gram232_checked : box27034_3_gram232.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram230_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram232_run (by decide +kernel)

def box27034_3_gram230 : Tree 12 := .split 3 0x9364b2606340 4 6 (-181710956565045) box27034_3_gram231 box27034_3_gram232
private theorem box27034_3_gram230_checked : box27034_3_gram230.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram229_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram230_run box27034_3_gram230_left_eq box27034_3_gram230_right_eq box27034_3_gram231_checked box27034_3_gram232_checked

private def box27034_3_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram229_right.bind (run row27034Orientation.signs 9 0xb410b3104231b1203210936421b0b2606340))).map Grid.toRows)
private def box27034_3_gram233_run0 : Option (Grid 12) := box27034_3_gram233_run0Rows.map Grid.ofRows
private theorem box27034_3_gram233_run0_eq : (box27034_3_gram229_right.bind (run row27034Orientation.signs 9 0xb410b3104231b1203210936421b0b2606340)) = box27034_3_gram233_run0 := by decide +kernel

private theorem box27034_3_gram233_run : box27034_3_gram229_right.bind (run row27034Orientation.signs 9 0xb410b3104231b1203210936421b0b2606340) = box27034_3_gram233_run0 :=
  box27034_3_gram233_run0_eq

private def box27034_3_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram233_run0 0 0 4 6 (-181710956565045) false).map Grid.toRows)
private def box27034_3_gram233_left : Option (Grid 12) := box27034_3_gram233_leftRows.map Grid.ofRows
private theorem box27034_3_gram233_left_eq : splitChild? row27034Orientation.signs box27034_3_gram233_run0 0 0 4 6 (-181710956565045) false = box27034_3_gram233_left := by decide +kernel

private def box27034_3_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram233_run0 0 0 4 6 (-181710956565045) true).map Grid.toRows)
private def box27034_3_gram233_right : Option (Grid 12) := box27034_3_gram233_rightRows.map Grid.ofRows
private theorem box27034_3_gram233_right_eq : splitChild? row27034Orientation.signs box27034_3_gram233_run0 0 0 4 6 (-181710956565045) true = box27034_3_gram233_right := by decide +kernel

private def box27034_3_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram233_left.bind (run row27034Orientation.signs 13 0x429692b492b3b963423121b0b140b49642966394936492b3b963))).map Grid.toRows)
private def box27034_3_gram234_run0 : Option (Grid 12) := box27034_3_gram234_run0Rows.map Grid.ofRows
private theorem box27034_3_gram234_run0_eq : (box27034_3_gram233_left.bind (run row27034Orientation.signs 13 0x429692b492b3b963423121b0b140b49642966394936492b3b963)) = box27034_3_gram234_run0 := by decide +kernel

private theorem box27034_3_gram234_run : box27034_3_gram233_left.bind (run row27034Orientation.signs 13 0x429692b492b3b963423121b0b140b49642966394936492b3b963) = box27034_3_gram234_run0 :=
  box27034_3_gram234_run0_eq

def box27034_3_gram234 : Tree 12 := .close 13 0x429692b492b3b963423121b0b140b49642966394936492b3b963
private theorem box27034_3_gram234_checked : box27034_3_gram234.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram233_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram234_run (by decide +kernel)

private def box27034_3_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram233_right.bind (run row27034Orientation.signs 10 0x6294926492b3423121404296936492b3b9636340))).map Grid.toRows)
private def box27034_3_gram235_run0 : Option (Grid 12) := box27034_3_gram235_run0Rows.map Grid.ofRows
private theorem box27034_3_gram235_run0_eq : (box27034_3_gram233_right.bind (run row27034Orientation.signs 10 0x6294926492b3423121404296936492b3b9636340)) = box27034_3_gram235_run0 := by decide +kernel

private theorem box27034_3_gram235_run : box27034_3_gram233_right.bind (run row27034Orientation.signs 10 0x6294926492b3423121404296936492b3b9636340) = box27034_3_gram235_run0 :=
  box27034_3_gram235_run0_eq

def box27034_3_gram235 : Tree 12 := .close 10 0x6294926492b3423121404296936492b3b9636340
private theorem box27034_3_gram235_checked : box27034_3_gram235.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram233_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram235_run (by decide +kernel)

def box27034_3_gram233 : Tree 12 := .split 9 0xb410b3104231b1203210936421b0b2606340 4 6 (-181710956565045) box27034_3_gram234 box27034_3_gram235
private theorem box27034_3_gram233_checked : box27034_3_gram233.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram229_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram233_run box27034_3_gram233_left_eq box27034_3_gram233_right_eq box27034_3_gram234_checked box27034_3_gram235_checked

def box27034_3_gram229 : Tree 12 := .split 2 0xb140b310 0 6 (134601616162643) box27034_3_gram230 box27034_3_gram233
private theorem box27034_3_gram229_checked : box27034_3_gram229.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram228_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram229_run box27034_3_gram229_left_eq box27034_3_gram229_right_eq box27034_3_gram230_checked box27034_3_gram233_checked

private def box27034_3_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram228_right.bind (run row27034Orientation.signs 1 0xb140))).map Grid.toRows)
private def box27034_3_gram236_run0 : Option (Grid 12) := box27034_3_gram236_run0Rows.map Grid.ofRows
private theorem box27034_3_gram236_run0_eq : (box27034_3_gram228_right.bind (run row27034Orientation.signs 1 0xb140)) = box27034_3_gram236_run0 := by decide +kernel

private theorem box27034_3_gram236_run : box27034_3_gram228_right.bind (run row27034Orientation.signs 1 0xb140) = box27034_3_gram236_run0 :=
  box27034_3_gram236_run0_eq

private def box27034_3_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram236_run0 0 0 0 6 (134601616162643) false).map Grid.toRows)
private def box27034_3_gram236_left : Option (Grid 12) := box27034_3_gram236_leftRows.map Grid.ofRows
private theorem box27034_3_gram236_left_eq : splitChild? row27034Orientation.signs box27034_3_gram236_run0 0 0 0 6 (134601616162643) false = box27034_3_gram236_left := by decide +kernel

private def box27034_3_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram236_run0 0 0 0 6 (134601616162643) true).map Grid.toRows)
private def box27034_3_gram236_right : Option (Grid 12) := box27034_3_gram236_rightRows.map Grid.ofRows
private theorem box27034_3_gram236_right_eq : splitChild? row27034Orientation.signs box27034_3_gram236_run0 0 0 0 6 (134601616162643) true = box27034_3_gram236_right := by decide +kernel

private def box27034_3_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram236_left.bind (run row27034Orientation.signs 8 0xb3103210423121b0b1209364b2606340))).map Grid.toRows)
private def box27034_3_gram237_run0 : Option (Grid 12) := box27034_3_gram237_run0Rows.map Grid.ofRows
private theorem box27034_3_gram237_run0_eq : (box27034_3_gram236_left.bind (run row27034Orientation.signs 8 0xb3103210423121b0b1209364b2606340)) = box27034_3_gram237_run0 := by decide +kernel

private theorem box27034_3_gram237_run : box27034_3_gram236_left.bind (run row27034Orientation.signs 8 0xb3103210423121b0b1209364b2606340) = box27034_3_gram237_run0 :=
  box27034_3_gram237_run0_eq

private def box27034_3_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram237_run0 0 0 4 6 (-181710956565045) false).map Grid.toRows)
private def box27034_3_gram237_left : Option (Grid 12) := box27034_3_gram237_leftRows.map Grid.ofRows
private theorem box27034_3_gram237_left_eq : splitChild? row27034Orientation.signs box27034_3_gram237_run0 0 0 4 6 (-181710956565045) false = box27034_3_gram237_left := by decide +kernel

private def box27034_3_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram237_run0 0 0 4 6 (-181710956565045) true).map Grid.toRows)
private def box27034_3_gram237_right : Option (Grid 12) := box27034_3_gram237_rightRows.map Grid.ofRows
private theorem box27034_3_gram237_right_eq : splitChild? row27034Orientation.signs box27034_3_gram237_run0 0 0 4 6 (-181710956565045) true = box27034_3_gram237_right := by decide +kernel

private def box27034_3_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram237_left.bind (run row27034Orientation.signs 8 0x43213240429692b3b963639493646340))).map Grid.toRows)
private def box27034_3_gram238_run0 : Option (Grid 12) := box27034_3_gram238_run0Rows.map Grid.ofRows
private theorem box27034_3_gram238_run0_eq : (box27034_3_gram237_left.bind (run row27034Orientation.signs 8 0x43213240429692b3b963639493646340)) = box27034_3_gram238_run0 := by decide +kernel

private theorem box27034_3_gram238_run : box27034_3_gram237_left.bind (run row27034Orientation.signs 8 0x43213240429692b3b963639493646340) = box27034_3_gram238_run0 :=
  box27034_3_gram238_run0_eq

def box27034_3_gram238 : Tree 12 := .close 8 0x43213240429692b3b963639493646340
private theorem box27034_3_gram238_checked : box27034_3_gram238.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram237_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram238_run (by decide +kernel)

private def box27034_3_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram237_right.bind (run row27034Orientation.signs 6 0x6420429692b3b96342606340))).map Grid.toRows)
private def box27034_3_gram239_run0 : Option (Grid 12) := box27034_3_gram239_run0Rows.map Grid.ofRows
private theorem box27034_3_gram239_run0_eq : (box27034_3_gram237_right.bind (run row27034Orientation.signs 6 0x6420429692b3b96342606340)) = box27034_3_gram239_run0 := by decide +kernel

private theorem box27034_3_gram239_run : box27034_3_gram237_right.bind (run row27034Orientation.signs 6 0x6420429692b3b96342606340) = box27034_3_gram239_run0 :=
  box27034_3_gram239_run0_eq

def box27034_3_gram239 : Tree 12 := .close 6 0x6420429692b3b96342606340
private theorem box27034_3_gram239_checked : box27034_3_gram239.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram237_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram239_run (by decide +kernel)

def box27034_3_gram237 : Tree 12 := .split 8 0xb3103210423121b0b1209364b2606340 4 6 (-181710956565045) box27034_3_gram238 box27034_3_gram239
private theorem box27034_3_gram237_checked : box27034_3_gram237.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram236_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram237_run box27034_3_gram237_left_eq box27034_3_gram237_right_eq box27034_3_gram238_checked box27034_3_gram239_checked

private def box27034_3_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram236_right.bind (run row27034Orientation.signs 21 0x42303210429692b4324142312140b420b410429692b3b9634231b3103210936421b0b260b16063406120))).map Grid.toRows)
private def box27034_3_gram240_run0 : Option (Grid 12) := box27034_3_gram240_run0Rows.map Grid.ofRows
private theorem box27034_3_gram240_run0_eq : (box27034_3_gram236_right.bind (run row27034Orientation.signs 21 0x42303210429692b4324142312140b420b410429692b3b9634231b3103210936421b0b260b16063406120)) = box27034_3_gram240_run0 := by decide +kernel

private theorem box27034_3_gram240_run : box27034_3_gram236_right.bind (run row27034Orientation.signs 21 0x42303210429692b4324142312140b420b410429692b3b9634231b3103210936421b0b260b16063406120) = box27034_3_gram240_run0 :=
  box27034_3_gram240_run0_eq

def box27034_3_gram240 : Tree 12 := .close 21 0x42303210429692b4324142312140b420b410429692b3b9634231b3103210936421b0b260b16063406120
private theorem box27034_3_gram240_checked : box27034_3_gram240.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram236_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram240_run (by decide +kernel)

def box27034_3_gram236 : Tree 12 := .split 1 0xb140 0 6 (134601616162643) box27034_3_gram237 box27034_3_gram240
private theorem box27034_3_gram236_checked : box27034_3_gram236.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram228_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram236_run box27034_3_gram236_left_eq box27034_3_gram236_right_eq box27034_3_gram237_checked box27034_3_gram240_checked

def box27034_3_gram228 : Tree 12 := .split 3 0xb49642966394 0 11 (86271917279215) box27034_3_gram229 box27034_3_gram236
private theorem box27034_3_gram228_checked : box27034_3_gram228.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram227_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram228_run box27034_3_gram228_left_eq box27034_3_gram228_right_eq box27034_3_gram229_checked box27034_3_gram236_checked

private theorem box27034_3_gram241_run : box27034_3_gram227_right.bind (run row27034Orientation.signs 0 0x0) = box27034_3_gram227_right :=
  run_from_zero row27034Orientation.signs 0 box27034_3_gram227_right

private def box27034_3_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram227_right 0 0 0 11 (86271917279215) false).map Grid.toRows)
private def box27034_3_gram241_left : Option (Grid 12) := box27034_3_gram241_leftRows.map Grid.ofRows
private theorem box27034_3_gram241_left_eq : splitChild? row27034Orientation.signs box27034_3_gram227_right 0 0 0 11 (86271917279215) false = box27034_3_gram241_left := by decide +kernel

private def box27034_3_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram227_right 0 0 0 11 (86271917279215) true).map Grid.toRows)
private def box27034_3_gram241_right : Option (Grid 12) := box27034_3_gram241_rightRows.map Grid.ofRows
private theorem box27034_3_gram241_right_eq : splitChild? row27034Orientation.signs box27034_3_gram227_right 0 0 0 11 (86271917279215) true = box27034_3_gram241_right := by decide +kernel

private def box27034_3_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram241_left.bind (run row27034Orientation.signs 2 0xb140b410))).map Grid.toRows)
private def box27034_3_gram242_run0 : Option (Grid 12) := box27034_3_gram242_run0Rows.map Grid.ofRows
private theorem box27034_3_gram242_run0_eq : (box27034_3_gram241_left.bind (run row27034Orientation.signs 2 0xb140b410)) = box27034_3_gram242_run0 := by decide +kernel

private theorem box27034_3_gram242_run : box27034_3_gram241_left.bind (run row27034Orientation.signs 2 0xb140b410) = box27034_3_gram242_run0 :=
  box27034_3_gram242_run0_eq

private def box27034_3_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram242_run0 0 0 0 6 (134601616162643) false).map Grid.toRows)
private def box27034_3_gram242_left : Option (Grid 12) := box27034_3_gram242_leftRows.map Grid.ofRows
private theorem box27034_3_gram242_left_eq : splitChild? row27034Orientation.signs box27034_3_gram242_run0 0 0 0 6 (134601616162643) false = box27034_3_gram242_left := by decide +kernel

private def box27034_3_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram242_run0 0 0 0 6 (134601616162643) true).map Grid.toRows)
private def box27034_3_gram242_right : Option (Grid 12) := box27034_3_gram242_rightRows.map Grid.ofRows
private theorem box27034_3_gram242_right_eq : splitChild? row27034Orientation.signs box27034_3_gram242_run0 0 0 0 6 (134601616162643) true = box27034_3_gram242_right := by decide +kernel

private def box27034_3_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram242_left.bind (run row27034Orientation.signs 7 0x93646310321021b0b26063406140))).map Grid.toRows)
private def box27034_3_gram243_run0 : Option (Grid 12) := box27034_3_gram243_run0Rows.map Grid.ofRows
private theorem box27034_3_gram243_run0_eq : (box27034_3_gram242_left.bind (run row27034Orientation.signs 7 0x93646310321021b0b26063406140)) = box27034_3_gram243_run0 := by decide +kernel

private theorem box27034_3_gram243_run : box27034_3_gram242_left.bind (run row27034Orientation.signs 7 0x93646310321021b0b26063406140) = box27034_3_gram243_run0 :=
  box27034_3_gram243_run0_eq

private def box27034_3_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram243_run0 0 0 4 6 (-134601616162645) false).map Grid.toRows)
private def box27034_3_gram243_left : Option (Grid 12) := box27034_3_gram243_leftRows.map Grid.ofRows
private theorem box27034_3_gram243_left_eq : splitChild? row27034Orientation.signs box27034_3_gram243_run0 0 0 4 6 (-134601616162645) false = box27034_3_gram243_left := by decide +kernel

private def box27034_3_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram243_run0 0 0 4 6 (-134601616162645) true).map Grid.toRows)
private def box27034_3_gram243_right : Option (Grid 12) := box27034_3_gram243_rightRows.map Grid.ofRows
private theorem box27034_3_gram243_right_eq : splitChild? row27034Orientation.signs box27034_3_gram243_run0 0 0 4 6 (-134601616162645) true = box27034_3_gram243_right := by decide +kernel

private def box27034_3_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram243_left.bind (run row27034Orientation.signs 4 0x4296926442b0b460))).map Grid.toRows)
private def box27034_3_gram244_run0 : Option (Grid 12) := box27034_3_gram244_run0Rows.map Grid.ofRows
private theorem box27034_3_gram244_run0_eq : (box27034_3_gram243_left.bind (run row27034Orientation.signs 4 0x4296926442b0b460)) = box27034_3_gram244_run0 := by decide +kernel

private theorem box27034_3_gram244_run : box27034_3_gram243_left.bind (run row27034Orientation.signs 4 0x4296926442b0b460) = box27034_3_gram244_run0 :=
  box27034_3_gram244_run0_eq

def box27034_3_gram244 : Tree 12 := .close 4 0x4296926442b0b460
private theorem box27034_3_gram244_checked : box27034_3_gram244.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram243_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram244_run (by decide +kernel)

private def box27034_3_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram243_right.bind (run row27034Orientation.signs 11 0xb294b964926492b3b963b32142b0b460b16063406140))).map Grid.toRows)
private def box27034_3_gram245_run0 : Option (Grid 12) := box27034_3_gram245_run0Rows.map Grid.ofRows
private theorem box27034_3_gram245_run0_eq : (box27034_3_gram243_right.bind (run row27034Orientation.signs 11 0xb294b964926492b3b963b32142b0b460b16063406140)) = box27034_3_gram245_run0 := by decide +kernel

private theorem box27034_3_gram245_run : box27034_3_gram243_right.bind (run row27034Orientation.signs 11 0xb294b964926492b3b963b32142b0b460b16063406140) = box27034_3_gram245_run0 :=
  box27034_3_gram245_run0_eq

def box27034_3_gram245 : Tree 12 := .close 11 0xb294b964926492b3b963b32142b0b460b16063406140
private theorem box27034_3_gram245_checked : box27034_3_gram245.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram243_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram245_run (by decide +kernel)

def box27034_3_gram243 : Tree 12 := .split 7 0x93646310321021b0b26063406140 4 6 (-134601616162645) box27034_3_gram244 box27034_3_gram245
private theorem box27034_3_gram243_checked : box27034_3_gram243.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram242_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram243_run box27034_3_gram243_left_eq box27034_3_gram243_right_eq box27034_3_gram244_checked box27034_3_gram245_checked

private def box27034_3_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram242_right.bind (run row27034Orientation.signs 17 0x429692b39364b96342b0b460b410b31063103210936421b0b260b160634061406120))).map Grid.toRows)
private def box27034_3_gram246_run0 : Option (Grid 12) := box27034_3_gram246_run0Rows.map Grid.ofRows
private theorem box27034_3_gram246_run0_eq : (box27034_3_gram242_right.bind (run row27034Orientation.signs 17 0x429692b39364b96342b0b460b410b31063103210936421b0b260b160634061406120)) = box27034_3_gram246_run0 := by decide +kernel

private theorem box27034_3_gram246_run : box27034_3_gram242_right.bind (run row27034Orientation.signs 17 0x429692b39364b96342b0b460b410b31063103210936421b0b260b160634061406120) = box27034_3_gram246_run0 :=
  box27034_3_gram246_run0_eq

def box27034_3_gram246 : Tree 12 := .close 17 0x429692b39364b96342b0b460b410b31063103210936421b0b260b160634061406120
private theorem box27034_3_gram246_checked : box27034_3_gram246.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram242_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram246_run (by decide +kernel)

def box27034_3_gram242 : Tree 12 := .split 2 0xb140b410 0 6 (134601616162643) box27034_3_gram243 box27034_3_gram246
private theorem box27034_3_gram242_checked : box27034_3_gram242.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram241_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram242_run box27034_3_gram242_left_eq box27034_3_gram242_right_eq box27034_3_gram243_checked box27034_3_gram246_checked

private def box27034_3_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram241_right.bind (run row27034Orientation.signs 1 0xb140))).map Grid.toRows)
private def box27034_3_gram247_run0 : Option (Grid 12) := box27034_3_gram247_run0Rows.map Grid.ofRows
private theorem box27034_3_gram247_run0_eq : (box27034_3_gram241_right.bind (run row27034Orientation.signs 1 0xb140)) = box27034_3_gram247_run0 := by decide +kernel

private theorem box27034_3_gram247_run : box27034_3_gram241_right.bind (run row27034Orientation.signs 1 0xb140) = box27034_3_gram247_run0 :=
  box27034_3_gram247_run0_eq

private def box27034_3_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram247_run0 0 0 0 6 (134601616162643) false).map Grid.toRows)
private def box27034_3_gram247_left : Option (Grid 12) := box27034_3_gram247_leftRows.map Grid.ofRows
private theorem box27034_3_gram247_left_eq : splitChild? row27034Orientation.signs box27034_3_gram247_run0 0 0 0 6 (134601616162643) false = box27034_3_gram247_left := by decide +kernel

private def box27034_3_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram247_run0 0 0 0 6 (134601616162643) true).map Grid.toRows)
private def box27034_3_gram247_right : Option (Grid 12) := box27034_3_gram247_rightRows.map Grid.ofRows
private theorem box27034_3_gram247_right_eq : splitChild? row27034Orientation.signs box27034_3_gram247_run0 0 0 0 6 (134601616162643) true = box27034_3_gram247_right := by decide +kernel

private def box27034_3_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram247_left.bind (run row27034Orientation.signs 8 0xb4109364b1206310321021b0b2606140))).map Grid.toRows)
private def box27034_3_gram248_run0 : Option (Grid 12) := box27034_3_gram248_run0Rows.map Grid.ofRows
private theorem box27034_3_gram248_run0_eq : (box27034_3_gram247_left.bind (run row27034Orientation.signs 8 0xb4109364b1206310321021b0b2606140)) = box27034_3_gram248_run0 := by decide +kernel

private theorem box27034_3_gram248_run : box27034_3_gram247_left.bind (run row27034Orientation.signs 8 0xb4109364b1206310321021b0b2606140) = box27034_3_gram248_run0 :=
  box27034_3_gram248_run0_eq

private def box27034_3_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram248_run0 0 0 4 6 (-134601616162645) false).map Grid.toRows)
private def box27034_3_gram248_left : Option (Grid 12) := box27034_3_gram248_leftRows.map Grid.ofRows
private theorem box27034_3_gram248_left_eq : splitChild? row27034Orientation.signs box27034_3_gram248_run0 0 0 4 6 (-134601616162645) false = box27034_3_gram248_left := by decide +kernel

private def box27034_3_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram248_run0 0 0 4 6 (-134601616162645) true).map Grid.toRows)
private def box27034_3_gram248_right : Option (Grid 12) := box27034_3_gram248_rightRows.map Grid.ofRows
private theorem box27034_3_gram248_right_eq : splitChild? row27034Orientation.signs box27034_3_gram248_run0 0 0 4 6 (-134601616162645) true = box27034_3_gram248_right := by decide +kernel

private def box27034_3_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram248_left.bind (run row27034Orientation.signs 18 0x906490549563906390629541504165b054b0631092b6b964936450b1b460b16063406140))).map Grid.toRows)
private def box27034_3_gram249_run0 : Option (Grid 12) := box27034_3_gram249_run0Rows.map Grid.ofRows
private theorem box27034_3_gram249_run0_eq : (box27034_3_gram248_left.bind (run row27034Orientation.signs 18 0x906490549563906390629541504165b054b0631092b6b964936450b1b460b16063406140)) = box27034_3_gram249_run0 := by decide +kernel

private theorem box27034_3_gram249_run : box27034_3_gram248_left.bind (run row27034Orientation.signs 18 0x906490549563906390629541504165b054b0631092b6b964936450b1b460b16063406140) = box27034_3_gram249_run0 :=
  box27034_3_gram249_run0_eq

def box27034_3_gram249 : Tree 12 := .close 18 0x906490549563906390629541504165b054b0631092b6b964936450b1b460b16063406140
private theorem box27034_3_gram249_checked : box27034_3_gram249.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram248_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram249_run (by decide +kernel)

private def box27034_3_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram248_right.bind (run row27034Orientation.signs 11 0xb294b964926492b3b963b34142b0b460b16063406140))).map Grid.toRows)
private def box27034_3_gram250_run0 : Option (Grid 12) := box27034_3_gram250_run0Rows.map Grid.ofRows
private theorem box27034_3_gram250_run0_eq : (box27034_3_gram248_right.bind (run row27034Orientation.signs 11 0xb294b964926492b3b963b34142b0b460b16063406140)) = box27034_3_gram250_run0 := by decide +kernel

private theorem box27034_3_gram250_run : box27034_3_gram248_right.bind (run row27034Orientation.signs 11 0xb294b964926492b3b963b34142b0b460b16063406140) = box27034_3_gram250_run0 :=
  box27034_3_gram250_run0_eq

def box27034_3_gram250 : Tree 12 := .close 11 0xb294b964926492b3b963b34142b0b460b16063406140
private theorem box27034_3_gram250_checked : box27034_3_gram250.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram248_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram250_run (by decide +kernel)

def box27034_3_gram248 : Tree 12 := .split 8 0xb4109364b1206310321021b0b2606140 4 6 (-134601616162645) box27034_3_gram249 box27034_3_gram250
private theorem box27034_3_gram248_checked : box27034_3_gram248.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram247_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram248_run box27034_3_gram248_left_eq box27034_3_gram248_right_eq box27034_3_gram249_checked box27034_3_gram250_checked

private def box27034_3_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram247_right.bind (run row27034Orientation.signs 19 0x62406420429692b3b96342b0b4606340b410b31063103210936421b0b260b160634061406120))).map Grid.toRows)
private def box27034_3_gram251_run0 : Option (Grid 12) := box27034_3_gram251_run0Rows.map Grid.ofRows
private theorem box27034_3_gram251_run0_eq : (box27034_3_gram247_right.bind (run row27034Orientation.signs 19 0x62406420429692b3b96342b0b4606340b410b31063103210936421b0b260b160634061406120)) = box27034_3_gram251_run0 := by decide +kernel

private theorem box27034_3_gram251_run : box27034_3_gram247_right.bind (run row27034Orientation.signs 19 0x62406420429692b3b96342b0b4606340b410b31063103210936421b0b260b160634061406120) = box27034_3_gram251_run0 :=
  box27034_3_gram251_run0_eq

def box27034_3_gram251 : Tree 12 := .close 19 0x62406420429692b3b96342b0b4606340b410b31063103210936421b0b260b160634061406120
private theorem box27034_3_gram251_checked : box27034_3_gram251.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram247_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram251_run (by decide +kernel)

def box27034_3_gram247 : Tree 12 := .split 1 0xb140 0 6 (134601616162643) box27034_3_gram248 box27034_3_gram251
private theorem box27034_3_gram247_checked : box27034_3_gram247.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram241_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram247_run box27034_3_gram247_left_eq box27034_3_gram247_right_eq box27034_3_gram248_checked box27034_3_gram251_checked

def box27034_3_gram241 : Tree 12 := .split 0 0x0 0 11 (86271917279215) box27034_3_gram242 box27034_3_gram247
private theorem box27034_3_gram241_checked : box27034_3_gram241.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram227_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram241_run box27034_3_gram241_left_eq box27034_3_gram241_right_eq box27034_3_gram242_checked box27034_3_gram247_checked

def box27034_3_gram227 : Tree 12 := .split 0 0x0 4 6 (-158156286363845) box27034_3_gram228 box27034_3_gram241
private theorem box27034_3_gram227_checked : box27034_3_gram227.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram226_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram227_run box27034_3_gram227_left_eq box27034_3_gram227_right_eq box27034_3_gram228_checked box27034_3_gram241_checked

private def box27034_3_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram226_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_3_gram252_run0 : Option (Grid 12) := box27034_3_gram252_run0Rows.map Grid.ofRows
private theorem box27034_3_gram252_run0_eq : (box27034_3_gram226_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_3_gram252_run0 := by decide +kernel

private theorem box27034_3_gram252_run : box27034_3_gram226_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_3_gram252_run0 :=
  box27034_3_gram252_run0_eq

private def box27034_3_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram252_run0 0 0 4 6 (-158156286363845) false).map Grid.toRows)
private def box27034_3_gram252_left : Option (Grid 12) := box27034_3_gram252_leftRows.map Grid.ofRows
private theorem box27034_3_gram252_left_eq : splitChild? row27034Orientation.signs box27034_3_gram252_run0 0 0 4 6 (-158156286363845) false = box27034_3_gram252_left := by decide +kernel

private def box27034_3_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram252_run0 0 0 4 6 (-158156286363845) true).map Grid.toRows)
private def box27034_3_gram252_right : Option (Grid 12) := box27034_3_gram252_rightRows.map Grid.ofRows
private theorem box27034_3_gram252_right_eq : splitChild? row27034Orientation.signs box27034_3_gram252_run0 0 0 4 6 (-158156286363845) true = box27034_3_gram252_right := by decide +kernel

private def box27034_3_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram252_left.bind (run row27034Orientation.signs 5 0x90639364b49663946340))).map Grid.toRows)
private def box27034_3_gram253_run0 : Option (Grid 12) := box27034_3_gram253_run0Rows.map Grid.ofRows
private theorem box27034_3_gram253_run0_eq : (box27034_3_gram252_left.bind (run row27034Orientation.signs 5 0x90639364b49663946340)) = box27034_3_gram253_run0 := by decide +kernel

private theorem box27034_3_gram253_run : box27034_3_gram252_left.bind (run row27034Orientation.signs 5 0x90639364b49663946340) = box27034_3_gram253_run0 :=
  box27034_3_gram253_run0_eq

private def box27034_3_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram253_run0 0 0 0 11 (86271917279215) false).map Grid.toRows)
private def box27034_3_gram253_left : Option (Grid 12) := box27034_3_gram253_leftRows.map Grid.ofRows
private theorem box27034_3_gram253_left_eq : splitChild? row27034Orientation.signs box27034_3_gram253_run0 0 0 0 11 (86271917279215) false = box27034_3_gram253_left := by decide +kernel

private def box27034_3_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram253_run0 0 0 0 11 (86271917279215) true).map Grid.toRows)
private def box27034_3_gram253_right : Option (Grid 12) := box27034_3_gram253_rightRows.map Grid.ofRows
private theorem box27034_3_gram253_right_eq : splitChild? row27034Orientation.signs box27034_3_gram253_run0 0 0 0 11 (86271917279215) true = box27034_3_gram253_right := by decide +kernel

private def box27034_3_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram253_left.bind (run row27034Orientation.signs 5 0x92b6b963b260b140b310))).map Grid.toRows)
private def box27034_3_gram254_run0 : Option (Grid 12) := box27034_3_gram254_run0Rows.map Grid.ofRows
private theorem box27034_3_gram254_run0_eq : (box27034_3_gram253_left.bind (run row27034Orientation.signs 5 0x92b6b963b260b140b310)) = box27034_3_gram254_run0 := by decide +kernel

private theorem box27034_3_gram254_run : box27034_3_gram253_left.bind (run row27034Orientation.signs 5 0x92b6b963b260b140b310) = box27034_3_gram254_run0 :=
  box27034_3_gram254_run0_eq

private def box27034_3_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram254_run0 0 0 0 6 (181710956565044) false).map Grid.toRows)
private def box27034_3_gram254_left : Option (Grid 12) := box27034_3_gram254_leftRows.map Grid.ofRows
private theorem box27034_3_gram254_left_eq : splitChild? row27034Orientation.signs box27034_3_gram254_run0 0 0 0 6 (181710956565044) false = box27034_3_gram254_left := by decide +kernel

private def box27034_3_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram254_run0 0 0 0 6 (181710956565044) true).map Grid.toRows)
private def box27034_3_gram254_right : Option (Grid 12) := box27034_3_gram254_rightRows.map Grid.ofRows
private theorem box27034_3_gram254_right_eq : splitChild? row27034Orientation.signs box27034_3_gram254_run0 0 0 0 6 (181710956565044) true = box27034_3_gram254_right := by decide +kernel

private def box27034_3_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram254_left.bind (run row27034Orientation.signs 13 0x32404296329693646431423192b063103210906221b0b2606140))).map Grid.toRows)
private def box27034_3_gram255_run0 : Option (Grid 12) := box27034_3_gram255_run0Rows.map Grid.ofRows
private theorem box27034_3_gram255_run0_eq : (box27034_3_gram254_left.bind (run row27034Orientation.signs 13 0x32404296329693646431423192b063103210906221b0b2606140)) = box27034_3_gram255_run0 := by decide +kernel

private theorem box27034_3_gram255_run : box27034_3_gram254_left.bind (run row27034Orientation.signs 13 0x32404296329693646431423192b063103210906221b0b2606140) = box27034_3_gram255_run0 :=
  box27034_3_gram255_run0_eq

def box27034_3_gram255 : Tree 12 := .close 13 0x32404296329693646431423192b063103210906221b0b2606140
private theorem box27034_3_gram255_checked : box27034_3_gram255.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram254_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram255_run (by decide +kernel)

private def box27034_3_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram254_right.bind (run row27034Orientation.signs 1 0x6130))).map Grid.toRows)
private def box27034_3_gram256_run0 : Option (Grid 12) := box27034_3_gram256_run0Rows.map Grid.ofRows
private theorem box27034_3_gram256_run0_eq : (box27034_3_gram254_right.bind (run row27034Orientation.signs 1 0x6130)) = box27034_3_gram256_run0 := by decide +kernel

private theorem box27034_3_gram256_run : box27034_3_gram254_right.bind (run row27034Orientation.signs 1 0x6130) = box27034_3_gram256_run0 :=
  box27034_3_gram256_run0_eq

def box27034_3_gram256 : Tree 12 := .close 1 0x6130
private theorem box27034_3_gram256_checked : box27034_3_gram256.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram254_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram256_run (by decide +kernel)

def box27034_3_gram254 : Tree 12 := .split 5 0x92b6b963b260b140b310 0 6 (181710956565044) box27034_3_gram255 box27034_3_gram256
private theorem box27034_3_gram254_checked : box27034_3_gram254.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram253_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram254_run box27034_3_gram254_left_eq box27034_3_gram254_right_eq box27034_3_gram255_checked box27034_3_gram256_checked

private def box27034_3_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram253_right.bind (run row27034Orientation.signs 32 0x429692b4b463b261423164216321324061402140423032104296324192b02140b42042969062423192b021403210429692b3b96390624231b310429692b3b96321b0b120b310321021b0b260b140))).map Grid.toRows)
private def box27034_3_gram257_run0 : Option (Grid 12) := box27034_3_gram257_run0Rows.map Grid.ofRows
private theorem box27034_3_gram257_run0_eq : (box27034_3_gram253_right.bind (run row27034Orientation.signs 32 0x429692b4b463b261423164216321324061402140423032104296324192b02140b42042969062423192b021403210429692b3b96390624231b310429692b3b96321b0b120b310321021b0b260b140)) = box27034_3_gram257_run0 := by decide +kernel

private def box27034_3_gram257_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram257_run0.bind (run row27034Orientation.signs 7 0x429692b4b463b261423164216321))).map Grid.toRows)
private def box27034_3_gram257_run32 : Option (Grid 12) := box27034_3_gram257_run32Rows.map Grid.ofRows
private theorem box27034_3_gram257_run32_eq : (box27034_3_gram257_run0.bind (run row27034Orientation.signs 7 0x429692b4b463b261423164216321)) = box27034_3_gram257_run32 := by decide +kernel

private theorem box27034_3_gram257_run : box27034_3_gram253_right.bind (run row27034Orientation.signs 39 0x429692b4b463b261423164216321324061402140423032104296324192b02140b42042969062423192b021403210429692b3b96390624231b310429692b3b96321b0b120b310321021b0b260b140) = box27034_3_gram257_run32 :=
  run_from_eq row27034Orientation.signs 32 7 0x429692b4b463b261423164216321324061402140423032104296324192b02140b42042969062423192b021403210429692b3b96390624231b310429692b3b96321b0b120b310321021b0b260b140 box27034_3_gram257_run0_eq (box27034_3_gram257_run32_eq)

def box27034_3_gram257 : Tree 12 := .close 39 0x429692b4b463b261423164216321324061402140423032104296324192b02140b42042969062423192b021403210429692b3b96390624231b310429692b3b96321b0b120b310321021b0b260b140
private theorem box27034_3_gram257_checked : box27034_3_gram257.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram253_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram257_run (by decide +kernel)

def box27034_3_gram253 : Tree 12 := .split 5 0x90639364b49663946340 0 11 (86271917279215) box27034_3_gram254 box27034_3_gram257
private theorem box27034_3_gram253_checked : box27034_3_gram253.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram252_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram253_run box27034_3_gram253_left_eq box27034_3_gram253_right_eq box27034_3_gram254_checked box27034_3_gram257_checked

private theorem box27034_3_gram258_run : box27034_3_gram252_right.bind (run row27034Orientation.signs 0 0x0) = box27034_3_gram252_right :=
  run_from_zero row27034Orientation.signs 0 box27034_3_gram252_right

private def box27034_3_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram252_right 0 0 0 11 (86271917279215) false).map Grid.toRows)
private def box27034_3_gram258_left : Option (Grid 12) := box27034_3_gram258_leftRows.map Grid.ofRows
private theorem box27034_3_gram258_left_eq : splitChild? row27034Orientation.signs box27034_3_gram252_right 0 0 0 11 (86271917279215) false = box27034_3_gram258_left := by decide +kernel

private def box27034_3_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram252_right 0 0 0 11 (86271917279215) true).map Grid.toRows)
private def box27034_3_gram258_right : Option (Grid 12) := box27034_3_gram258_rightRows.map Grid.ofRows
private theorem box27034_3_gram258_right_eq : splitChild? row27034Orientation.signs box27034_3_gram252_right 0 0 0 11 (86271917279215) true = box27034_3_gram258_right := by decide +kernel

private def box27034_3_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram258_left.bind (run row27034Orientation.signs 3 0x421021b0b260))).map Grid.toRows)
private def box27034_3_gram259_run0 : Option (Grid 12) := box27034_3_gram259_run0Rows.map Grid.ofRows
private theorem box27034_3_gram259_run0_eq : (box27034_3_gram258_left.bind (run row27034Orientation.signs 3 0x421021b0b260)) = box27034_3_gram259_run0 := by decide +kernel

private theorem box27034_3_gram259_run : box27034_3_gram258_left.bind (run row27034Orientation.signs 3 0x421021b0b260) = box27034_3_gram259_run0 :=
  box27034_3_gram259_run0_eq

private def box27034_3_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram259_run0 0 0 0 6 (181710956565044) false).map Grid.toRows)
private def box27034_3_gram259_left : Option (Grid 12) := box27034_3_gram259_leftRows.map Grid.ofRows
private theorem box27034_3_gram259_left_eq : splitChild? row27034Orientation.signs box27034_3_gram259_run0 0 0 0 6 (181710956565044) false = box27034_3_gram259_left := by decide +kernel

private def box27034_3_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram259_run0 0 0 0 6 (181710956565044) true).map Grid.toRows)
private def box27034_3_gram259_right : Option (Grid 12) := box27034_3_gram259_rightRows.map Grid.ofRows
private theorem box27034_3_gram259_right_eq : splitChild? row27034Orientation.signs box27034_3_gram259_run0 0 0 0 6 (181710956565044) true = box27034_3_gram259_right := by decide +kernel

private def box27034_3_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram259_left.bind (run row27034Orientation.signs 7 0xb310b12063103210b26021606140))).map Grid.toRows)
private def box27034_3_gram260_run0 : Option (Grid 12) := box27034_3_gram260_run0Rows.map Grid.ofRows
private theorem box27034_3_gram260_run0_eq : (box27034_3_gram259_left.bind (run row27034Orientation.signs 7 0xb310b12063103210b26021606140)) = box27034_3_gram260_run0 := by decide +kernel

private theorem box27034_3_gram260_run : box27034_3_gram259_left.bind (run row27034Orientation.signs 7 0xb310b12063103210b26021606140) = box27034_3_gram260_run0 :=
  box27034_3_gram260_run0_eq

private def box27034_3_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram260_run0 0 0 4 6 (-134601616162645) false).map Grid.toRows)
private def box27034_3_gram260_left : Option (Grid 12) := box27034_3_gram260_leftRows.map Grid.ofRows
private theorem box27034_3_gram260_left_eq : splitChild? row27034Orientation.signs box27034_3_gram260_run0 0 0 4 6 (-134601616162645) false = box27034_3_gram260_left := by decide +kernel

private def box27034_3_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram260_run0 0 0 4 6 (-134601616162645) true).map Grid.toRows)
private def box27034_3_gram260_right : Option (Grid 12) := box27034_3_gram260_rightRows.map Grid.ofRows
private theorem box27034_3_gram260_right_eq : splitChild? row27034Orientation.signs box27034_3_gram260_run0 0 0 4 6 (-134601616162645) true = box27034_3_gram260_right := by decide +kernel

private def box27034_3_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram260_left.bind (run row27034Orientation.signs 19 0x6294926492b3b963423121b0b140b42032104296936492b3b96321b0b14063949364b4606340))).map Grid.toRows)
private def box27034_3_gram261_run0 : Option (Grid 12) := box27034_3_gram261_run0Rows.map Grid.ofRows
private theorem box27034_3_gram261_run0_eq : (box27034_3_gram260_left.bind (run row27034Orientation.signs 19 0x6294926492b3b963423121b0b140b42032104296936492b3b96321b0b14063949364b4606340)) = box27034_3_gram261_run0 := by decide +kernel

private theorem box27034_3_gram261_run : box27034_3_gram260_left.bind (run row27034Orientation.signs 19 0x6294926492b3b963423121b0b140b42032104296936492b3b96321b0b14063949364b4606340) = box27034_3_gram261_run0 :=
  box27034_3_gram261_run0_eq

def box27034_3_gram261 : Tree 12 := .close 19 0x6294926492b3b963423121b0b140b42032104296936492b3b96321b0b14063949364b4606340
private theorem box27034_3_gram261_checked : box27034_3_gram261.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram260_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram261_run (by decide +kernel)

private def box27034_3_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram260_right.bind (run row27034Orientation.signs 7 0x429692b3b96342b09364b4636340))).map Grid.toRows)
private def box27034_3_gram262_run0 : Option (Grid 12) := box27034_3_gram262_run0Rows.map Grid.ofRows
private theorem box27034_3_gram262_run0_eq : (box27034_3_gram260_right.bind (run row27034Orientation.signs 7 0x429692b3b96342b09364b4636340)) = box27034_3_gram262_run0 := by decide +kernel

private theorem box27034_3_gram262_run : box27034_3_gram260_right.bind (run row27034Orientation.signs 7 0x429692b3b96342b09364b4636340) = box27034_3_gram262_run0 :=
  box27034_3_gram262_run0_eq

def box27034_3_gram262 : Tree 12 := .close 7 0x429692b3b96342b09364b4636340
private theorem box27034_3_gram262_checked : box27034_3_gram262.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram260_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram262_run (by decide +kernel)

def box27034_3_gram260 : Tree 12 := .split 7 0xb310b12063103210b26021606140 4 6 (-134601616162645) box27034_3_gram261 box27034_3_gram262
private theorem box27034_3_gram260_checked : box27034_3_gram260.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram259_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram260_run box27034_3_gram260_left_eq box27034_3_gram260_right_eq box27034_3_gram261_checked box27034_3_gram262_checked

private def box27034_3_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram259_right.bind (run row27034Orientation.signs 11 0x4231b260321060b221b0b26060b2b260b140b4606120))).map Grid.toRows)
private def box27034_3_gram263_run0 : Option (Grid 12) := box27034_3_gram263_run0Rows.map Grid.ofRows
private theorem box27034_3_gram263_run0_eq : (box27034_3_gram259_right.bind (run row27034Orientation.signs 11 0x4231b260321060b221b0b26060b2b260b140b4606120)) = box27034_3_gram263_run0 := by decide +kernel

private theorem box27034_3_gram263_run : box27034_3_gram259_right.bind (run row27034Orientation.signs 11 0x4231b260321060b221b0b26060b2b260b140b4606120) = box27034_3_gram263_run0 :=
  box27034_3_gram263_run0_eq

private def box27034_3_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram263_run0 0 0 4 6 (-134601616162645) false).map Grid.toRows)
private def box27034_3_gram263_left : Option (Grid 12) := box27034_3_gram263_leftRows.map Grid.ofRows
private theorem box27034_3_gram263_left_eq : splitChild? row27034Orientation.signs box27034_3_gram263_run0 0 0 4 6 (-134601616162645) false = box27034_3_gram263_left := by decide +kernel

private def box27034_3_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram263_run0 0 0 4 6 (-134601616162645) true).map Grid.toRows)
private def box27034_3_gram263_right : Option (Grid 12) := box27034_3_gram263_rightRows.map Grid.ofRows
private theorem box27034_3_gram263_right_eq : splitChild? row27034Orientation.signs box27034_3_gram263_run0 0 0 4 6 (-134601616162645) true = box27034_3_gram263_right := by decide +kernel

private def box27034_3_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram263_left.bind (run row27034Orientation.signs 14 0x42969231423121b0b140321093649164632121b0b460b16063406140))).map Grid.toRows)
private def box27034_3_gram264_run0 : Option (Grid 12) := box27034_3_gram264_run0Rows.map Grid.ofRows
private theorem box27034_3_gram264_run0_eq : (box27034_3_gram263_left.bind (run row27034Orientation.signs 14 0x42969231423121b0b140321093649164632121b0b460b16063406140)) = box27034_3_gram264_run0 := by decide +kernel

private theorem box27034_3_gram264_run : box27034_3_gram263_left.bind (run row27034Orientation.signs 14 0x42969231423121b0b140321093649164632121b0b460b16063406140) = box27034_3_gram264_run0 :=
  box27034_3_gram264_run0_eq

def box27034_3_gram264 : Tree 12 := .close 14 0x42969231423121b0b140321093649164632121b0b460b16063406140
private theorem box27034_3_gram264_checked : box27034_3_gram264.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram263_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram264_run (by decide +kernel)

private def box27034_3_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram263_right.bind (run row27034Orientation.signs 5 0x42969231936491646340))).map Grid.toRows)
private def box27034_3_gram265_run0 : Option (Grid 12) := box27034_3_gram265_run0Rows.map Grid.ofRows
private theorem box27034_3_gram265_run0_eq : (box27034_3_gram263_right.bind (run row27034Orientation.signs 5 0x42969231936491646340)) = box27034_3_gram265_run0 := by decide +kernel

private theorem box27034_3_gram265_run : box27034_3_gram263_right.bind (run row27034Orientation.signs 5 0x42969231936491646340) = box27034_3_gram265_run0 :=
  box27034_3_gram265_run0_eq

def box27034_3_gram265 : Tree 12 := .close 5 0x42969231936491646340
private theorem box27034_3_gram265_checked : box27034_3_gram265.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram263_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram265_run (by decide +kernel)

def box27034_3_gram263 : Tree 12 := .split 11 0x4231b260321060b221b0b26060b2b260b140b4606120 4 6 (-134601616162645) box27034_3_gram264 box27034_3_gram265
private theorem box27034_3_gram263_checked : box27034_3_gram263.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram259_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram263_run box27034_3_gram263_left_eq box27034_3_gram263_right_eq box27034_3_gram264_checked box27034_3_gram265_checked

def box27034_3_gram259 : Tree 12 := .split 3 0x421021b0b260 0 6 (181710956565044) box27034_3_gram260 box27034_3_gram263
private theorem box27034_3_gram259_checked : box27034_3_gram259.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram258_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram259_run box27034_3_gram259_left_eq box27034_3_gram259_right_eq box27034_3_gram260_checked box27034_3_gram263_checked

private def box27034_3_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram258_right.bind (run row27034Orientation.signs 4 0x4210321021b0b260))).map Grid.toRows)
private def box27034_3_gram266_run0 : Option (Grid 12) := box27034_3_gram266_run0Rows.map Grid.ofRows
private theorem box27034_3_gram266_run0_eq : (box27034_3_gram258_right.bind (run row27034Orientation.signs 4 0x4210321021b0b260)) = box27034_3_gram266_run0 := by decide +kernel

private theorem box27034_3_gram266_run : box27034_3_gram258_right.bind (run row27034Orientation.signs 4 0x4210321021b0b260) = box27034_3_gram266_run0 :=
  box27034_3_gram266_run0_eq

private def box27034_3_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram266_run0 0 0 0 6 (181710956565044) false).map Grid.toRows)
private def box27034_3_gram266_left : Option (Grid 12) := box27034_3_gram266_leftRows.map Grid.ofRows
private theorem box27034_3_gram266_left_eq : splitChild? row27034Orientation.signs box27034_3_gram266_run0 0 0 0 6 (181710956565044) false = box27034_3_gram266_left := by decide +kernel

private def box27034_3_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram266_run0 0 0 0 6 (181710956565044) true).map Grid.toRows)
private def box27034_3_gram266_right : Option (Grid 12) := box27034_3_gram266_rightRows.map Grid.ofRows
private theorem box27034_3_gram266_right_eq : splitChild? row27034Orientation.signs box27034_3_gram266_run0 0 0 0 6 (181710956565044) true = box27034_3_gram266_right := by decide +kernel

private def box27034_3_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram266_left.bind (run row27034Orientation.signs 11 0xb410b31032109364b1206310423121b0b260b1606140))).map Grid.toRows)
private def box27034_3_gram267_run0 : Option (Grid 12) := box27034_3_gram267_run0Rows.map Grid.ofRows
private theorem box27034_3_gram267_run0_eq : (box27034_3_gram266_left.bind (run row27034Orientation.signs 11 0xb410b31032109364b1206310423121b0b260b1606140)) = box27034_3_gram267_run0 := by decide +kernel

private theorem box27034_3_gram267_run : box27034_3_gram266_left.bind (run row27034Orientation.signs 11 0xb410b31032109364b1206310423121b0b260b1606140) = box27034_3_gram267_run0 :=
  box27034_3_gram267_run0_eq

private def box27034_3_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram267_run0 0 0 4 6 (-134601616162645) false).map Grid.toRows)
private def box27034_3_gram267_left : Option (Grid 12) := box27034_3_gram267_leftRows.map Grid.ofRows
private theorem box27034_3_gram267_left_eq : splitChild? row27034Orientation.signs box27034_3_gram267_run0 0 0 4 6 (-134601616162645) false = box27034_3_gram267_left := by decide +kernel

private def box27034_3_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram267_run0 0 0 4 6 (-134601616162645) true).map Grid.toRows)
private def box27034_3_gram267_right : Option (Grid 12) := box27034_3_gram267_rightRows.map Grid.ofRows
private theorem box27034_3_gram267_right_eq : splitChild? row27034Orientation.signs box27034_3_gram267_run0 0 0 4 6 (-134601616162645) true = box27034_3_gram267_right := by decide +kernel

private def box27034_3_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram267_left.bind (run row27034Orientation.signs 8 0x6420429692b3b9636394936442606340))).map Grid.toRows)
private def box27034_3_gram268_run0 : Option (Grid 12) := box27034_3_gram268_run0Rows.map Grid.ofRows
private theorem box27034_3_gram268_run0_eq : (box27034_3_gram267_left.bind (run row27034Orientation.signs 8 0x6420429692b3b9636394936442606340)) = box27034_3_gram268_run0 := by decide +kernel

private theorem box27034_3_gram268_run : box27034_3_gram267_left.bind (run row27034Orientation.signs 8 0x6420429692b3b9636394936442606340) = box27034_3_gram268_run0 :=
  box27034_3_gram268_run0_eq

def box27034_3_gram268 : Tree 12 := .close 8 0x6420429692b3b9636394936442606340
private theorem box27034_3_gram268_checked : box27034_3_gram268.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram267_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram268_run (by decide +kernel)

private def box27034_3_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram267_right.bind (run row27034Orientation.signs 6 0x429692b3b96342b0b4606340))).map Grid.toRows)
private def box27034_3_gram269_run0 : Option (Grid 12) := box27034_3_gram269_run0Rows.map Grid.ofRows
private theorem box27034_3_gram269_run0_eq : (box27034_3_gram267_right.bind (run row27034Orientation.signs 6 0x429692b3b96342b0b4606340)) = box27034_3_gram269_run0 := by decide +kernel

private theorem box27034_3_gram269_run : box27034_3_gram267_right.bind (run row27034Orientation.signs 6 0x429692b3b96342b0b4606340) = box27034_3_gram269_run0 :=
  box27034_3_gram269_run0_eq

def box27034_3_gram269 : Tree 12 := .close 6 0x429692b3b96342b0b4606340
private theorem box27034_3_gram269_checked : box27034_3_gram269.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram267_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram269_run (by decide +kernel)

def box27034_3_gram267 : Tree 12 := .split 11 0xb410b31032109364b1206310423121b0b260b1606140 4 6 (-134601616162645) box27034_3_gram268 box27034_3_gram269
private theorem box27034_3_gram267_checked : box27034_3_gram267.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram266_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram267_run box27034_3_gram267_left_eq box27034_3_gram267_right_eq box27034_3_gram268_checked box27034_3_gram269_checked

private def box27034_3_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram266_right.bind (run row27034Orientation.signs 8 0x4231b310321021b0b140b120b2606120))).map Grid.toRows)
private def box27034_3_gram270_run0 : Option (Grid 12) := box27034_3_gram270_run0Rows.map Grid.ofRows
private theorem box27034_3_gram270_run0_eq : (box27034_3_gram266_right.bind (run row27034Orientation.signs 8 0x4231b310321021b0b140b120b2606120)) = box27034_3_gram270_run0 := by decide +kernel

private theorem box27034_3_gram270_run : box27034_3_gram266_right.bind (run row27034Orientation.signs 8 0x4231b310321021b0b140b120b2606120) = box27034_3_gram270_run0 :=
  box27034_3_gram270_run0_eq

private def box27034_3_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram270_run0 0 0 4 6 (-134601616162645) false).map Grid.toRows)
private def box27034_3_gram270_left : Option (Grid 12) := box27034_3_gram270_leftRows.map Grid.ofRows
private theorem box27034_3_gram270_left_eq : splitChild? row27034Orientation.signs box27034_3_gram270_run0 0 0 4 6 (-134601616162645) false = box27034_3_gram270_left := by decide +kernel

private def box27034_3_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram270_run0 0 0 4 6 (-134601616162645) true).map Grid.toRows)
private def box27034_3_gram270_right : Option (Grid 12) := box27034_3_gram270_rightRows.map Grid.ofRows
private theorem box27034_3_gram270_right_eq : splitChild? row27034Orientation.signs box27034_3_gram270_run0 0 0 4 6 (-134601616162645) true = box27034_3_gram270_right := by decide +kernel

private def box27034_3_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram270_left.bind (run row27034Orientation.signs 17 0x4320321042963296936492b3b963423121b0b140321063949364b460216063406140))).map Grid.toRows)
private def box27034_3_gram271_run0 : Option (Grid 12) := box27034_3_gram271_run0Rows.map Grid.ofRows
private theorem box27034_3_gram271_run0_eq : (box27034_3_gram270_left.bind (run row27034Orientation.signs 17 0x4320321042963296936492b3b963423121b0b140321063949364b460216063406140)) = box27034_3_gram271_run0 := by decide +kernel

private theorem box27034_3_gram271_run : box27034_3_gram270_left.bind (run row27034Orientation.signs 17 0x4320321042963296936492b3b963423121b0b140321063949364b460216063406140) = box27034_3_gram271_run0 :=
  box27034_3_gram271_run0_eq

def box27034_3_gram271 : Tree 12 := .close 17 0x4320321042963296936492b3b963423121b0b140321063949364b460216063406140
private theorem box27034_3_gram271_checked : box27034_3_gram271.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram270_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram271_run (by decide +kernel)

private def box27034_3_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram270_right.bind (run row27034Orientation.signs 5 0x429692b3b96393646340))).map Grid.toRows)
private def box27034_3_gram272_run0 : Option (Grid 12) := box27034_3_gram272_run0Rows.map Grid.ofRows
private theorem box27034_3_gram272_run0_eq : (box27034_3_gram270_right.bind (run row27034Orientation.signs 5 0x429692b3b96393646340)) = box27034_3_gram272_run0 := by decide +kernel

private theorem box27034_3_gram272_run : box27034_3_gram270_right.bind (run row27034Orientation.signs 5 0x429692b3b96393646340) = box27034_3_gram272_run0 :=
  box27034_3_gram272_run0_eq

def box27034_3_gram272 : Tree 12 := .close 5 0x429692b3b96393646340
private theorem box27034_3_gram272_checked : box27034_3_gram272.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram270_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram272_run (by decide +kernel)

def box27034_3_gram270 : Tree 12 := .split 8 0x4231b310321021b0b140b120b2606120 4 6 (-134601616162645) box27034_3_gram271 box27034_3_gram272
private theorem box27034_3_gram270_checked : box27034_3_gram270.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram266_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram270_run box27034_3_gram270_left_eq box27034_3_gram270_right_eq box27034_3_gram271_checked box27034_3_gram272_checked

def box27034_3_gram266 : Tree 12 := .split 4 0x4210321021b0b260 0 6 (181710956565044) box27034_3_gram267 box27034_3_gram270
private theorem box27034_3_gram266_checked : box27034_3_gram266.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram258_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram266_run box27034_3_gram266_left_eq box27034_3_gram266_right_eq box27034_3_gram267_checked box27034_3_gram270_checked

def box27034_3_gram258 : Tree 12 := .split 0 0x0 0 11 (86271917279215) box27034_3_gram259 box27034_3_gram266
private theorem box27034_3_gram258_checked : box27034_3_gram258.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram252_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram258_run box27034_3_gram258_left_eq box27034_3_gram258_right_eq box27034_3_gram259_checked box27034_3_gram266_checked

def box27034_3_gram252 : Tree 12 := .split 1 0x6120 4 6 (-158156286363845) box27034_3_gram253 box27034_3_gram258
private theorem box27034_3_gram252_checked : box27034_3_gram252.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram226_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram252_run box27034_3_gram252_left_eq box27034_3_gram252_right_eq box27034_3_gram253_checked box27034_3_gram258_checked

def box27034_3_gram226 : Tree 12 := .split 0 0x0 0 6 (158156286363844) box27034_3_gram227 box27034_3_gram252
private theorem box27034_3_gram226_checked : box27034_3_gram226.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram196_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram226_run box27034_3_gram226_left_eq box27034_3_gram226_right_eq box27034_3_gram227_checked box27034_3_gram252_checked

def box27034_3_gram196 : Tree 12 := .split 2 0xb4966394 0 11 (62473175381809) box27034_3_gram197 box27034_3_gram226
theorem box27034_3_gram196_checked : box27034_3_gram196.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram195_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram196_run box27034_3_gram196_left_eq box27034_3_gram196_right_eq box27034_3_gram197_checked box27034_3_gram226_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
