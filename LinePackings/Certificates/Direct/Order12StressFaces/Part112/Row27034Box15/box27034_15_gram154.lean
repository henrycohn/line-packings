module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box15.Bounds

/-! # Gram checks for row 27034 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_15_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram153_left.bind (run row27034Orientation.signs 2 0x61406320))).map Grid.toRows)
private def box27034_15_gram154_run0 : Option (Grid 12) := box27034_15_gram154_run0Rows.map Grid.ofRows
private theorem box27034_15_gram154_run0_eq : (box27034_15_gram153_left.bind (run row27034Orientation.signs 2 0x61406320)) = box27034_15_gram154_run0 := by decide +kernel

private theorem box27034_15_gram154_run : box27034_15_gram153_left.bind (run row27034Orientation.signs 2 0x61406320) = box27034_15_gram154_run0 :=
  box27034_15_gram154_run0_eq

private def box27034_15_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram154_run0 0 0 4 6 (-119787614801521) false).map Grid.toRows)
private def box27034_15_gram154_left : Option (Grid 12) := box27034_15_gram154_leftRows.map Grid.ofRows
private theorem box27034_15_gram154_left_eq : splitChild? row27034Orientation.signs box27034_15_gram154_run0 0 0 4 6 (-119787614801521) false = box27034_15_gram154_left := by decide +kernel

private def box27034_15_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram154_run0 0 0 4 6 (-119787614801521) true).map Grid.toRows)
private def box27034_15_gram154_right : Option (Grid 12) := box27034_15_gram154_rightRows.map Grid.ofRows
private theorem box27034_15_gram154_right_eq : splitChild? row27034Orientation.signs box27034_15_gram154_run0 0 0 4 6 (-119787614801521) true = box27034_15_gram154_right := by decide +kernel

private def box27034_15_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram154_left.bind (run row27034Orientation.signs 1 0xb496))).map Grid.toRows)
private def box27034_15_gram155_run0 : Option (Grid 12) := box27034_15_gram155_run0Rows.map Grid.ofRows
private theorem box27034_15_gram155_run0_eq : (box27034_15_gram154_left.bind (run row27034Orientation.signs 1 0xb496)) = box27034_15_gram155_run0 := by decide +kernel

private theorem box27034_15_gram155_run : box27034_15_gram154_left.bind (run row27034Orientation.signs 1 0xb496) = box27034_15_gram155_run0 :=
  box27034_15_gram155_run0_eq

private def box27034_15_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram155_run0 0 0 0 11 (70647831499352) false).map Grid.toRows)
private def box27034_15_gram155_left : Option (Grid 12) := box27034_15_gram155_leftRows.map Grid.ofRows
private theorem box27034_15_gram155_left_eq : splitChild? row27034Orientation.signs box27034_15_gram155_run0 0 0 0 11 (70647831499352) false = box27034_15_gram155_left := by decide +kernel

private def box27034_15_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram155_run0 0 0 0 11 (70647831499352) true).map Grid.toRows)
private def box27034_15_gram155_right : Option (Grid 12) := box27034_15_gram155_rightRows.map Grid.ofRows
private theorem box27034_15_gram155_right_eq : splitChild? row27034Orientation.signs box27034_15_gram155_run0 0 0 0 11 (70647831499352) true = box27034_15_gram155_right := by decide +kernel

private def box27034_15_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram155_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_15_gram156_run0 : Option (Grid 12) := box27034_15_gram156_run0Rows.map Grid.ofRows
private theorem box27034_15_gram156_run0_eq : (box27034_15_gram155_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_15_gram156_run0 := by decide +kernel

private theorem box27034_15_gram156_run : box27034_15_gram155_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_15_gram156_run0 :=
  box27034_15_gram156_run0_eq

private def box27034_15_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram156_run0 0 0 0 6 (74831993377561) false).map Grid.toRows)
private def box27034_15_gram156_left : Option (Grid 12) := box27034_15_gram156_leftRows.map Grid.ofRows
private theorem box27034_15_gram156_left_eq : splitChild? row27034Orientation.signs box27034_15_gram156_run0 0 0 0 6 (74831993377561) false = box27034_15_gram156_left := by decide +kernel

private def box27034_15_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram156_run0 0 0 0 6 (74831993377561) true).map Grid.toRows)
private def box27034_15_gram156_right : Option (Grid 12) := box27034_15_gram156_rightRows.map Grid.ofRows
private theorem box27034_15_gram156_right_eq : splitChild? row27034Orientation.signs box27034_15_gram156_run0 0 0 0 6 (74831993377561) true = box27034_15_gram156_right := by decide +kernel

private def box27034_15_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram156_left.bind (run row27034Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box27034_15_gram157_run0 : Option (Grid 12) := box27034_15_gram157_run0Rows.map Grid.ofRows
private theorem box27034_15_gram157_run0_eq : (box27034_15_gram156_left.bind (run row27034Orientation.signs 1 0x90b6)) = box27034_15_gram157_run0 := by decide +kernel

private theorem box27034_15_gram157_run : box27034_15_gram156_left.bind (run row27034Orientation.signs 1 0x90b6) = box27034_15_gram157_run0 :=
  box27034_15_gram157_run0_eq

private def box27034_15_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram157_run0 0 0 4 6 (-164743236225480) false).map Grid.toRows)
private def box27034_15_gram157_left : Option (Grid 12) := box27034_15_gram157_leftRows.map Grid.ofRows
private theorem box27034_15_gram157_left_eq : splitChild? row27034Orientation.signs box27034_15_gram157_run0 0 0 4 6 (-164743236225480) false = box27034_15_gram157_left := by decide +kernel

private def box27034_15_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram157_run0 0 0 4 6 (-164743236225480) true).map Grid.toRows)
private def box27034_15_gram157_right : Option (Grid 12) := box27034_15_gram157_rightRows.map Grid.ofRows
private theorem box27034_15_gram157_right_eq : splitChild? row27034Orientation.signs box27034_15_gram157_run0 0 0 4 6 (-164743236225480) true = box27034_15_gram157_right := by decide +kernel

private def box27034_15_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram157_left.bind (run row27034Orientation.signs 7 0xb496b94090439364b4966394b460))).map Grid.toRows)
private def box27034_15_gram158_run0 : Option (Grid 12) := box27034_15_gram158_run0Rows.map Grid.ofRows
private theorem box27034_15_gram158_run0_eq : (box27034_15_gram157_left.bind (run row27034Orientation.signs 7 0xb496b94090439364b4966394b460)) = box27034_15_gram158_run0 := by decide +kernel

private theorem box27034_15_gram158_run : box27034_15_gram157_left.bind (run row27034Orientation.signs 7 0xb496b94090439364b4966394b460) = box27034_15_gram158_run0 :=
  box27034_15_gram158_run0_eq

def box27034_15_gram158 : Tree 12 := .close 7 0xb496b94090439364b4966394b460
private theorem box27034_15_gram158_checked : box27034_15_gram158.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram157_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram158_run (by decide +kernel)

private def box27034_15_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram157_right.bind (run row27034Orientation.signs 17 0xb094b964b0649043b46064b9b496b964936464b0b460634064b9b49663b464b0b460))).map Grid.toRows)
private def box27034_15_gram159_run0 : Option (Grid 12) := box27034_15_gram159_run0Rows.map Grid.ofRows
private theorem box27034_15_gram159_run0_eq : (box27034_15_gram157_right.bind (run row27034Orientation.signs 17 0xb094b964b0649043b46064b9b496b964936464b0b460634064b9b49663b464b0b460)) = box27034_15_gram159_run0 := by decide +kernel

private theorem box27034_15_gram159_run : box27034_15_gram157_right.bind (run row27034Orientation.signs 17 0xb094b964b0649043b46064b9b496b964936464b0b460634064b9b49663b464b0b460) = box27034_15_gram159_run0 :=
  box27034_15_gram159_run0_eq

def box27034_15_gram159 : Tree 12 := .close 17 0xb094b964b0649043b46064b9b496b964936464b0b460634064b9b49663b464b0b460
private theorem box27034_15_gram159_checked : box27034_15_gram159.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram157_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram159_run (by decide +kernel)

def box27034_15_gram157 : Tree 12 := .split 1 0x90b6 4 6 (-164743236225480) box27034_15_gram158 box27034_15_gram159
private theorem box27034_15_gram157_checked : box27034_15_gram157.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram156_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram157_run box27034_15_gram157_left_eq box27034_15_gram157_right_eq box27034_15_gram158_checked box27034_15_gram159_checked

private theorem box27034_15_gram160_run : box27034_15_gram156_right.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram156_right :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram156_right

private def box27034_15_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram156_right 0 0 4 6 (-164743236225480) false).map Grid.toRows)
private def box27034_15_gram160_left : Option (Grid 12) := box27034_15_gram160_leftRows.map Grid.ofRows
private theorem box27034_15_gram160_left_eq : splitChild? row27034Orientation.signs box27034_15_gram156_right 0 0 4 6 (-164743236225480) false = box27034_15_gram160_left := by decide +kernel

private def box27034_15_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram156_right 0 0 4 6 (-164743236225480) true).map Grid.toRows)
private def box27034_15_gram160_right : Option (Grid 12) := box27034_15_gram160_rightRows.map Grid.ofRows
private theorem box27034_15_gram160_right_eq : splitChild? row27034Orientation.signs box27034_15_gram156_right 0 0 4 6 (-164743236225480) true = box27034_15_gram160_right := by decide +kernel

private def box27034_15_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram160_left.bind (run row27034Orientation.signs 2 0xb4964260))).map Grid.toRows)
private def box27034_15_gram161_run0 : Option (Grid 12) := box27034_15_gram161_run0Rows.map Grid.ofRows
private theorem box27034_15_gram161_run0_eq : (box27034_15_gram160_left.bind (run row27034Orientation.signs 2 0xb4964260)) = box27034_15_gram161_run0 := by decide +kernel

private theorem box27034_15_gram161_run : box27034_15_gram160_left.bind (run row27034Orientation.signs 2 0xb4964260) = box27034_15_gram161_run0 :=
  box27034_15_gram161_run0_eq

private def box27034_15_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram161_run0 0 0 0 11 (47472660474338) false).map Grid.toRows)
private def box27034_15_gram161_left : Option (Grid 12) := box27034_15_gram161_leftRows.map Grid.ofRows
private theorem box27034_15_gram161_left_eq : splitChild? row27034Orientation.signs box27034_15_gram161_run0 0 0 0 11 (47472660474338) false = box27034_15_gram161_left := by decide +kernel

private def box27034_15_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram161_run0 0 0 0 11 (47472660474338) true).map Grid.toRows)
private def box27034_15_gram161_right : Option (Grid 12) := box27034_15_gram161_rightRows.map Grid.ofRows
private theorem box27034_15_gram161_right_eq : splitChild? row27034Orientation.signs box27034_15_gram161_run0 0 0 0 11 (47472660474338) true = box27034_15_gram161_right := by decide +kernel

private def box27034_15_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram161_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_15_gram162_run0 : Option (Grid 12) := box27034_15_gram162_run0Rows.map Grid.ofRows
private theorem box27034_15_gram162_run0_eq : (box27034_15_gram161_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_15_gram162_run0 := by decide +kernel

private theorem box27034_15_gram162_run : box27034_15_gram161_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_15_gram162_run0 :=
  box27034_15_gram162_run0_eq

private def box27034_15_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram162_run0 0 0 0 6 (97309804089540) false).map Grid.toRows)
private def box27034_15_gram162_left : Option (Grid 12) := box27034_15_gram162_leftRows.map Grid.ofRows
private theorem box27034_15_gram162_left_eq : splitChild? row27034Orientation.signs box27034_15_gram162_run0 0 0 0 6 (97309804089540) false = box27034_15_gram162_left := by decide +kernel

private def box27034_15_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram162_run0 0 0 0 6 (97309804089540) true).map Grid.toRows)
private def box27034_15_gram162_right : Option (Grid 12) := box27034_15_gram162_rightRows.map Grid.ofRows
private theorem box27034_15_gram162_right_eq : splitChild? row27034Orientation.signs box27034_15_gram162_run0 0 0 0 6 (97309804089540) true = box27034_15_gram162_right := by decide +kernel

private def box27034_15_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram162_left.bind (run row27034Orientation.signs 2 0xb460b260))).map Grid.toRows)
private def box27034_15_gram163_run0 : Option (Grid 12) := box27034_15_gram163_run0Rows.map Grid.ofRows
private theorem box27034_15_gram163_run0_eq : (box27034_15_gram162_left.bind (run row27034Orientation.signs 2 0xb460b260)) = box27034_15_gram163_run0 := by decide +kernel

private theorem box27034_15_gram163_run : box27034_15_gram162_left.bind (run row27034Orientation.signs 2 0xb460b260) = box27034_15_gram163_run0 :=
  box27034_15_gram163_run0_eq

private def box27034_15_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram163_run0 0 0 4 6 (-187221046937460) false).map Grid.toRows)
private def box27034_15_gram163_left : Option (Grid 12) := box27034_15_gram163_leftRows.map Grid.ofRows
private theorem box27034_15_gram163_left_eq : splitChild? row27034Orientation.signs box27034_15_gram163_run0 0 0 4 6 (-187221046937460) false = box27034_15_gram163_left := by decide +kernel

private def box27034_15_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram163_run0 0 0 4 6 (-187221046937460) true).map Grid.toRows)
private def box27034_15_gram163_right : Option (Grid 12) := box27034_15_gram163_rightRows.map Grid.ofRows
private theorem box27034_15_gram163_right_eq : splitChild? row27034Orientation.signs box27034_15_gram163_run0 0 0 4 6 (-187221046937460) true = box27034_15_gram163_right := by decide +kernel

private def box27034_15_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram163_left.bind (run row27034Orientation.signs 9 0xb420429692b4b964423142b021b0b140b496))).map Grid.toRows)
private def box27034_15_gram164_run0 : Option (Grid 12) := box27034_15_gram164_run0Rows.map Grid.ofRows
private theorem box27034_15_gram164_run0_eq : (box27034_15_gram163_left.bind (run row27034Orientation.signs 9 0xb420429692b4b964423142b021b0b140b496)) = box27034_15_gram164_run0 := by decide +kernel

private theorem box27034_15_gram164_run : box27034_15_gram163_left.bind (run row27034Orientation.signs 9 0xb420429692b4b964423142b021b0b140b496) = box27034_15_gram164_run0 :=
  box27034_15_gram164_run0_eq

def box27034_15_gram164 : Tree 12 := .close 9 0xb420429692b4b964423142b021b0b140b496
private theorem box27034_15_gram164_checked : box27034_15_gram164.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram163_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram164_run (by decide +kernel)

private def box27034_15_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram163_right.bind (run row27034Orientation.signs 5 0x429692b4b96442b0b460))).map Grid.toRows)
private def box27034_15_gram165_run0 : Option (Grid 12) := box27034_15_gram165_run0Rows.map Grid.ofRows
private theorem box27034_15_gram165_run0_eq : (box27034_15_gram163_right.bind (run row27034Orientation.signs 5 0x429692b4b96442b0b460)) = box27034_15_gram165_run0 := by decide +kernel

private theorem box27034_15_gram165_run : box27034_15_gram163_right.bind (run row27034Orientation.signs 5 0x429692b4b96442b0b460) = box27034_15_gram165_run0 :=
  box27034_15_gram165_run0_eq

def box27034_15_gram165 : Tree 12 := .close 5 0x429692b4b96442b0b460
private theorem box27034_15_gram165_checked : box27034_15_gram165.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram163_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram165_run (by decide +kernel)

def box27034_15_gram163 : Tree 12 := .split 2 0xb460b260 4 6 (-187221046937460) box27034_15_gram164 box27034_15_gram165
private theorem box27034_15_gram163_checked : box27034_15_gram163.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram162_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram163_run box27034_15_gram163_left_eq box27034_15_gram163_right_eq box27034_15_gram164_checked box27034_15_gram165_checked

private def box27034_15_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram162_right.bind (run row27034Orientation.signs 3 0x90b642b0b260))).map Grid.toRows)
private def box27034_15_gram166_run0 : Option (Grid 12) := box27034_15_gram166_run0Rows.map Grid.ofRows
private theorem box27034_15_gram166_run0_eq : (box27034_15_gram162_right.bind (run row27034Orientation.signs 3 0x90b642b0b260)) = box27034_15_gram166_run0 := by decide +kernel

private theorem box27034_15_gram166_run : box27034_15_gram162_right.bind (run row27034Orientation.signs 3 0x90b642b0b260) = box27034_15_gram166_run0 :=
  box27034_15_gram166_run0_eq

private def box27034_15_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram166_run0 0 0 4 6 (-187221046937460) false).map Grid.toRows)
private def box27034_15_gram166_left : Option (Grid 12) := box27034_15_gram166_leftRows.map Grid.ofRows
private theorem box27034_15_gram166_left_eq : splitChild? row27034Orientation.signs box27034_15_gram166_run0 0 0 4 6 (-187221046937460) false = box27034_15_gram166_left := by decide +kernel

private def box27034_15_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram166_run0 0 0 4 6 (-187221046937460) true).map Grid.toRows)
private def box27034_15_gram166_right : Option (Grid 12) := box27034_15_gram166_rightRows.map Grid.ofRows
private theorem box27034_15_gram166_right_eq : splitChild? row27034Orientation.signs box27034_15_gram166_run0 0 0 4 6 (-187221046937460) true = box27034_15_gram166_right := by decide +kernel

private def box27034_15_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram166_left.bind (run row27034Orientation.signs 13 0xb62161b021b0b240b140b420429692b4b96492b6b496b964b460))).map Grid.toRows)
private def box27034_15_gram167_run0 : Option (Grid 12) := box27034_15_gram167_run0Rows.map Grid.ofRows
private theorem box27034_15_gram167_run0_eq : (box27034_15_gram166_left.bind (run row27034Orientation.signs 13 0xb62161b021b0b240b140b420429692b4b96492b6b496b964b460)) = box27034_15_gram167_run0 := by decide +kernel

private theorem box27034_15_gram167_run : box27034_15_gram166_left.bind (run row27034Orientation.signs 13 0xb62161b021b0b240b140b420429692b4b96492b6b496b964b460) = box27034_15_gram167_run0 :=
  box27034_15_gram167_run0_eq

def box27034_15_gram167 : Tree 12 := .close 13 0xb62161b021b0b240b140b420429692b4b96492b6b496b964b460
private theorem box27034_15_gram167_checked : box27034_15_gram167.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram166_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram167_run (by decide +kernel)

private def box27034_15_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram166_right.bind (run row27034Orientation.signs 5 0x906292b090b4b964b460))).map Grid.toRows)
private def box27034_15_gram168_run0 : Option (Grid 12) := box27034_15_gram168_run0Rows.map Grid.ofRows
private theorem box27034_15_gram168_run0_eq : (box27034_15_gram166_right.bind (run row27034Orientation.signs 5 0x906292b090b4b964b460)) = box27034_15_gram168_run0 := by decide +kernel

private theorem box27034_15_gram168_run : box27034_15_gram166_right.bind (run row27034Orientation.signs 5 0x906292b090b4b964b460) = box27034_15_gram168_run0 :=
  box27034_15_gram168_run0_eq

def box27034_15_gram168 : Tree 12 := .close 5 0x906292b090b4b964b460
private theorem box27034_15_gram168_checked : box27034_15_gram168.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram166_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram168_run (by decide +kernel)

def box27034_15_gram166 : Tree 12 := .split 3 0x90b642b0b260 4 6 (-187221046937460) box27034_15_gram167 box27034_15_gram168
private theorem box27034_15_gram166_checked : box27034_15_gram166.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram162_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram166_run box27034_15_gram166_left_eq box27034_15_gram166_right_eq box27034_15_gram167_checked box27034_15_gram168_checked

def box27034_15_gram162 : Tree 12 := .split 1 0xb410 0 6 (97309804089540) box27034_15_gram163 box27034_15_gram166
private theorem box27034_15_gram162_checked : box27034_15_gram162.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram161_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram162_run box27034_15_gram162_left_eq box27034_15_gram162_right_eq box27034_15_gram163_checked box27034_15_gram166_checked

private def box27034_15_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram161_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_15_gram169_run0 : Option (Grid 12) := box27034_15_gram169_run0Rows.map Grid.ofRows
private theorem box27034_15_gram169_run0_eq : (box27034_15_gram161_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_15_gram169_run0 := by decide +kernel

private theorem box27034_15_gram169_run : box27034_15_gram161_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_15_gram169_run0 :=
  box27034_15_gram169_run0_eq

private def box27034_15_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram169_run0 0 0 0 6 (97309804089540) false).map Grid.toRows)
private def box27034_15_gram169_left : Option (Grid 12) := box27034_15_gram169_leftRows.map Grid.ofRows
private theorem box27034_15_gram169_left_eq : splitChild? row27034Orientation.signs box27034_15_gram169_run0 0 0 0 6 (97309804089540) false = box27034_15_gram169_left := by decide +kernel

private def box27034_15_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram169_run0 0 0 0 6 (97309804089540) true).map Grid.toRows)
private def box27034_15_gram169_right : Option (Grid 12) := box27034_15_gram169_rightRows.map Grid.ofRows
private theorem box27034_15_gram169_right_eq : splitChild? row27034Orientation.signs box27034_15_gram169_run0 0 0 0 6 (97309804089540) true = box27034_15_gram169_right := by decide +kernel

private def box27034_15_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram169_left.bind (run row27034Orientation.signs 3 0x90b6b460b260))).map Grid.toRows)
private def box27034_15_gram170_run0 : Option (Grid 12) := box27034_15_gram170_run0Rows.map Grid.ofRows
private theorem box27034_15_gram170_run0_eq : (box27034_15_gram169_left.bind (run row27034Orientation.signs 3 0x90b6b460b260)) = box27034_15_gram170_run0 := by decide +kernel

private theorem box27034_15_gram170_run : box27034_15_gram169_left.bind (run row27034Orientation.signs 3 0x90b6b460b260) = box27034_15_gram170_run0 :=
  box27034_15_gram170_run0_eq

private def box27034_15_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram170_run0 0 0 4 6 (-187221046937460) false).map Grid.toRows)
private def box27034_15_gram170_left : Option (Grid 12) := box27034_15_gram170_leftRows.map Grid.ofRows
private theorem box27034_15_gram170_left_eq : splitChild? row27034Orientation.signs box27034_15_gram170_run0 0 0 4 6 (-187221046937460) false = box27034_15_gram170_left := by decide +kernel

private def box27034_15_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram170_run0 0 0 4 6 (-187221046937460) true).map Grid.toRows)
private def box27034_15_gram170_right : Option (Grid 12) := box27034_15_gram170_rightRows.map Grid.ofRows
private theorem box27034_15_gram170_right_eq : splitChild? row27034Orientation.signs box27034_15_gram170_run0 0 0 4 6 (-187221046937460) true = box27034_15_gram170_right := by decide +kernel

private def box27034_15_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram170_left.bind (run row27034Orientation.signs 6 0xb420429692b4b96442b0b496))).map Grid.toRows)
private def box27034_15_gram171_run0 : Option (Grid 12) := box27034_15_gram171_run0Rows.map Grid.ofRows
private theorem box27034_15_gram171_run0_eq : (box27034_15_gram170_left.bind (run row27034Orientation.signs 6 0xb420429692b4b96442b0b496)) = box27034_15_gram171_run0 := by decide +kernel

private theorem box27034_15_gram171_run : box27034_15_gram170_left.bind (run row27034Orientation.signs 6 0xb420429692b4b96442b0b496) = box27034_15_gram171_run0 :=
  box27034_15_gram171_run0_eq

def box27034_15_gram171 : Tree 12 := .close 6 0xb420429692b4b96442b0b496
private theorem box27034_15_gram171_checked : box27034_15_gram171.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram170_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram171_run (by decide +kernel)

private def box27034_15_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram170_right.bind (run row27034Orientation.signs 3 0xb094b964b460))).map Grid.toRows)
private def box27034_15_gram172_run0 : Option (Grid 12) := box27034_15_gram172_run0Rows.map Grid.ofRows
private theorem box27034_15_gram172_run0_eq : (box27034_15_gram170_right.bind (run row27034Orientation.signs 3 0xb094b964b460)) = box27034_15_gram172_run0 := by decide +kernel

private theorem box27034_15_gram172_run : box27034_15_gram170_right.bind (run row27034Orientation.signs 3 0xb094b964b460) = box27034_15_gram172_run0 :=
  box27034_15_gram172_run0_eq

def box27034_15_gram172 : Tree 12 := .close 3 0xb094b964b460
private theorem box27034_15_gram172_checked : box27034_15_gram172.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram170_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram172_run (by decide +kernel)

def box27034_15_gram170 : Tree 12 := .split 3 0x90b6b460b260 4 6 (-187221046937460) box27034_15_gram171 box27034_15_gram172
private theorem box27034_15_gram170_checked : box27034_15_gram170.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram169_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram170_run box27034_15_gram170_left_eq box27034_15_gram170_right_eq box27034_15_gram171_checked box27034_15_gram172_checked

private def box27034_15_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram169_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_15_gram173_run0 : Option (Grid 12) := box27034_15_gram173_run0Rows.map Grid.ofRows
private theorem box27034_15_gram173_run0_eq : (box27034_15_gram169_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_15_gram173_run0 := by decide +kernel

private theorem box27034_15_gram173_run : box27034_15_gram169_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_15_gram173_run0 :=
  box27034_15_gram173_run0_eq

private def box27034_15_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram173_run0 0 0 4 6 (-187221046937460) false).map Grid.toRows)
private def box27034_15_gram173_left : Option (Grid 12) := box27034_15_gram173_leftRows.map Grid.ofRows
private theorem box27034_15_gram173_left_eq : splitChild? row27034Orientation.signs box27034_15_gram173_run0 0 0 4 6 (-187221046937460) false = box27034_15_gram173_left := by decide +kernel

private def box27034_15_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram173_run0 0 0 4 6 (-187221046937460) true).map Grid.toRows)
private def box27034_15_gram173_right : Option (Grid 12) := box27034_15_gram173_rightRows.map Grid.ofRows
private theorem box27034_15_gram173_right_eq : splitChild? row27034Orientation.signs box27034_15_gram173_run0 0 0 4 6 (-187221046937460) true = box27034_15_gram173_right := by decide +kernel

private def box27034_15_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram173_left.bind (run row27034Orientation.signs 15 0x9041914091309143906292b090b4b9649364906390b6b496639493646340))).map Grid.toRows)
private def box27034_15_gram174_run0 : Option (Grid 12) := box27034_15_gram174_run0Rows.map Grid.ofRows
private theorem box27034_15_gram174_run0_eq : (box27034_15_gram173_left.bind (run row27034Orientation.signs 15 0x9041914091309143906292b090b4b9649364906390b6b496639493646340)) = box27034_15_gram174_run0 := by decide +kernel

private theorem box27034_15_gram174_run : box27034_15_gram173_left.bind (run row27034Orientation.signs 15 0x9041914091309143906292b090b4b9649364906390b6b496639493646340) = box27034_15_gram174_run0 :=
  box27034_15_gram174_run0_eq

def box27034_15_gram174 : Tree 12 := .close 15 0x9041914091309143906292b090b4b9649364906390b6b496639493646340
private theorem box27034_15_gram174_checked : box27034_15_gram174.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram173_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram174_run (by decide +kernel)

private def box27034_15_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram173_right.bind (run row27034Orientation.signs 5 0x429692b4b96442b0b460))).map Grid.toRows)
private def box27034_15_gram175_run0 : Option (Grid 12) := box27034_15_gram175_run0Rows.map Grid.ofRows
private theorem box27034_15_gram175_run0_eq : (box27034_15_gram173_right.bind (run row27034Orientation.signs 5 0x429692b4b96442b0b460)) = box27034_15_gram175_run0 := by decide +kernel

private theorem box27034_15_gram175_run : box27034_15_gram173_right.bind (run row27034Orientation.signs 5 0x429692b4b96442b0b460) = box27034_15_gram175_run0 :=
  box27034_15_gram175_run0_eq

def box27034_15_gram175 : Tree 12 := .close 5 0x429692b4b96442b0b460
private theorem box27034_15_gram175_checked : box27034_15_gram175.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram173_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram175_run (by decide +kernel)

def box27034_15_gram173 : Tree 12 := .split 1 0xb260 4 6 (-187221046937460) box27034_15_gram174 box27034_15_gram175
private theorem box27034_15_gram173_checked : box27034_15_gram173.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram169_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram173_run box27034_15_gram173_left_eq box27034_15_gram173_right_eq box27034_15_gram174_checked box27034_15_gram175_checked

def box27034_15_gram169 : Tree 12 := .split 1 0xb410 0 6 (97309804089540) box27034_15_gram170 box27034_15_gram173
private theorem box27034_15_gram169_checked : box27034_15_gram169.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram161_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram169_run box27034_15_gram169_left_eq box27034_15_gram169_right_eq box27034_15_gram170_checked box27034_15_gram173_checked

def box27034_15_gram161 : Tree 12 := .split 2 0xb4964260 0 11 (47472660474338) box27034_15_gram162 box27034_15_gram169
private theorem box27034_15_gram161_checked : box27034_15_gram161.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram160_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram161_run box27034_15_gram161_left_eq box27034_15_gram161_right_eq box27034_15_gram162_checked box27034_15_gram169_checked

private theorem box27034_15_gram176_run : box27034_15_gram160_right.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram160_right :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram160_right

private def box27034_15_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram160_right 0 0 0 11 (47472660474338) false).map Grid.toRows)
private def box27034_15_gram176_left : Option (Grid 12) := box27034_15_gram176_leftRows.map Grid.ofRows
private theorem box27034_15_gram176_left_eq : splitChild? row27034Orientation.signs box27034_15_gram160_right 0 0 0 11 (47472660474338) false = box27034_15_gram176_left := by decide +kernel

private def box27034_15_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram160_right 0 0 0 11 (47472660474338) true).map Grid.toRows)
private def box27034_15_gram176_right : Option (Grid 12) := box27034_15_gram176_rightRows.map Grid.ofRows
private theorem box27034_15_gram176_right_eq : splitChild? row27034Orientation.signs box27034_15_gram160_right 0 0 0 11 (47472660474338) true = box27034_15_gram176_right := by decide +kernel

private def box27034_15_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram176_left.bind (run row27034Orientation.signs 24 0x6350504165b054b0504154b0504154b0504154b0504154b0504154b0504154b0504154b0504154b050b161b0b140b460))).map Grid.toRows)
private def box27034_15_gram177_run0 : Option (Grid 12) := box27034_15_gram177_run0Rows.map Grid.ofRows
private theorem box27034_15_gram177_run0_eq : (box27034_15_gram176_left.bind (run row27034Orientation.signs 24 0x6350504165b054b0504154b0504154b0504154b0504154b0504154b0504154b0504154b0504154b050b161b0b140b460)) = box27034_15_gram177_run0 := by decide +kernel

private theorem box27034_15_gram177_run : box27034_15_gram176_left.bind (run row27034Orientation.signs 24 0x6350504165b054b0504154b0504154b0504154b0504154b0504154b0504154b0504154b0504154b050b161b0b140b460) = box27034_15_gram177_run0 :=
  box27034_15_gram177_run0_eq

private def box27034_15_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram177_run0 0 0 0 6 (97309804089540) false).map Grid.toRows)
private def box27034_15_gram177_left : Option (Grid 12) := box27034_15_gram177_leftRows.map Grid.ofRows
private theorem box27034_15_gram177_left_eq : splitChild? row27034Orientation.signs box27034_15_gram177_run0 0 0 0 6 (97309804089540) false = box27034_15_gram177_left := by decide +kernel

private def box27034_15_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram177_run0 0 0 0 6 (97309804089540) true).map Grid.toRows)
private def box27034_15_gram177_right : Option (Grid 12) := box27034_15_gram177_rightRows.map Grid.ofRows
private theorem box27034_15_gram177_right_eq : splitChild? row27034Orientation.signs box27034_15_gram177_run0 0 0 0 6 (97309804089540) true = box27034_15_gram177_right := by decide +kernel

private def box27034_15_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram177_left.bind (run row27034Orientation.signs 11 0x429692b3b96332b0b340936442b0b460b26063406310))).map Grid.toRows)
private def box27034_15_gram178_run0 : Option (Grid 12) := box27034_15_gram178_run0Rows.map Grid.ofRows
private theorem box27034_15_gram178_run0_eq : (box27034_15_gram177_left.bind (run row27034Orientation.signs 11 0x429692b3b96332b0b340936442b0b460b26063406310)) = box27034_15_gram178_run0 := by decide +kernel

private theorem box27034_15_gram178_run : box27034_15_gram177_left.bind (run row27034Orientation.signs 11 0x429692b3b96332b0b340936442b0b460b26063406310) = box27034_15_gram178_run0 :=
  box27034_15_gram178_run0_eq

def box27034_15_gram178 : Tree 12 := .close 11 0x429692b3b96332b0b340936442b0b460b26063406310
private theorem box27034_15_gram178_checked : box27034_15_gram178.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram177_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram178_run (by decide +kernel)

private def box27034_15_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram177_right.bind (run row27034Orientation.signs 10 0x6420429692b3b963b3403240936442b0b2606340))).map Grid.toRows)
private def box27034_15_gram179_run0 : Option (Grid 12) := box27034_15_gram179_run0Rows.map Grid.ofRows
private theorem box27034_15_gram179_run0_eq : (box27034_15_gram177_right.bind (run row27034Orientation.signs 10 0x6420429692b3b963b3403240936442b0b2606340)) = box27034_15_gram179_run0 := by decide +kernel

private theorem box27034_15_gram179_run : box27034_15_gram177_right.bind (run row27034Orientation.signs 10 0x6420429692b3b963b3403240936442b0b2606340) = box27034_15_gram179_run0 :=
  box27034_15_gram179_run0_eq

def box27034_15_gram179 : Tree 12 := .close 10 0x6420429692b3b963b3403240936442b0b2606340
private theorem box27034_15_gram179_checked : box27034_15_gram179.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram177_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram179_run (by decide +kernel)

def box27034_15_gram177 : Tree 12 := .split 24 0x6350504165b054b0504154b0504154b0504154b0504154b0504154b0504154b0504154b0504154b050b161b0b140b460 0 6 (97309804089540) box27034_15_gram178 box27034_15_gram179
private theorem box27034_15_gram177_checked : box27034_15_gram177.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram176_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram177_run box27034_15_gram177_left_eq box27034_15_gram177_right_eq box27034_15_gram178_checked box27034_15_gram179_checked

private def box27034_15_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram176_right.bind (run row27034Orientation.signs 10 0x936463406350504165b054b050b1b340b140b460))).map Grid.toRows)
private def box27034_15_gram180_run0 : Option (Grid 12) := box27034_15_gram180_run0Rows.map Grid.ofRows
private theorem box27034_15_gram180_run0_eq : (box27034_15_gram176_right.bind (run row27034Orientation.signs 10 0x936463406350504165b054b050b1b340b140b460)) = box27034_15_gram180_run0 := by decide +kernel

private theorem box27034_15_gram180_run : box27034_15_gram176_right.bind (run row27034Orientation.signs 10 0x936463406350504165b054b050b1b340b140b460) = box27034_15_gram180_run0 :=
  box27034_15_gram180_run0_eq

private def box27034_15_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram180_run0 0 0 0 6 (97309804089540) false).map Grid.toRows)
private def box27034_15_gram180_left : Option (Grid 12) := box27034_15_gram180_leftRows.map Grid.ofRows
private theorem box27034_15_gram180_left_eq : splitChild? row27034Orientation.signs box27034_15_gram180_run0 0 0 0 6 (97309804089540) false = box27034_15_gram180_left := by decide +kernel

private def box27034_15_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram180_run0 0 0 0 6 (97309804089540) true).map Grid.toRows)
private def box27034_15_gram180_right : Option (Grid 12) := box27034_15_gram180_rightRows.map Grid.ofRows
private theorem box27034_15_gram180_right_eq : splitChild? row27034Orientation.signs box27034_15_gram180_run0 0 0 0 6 (97309804089540) true = box27034_15_gram180_right := by decide +kernel

private def box27034_15_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram180_left.bind (run row27034Orientation.signs 8 0x6420429692b3b96342b032b0b2606340))).map Grid.toRows)
private def box27034_15_gram181_run0 : Option (Grid 12) := box27034_15_gram181_run0Rows.map Grid.ofRows
private theorem box27034_15_gram181_run0_eq : (box27034_15_gram180_left.bind (run row27034Orientation.signs 8 0x6420429692b3b96342b032b0b2606340)) = box27034_15_gram181_run0 := by decide +kernel

private theorem box27034_15_gram181_run : box27034_15_gram180_left.bind (run row27034Orientation.signs 8 0x6420429692b3b96342b032b0b2606340) = box27034_15_gram181_run0 :=
  box27034_15_gram181_run0_eq

def box27034_15_gram181 : Tree 12 := .close 8 0x6420429692b3b96342b032b0b2606340
private theorem box27034_15_gram181_checked : box27034_15_gram181.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram180_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram181_run (by decide +kernel)

private def box27034_15_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram180_right.bind (run row27034Orientation.signs 8 0x429692b3b96342b032b0b460b2606340))).map Grid.toRows)
private def box27034_15_gram182_run0 : Option (Grid 12) := box27034_15_gram182_run0Rows.map Grid.ofRows
private theorem box27034_15_gram182_run0_eq : (box27034_15_gram180_right.bind (run row27034Orientation.signs 8 0x429692b3b96342b032b0b460b2606340)) = box27034_15_gram182_run0 := by decide +kernel

private theorem box27034_15_gram182_run : box27034_15_gram180_right.bind (run row27034Orientation.signs 8 0x429692b3b96342b032b0b460b2606340) = box27034_15_gram182_run0 :=
  box27034_15_gram182_run0_eq

def box27034_15_gram182 : Tree 12 := .close 8 0x429692b3b96342b032b0b460b2606340
private theorem box27034_15_gram182_checked : box27034_15_gram182.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram180_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram182_run (by decide +kernel)

def box27034_15_gram180 : Tree 12 := .split 10 0x936463406350504165b054b050b1b340b140b460 0 6 (97309804089540) box27034_15_gram181 box27034_15_gram182
private theorem box27034_15_gram180_checked : box27034_15_gram180.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram176_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram180_run box27034_15_gram180_left_eq box27034_15_gram180_right_eq box27034_15_gram181_checked box27034_15_gram182_checked

def box27034_15_gram176 : Tree 12 := .split 0 0x0 0 11 (47472660474338) box27034_15_gram177 box27034_15_gram180
private theorem box27034_15_gram176_checked : box27034_15_gram176.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram160_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram176_run box27034_15_gram176_left_eq box27034_15_gram176_right_eq box27034_15_gram177_checked box27034_15_gram180_checked

def box27034_15_gram160 : Tree 12 := .split 0 0x0 4 6 (-164743236225480) box27034_15_gram161 box27034_15_gram176
private theorem box27034_15_gram160_checked : box27034_15_gram160.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram156_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram160_run box27034_15_gram160_left_eq box27034_15_gram160_right_eq box27034_15_gram161_checked box27034_15_gram176_checked

def box27034_15_gram156 : Tree 12 := .split 1 0xb410 0 6 (74831993377561) box27034_15_gram157 box27034_15_gram160
private theorem box27034_15_gram156_checked : box27034_15_gram156.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram155_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram156_run box27034_15_gram156_left_eq box27034_15_gram156_right_eq box27034_15_gram157_checked box27034_15_gram160_checked

private theorem box27034_15_gram183_run : box27034_15_gram155_right.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram155_right :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram155_right

private def box27034_15_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram155_right 0 0 0 6 (74831993377561) false).map Grid.toRows)
private def box27034_15_gram183_left : Option (Grid 12) := box27034_15_gram183_leftRows.map Grid.ofRows
private theorem box27034_15_gram183_left_eq : splitChild? row27034Orientation.signs box27034_15_gram155_right 0 0 0 6 (74831993377561) false = box27034_15_gram183_left := by decide +kernel

private def box27034_15_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram155_right 0 0 0 6 (74831993377561) true).map Grid.toRows)
private def box27034_15_gram183_right : Option (Grid 12) := box27034_15_gram183_rightRows.map Grid.ofRows
private theorem box27034_15_gram183_right_eq : splitChild? row27034Orientation.signs box27034_15_gram155_right 0 0 0 6 (74831993377561) true = box27034_15_gram183_right := by decide +kernel

private theorem box27034_15_gram184_run : box27034_15_gram183_left.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram183_left :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram183_left

private def box27034_15_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram183_left 0 0 4 6 (-164743236225480) false).map Grid.toRows)
private def box27034_15_gram184_left : Option (Grid 12) := box27034_15_gram184_leftRows.map Grid.ofRows
private theorem box27034_15_gram184_left_eq : splitChild? row27034Orientation.signs box27034_15_gram183_left 0 0 4 6 (-164743236225480) false = box27034_15_gram184_left := by decide +kernel

private def box27034_15_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram183_left 0 0 4 6 (-164743236225480) true).map Grid.toRows)
private def box27034_15_gram184_right : Option (Grid 12) := box27034_15_gram184_rightRows.map Grid.ofRows
private theorem box27034_15_gram184_right_eq : splitChild? row27034Orientation.signs box27034_15_gram183_left 0 0 4 6 (-164743236225480) true = box27034_15_gram184_right := by decide +kernel

private def box27034_15_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram184_left.bind (run row27034Orientation.signs 5 0x90439364b49663946340))).map Grid.toRows)
private def box27034_15_gram185_run0 : Option (Grid 12) := box27034_15_gram185_run0Rows.map Grid.ofRows
private theorem box27034_15_gram185_run0_eq : (box27034_15_gram184_left.bind (run row27034Orientation.signs 5 0x90439364b49663946340)) = box27034_15_gram185_run0 := by decide +kernel

private theorem box27034_15_gram185_run : box27034_15_gram184_left.bind (run row27034Orientation.signs 5 0x90439364b49663946340) = box27034_15_gram185_run0 :=
  box27034_15_gram185_run0_eq

private def box27034_15_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram185_run0 0 0 0 11 (93823002524366) false).map Grid.toRows)
private def box27034_15_gram185_left : Option (Grid 12) := box27034_15_gram185_leftRows.map Grid.ofRows
private theorem box27034_15_gram185_left_eq : splitChild? row27034Orientation.signs box27034_15_gram185_run0 0 0 0 11 (93823002524366) false = box27034_15_gram185_left := by decide +kernel

private def box27034_15_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram185_run0 0 0 0 11 (93823002524366) true).map Grid.toRows)
private def box27034_15_gram185_right : Option (Grid 12) := box27034_15_gram185_rightRows.map Grid.ofRows
private theorem box27034_15_gram185_right_eq : splitChild? row27034Orientation.signs box27034_15_gram185_run0 0 0 0 11 (93823002524366) true = box27034_15_gram185_right := by decide +kernel

private def box27034_15_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram185_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_15_gram186_run0 : Option (Grid 12) := box27034_15_gram186_run0Rows.map Grid.ofRows
private theorem box27034_15_gram186_run0_eq : (box27034_15_gram185_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_15_gram186_run0 := by decide +kernel

private theorem box27034_15_gram186_run : box27034_15_gram185_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_15_gram186_run0 :=
  box27034_15_gram186_run0_eq

private def box27034_15_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram186_run0 0 0 0 6 (52354182665581) false).map Grid.toRows)
private def box27034_15_gram186_left : Option (Grid 12) := box27034_15_gram186_leftRows.map Grid.ofRows
private theorem box27034_15_gram186_left_eq : splitChild? row27034Orientation.signs box27034_15_gram186_run0 0 0 0 6 (52354182665581) false = box27034_15_gram186_left := by decide +kernel

private def box27034_15_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram186_run0 0 0 0 6 (52354182665581) true).map Grid.toRows)
private def box27034_15_gram186_right : Option (Grid 12) := box27034_15_gram186_rightRows.map Grid.ofRows
private theorem box27034_15_gram186_right_eq : splitChild? row27034Orientation.signs box27034_15_gram186_run0 0 0 0 6 (52354182665581) true = box27034_15_gram186_right := by decide +kernel

private def box27034_15_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram186_left.bind (run row27034Orientation.signs 3 0xb49664b0b460))).map Grid.toRows)
private def box27034_15_gram187_run0 : Option (Grid 12) := box27034_15_gram187_run0Rows.map Grid.ofRows
private theorem box27034_15_gram187_run0_eq : (box27034_15_gram186_left.bind (run row27034Orientation.signs 3 0xb49664b0b460)) = box27034_15_gram187_run0 := by decide +kernel

private theorem box27034_15_gram187_run : box27034_15_gram186_left.bind (run row27034Orientation.signs 3 0xb49664b0b460) = box27034_15_gram187_run0 :=
  box27034_15_gram187_run0_eq

def box27034_15_gram187 : Tree 12 := .close 3 0xb49664b0b460
private theorem box27034_15_gram187_checked : box27034_15_gram187.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram186_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram187_run (by decide +kernel)

private def box27034_15_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram186_right.bind (run row27034Orientation.signs 9 0xb96464b0b94064b990b6b496b96464b0b460))).map Grid.toRows)
private def box27034_15_gram188_run0 : Option (Grid 12) := box27034_15_gram188_run0Rows.map Grid.ofRows
private theorem box27034_15_gram188_run0_eq : (box27034_15_gram186_right.bind (run row27034Orientation.signs 9 0xb96464b0b94064b990b6b496b96464b0b460)) = box27034_15_gram188_run0 := by decide +kernel

private theorem box27034_15_gram188_run : box27034_15_gram186_right.bind (run row27034Orientation.signs 9 0xb96464b0b94064b990b6b496b96464b0b460) = box27034_15_gram188_run0 :=
  box27034_15_gram188_run0_eq

def box27034_15_gram188 : Tree 12 := .close 9 0xb96464b0b94064b990b6b496b96464b0b460
private theorem box27034_15_gram188_checked : box27034_15_gram188.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram186_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram188_run (by decide +kernel)

def box27034_15_gram186 : Tree 12 := .split 1 0xb410 0 6 (52354182665581) box27034_15_gram187 box27034_15_gram188
private theorem box27034_15_gram186_checked : box27034_15_gram186.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram185_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram186_run box27034_15_gram186_left_eq box27034_15_gram186_right_eq box27034_15_gram187_checked box27034_15_gram188_checked

private def box27034_15_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram185_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_15_gram189_run0 : Option (Grid 12) := box27034_15_gram189_run0Rows.map Grid.ofRows
private theorem box27034_15_gram189_run0_eq : (box27034_15_gram185_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_15_gram189_run0 := by decide +kernel

private theorem box27034_15_gram189_run : box27034_15_gram185_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_15_gram189_run0 :=
  box27034_15_gram189_run0_eq

private def box27034_15_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram189_run0 0 0 0 6 (52354182665581) false).map Grid.toRows)
private def box27034_15_gram189_left : Option (Grid 12) := box27034_15_gram189_leftRows.map Grid.ofRows
private theorem box27034_15_gram189_left_eq : splitChild? row27034Orientation.signs box27034_15_gram189_run0 0 0 0 6 (52354182665581) false = box27034_15_gram189_left := by decide +kernel

private def box27034_15_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram189_run0 0 0 0 6 (52354182665581) true).map Grid.toRows)
private def box27034_15_gram189_right : Option (Grid 12) := box27034_15_gram189_rightRows.map Grid.ofRows
private theorem box27034_15_gram189_right_eq : splitChild? row27034Orientation.signs box27034_15_gram189_run0 0 0 0 6 (52354182665581) true = box27034_15_gram189_right := by decide +kernel

private theorem box27034_15_gram190_run : box27034_15_gram189_left.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram189_left :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram189_left

private def box27034_15_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram189_left 0 0 4 6 (-187221046937460) false).map Grid.toRows)
private def box27034_15_gram190_left : Option (Grid 12) := box27034_15_gram190_leftRows.map Grid.ofRows
private theorem box27034_15_gram190_left_eq : splitChild? row27034Orientation.signs box27034_15_gram189_left 0 0 4 6 (-187221046937460) false = box27034_15_gram190_left := by decide +kernel

private def box27034_15_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram189_left 0 0 4 6 (-187221046937460) true).map Grid.toRows)
private def box27034_15_gram190_right : Option (Grid 12) := box27034_15_gram190_rightRows.map Grid.ofRows
private theorem box27034_15_gram190_right_eq : splitChild? row27034Orientation.signs box27034_15_gram189_left 0 0 4 6 (-187221046937460) true = box27034_15_gram190_right := by decide +kernel

private def box27034_15_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram190_left.bind (run row27034Orientation.signs 3 0x64b0b460b496))).map Grid.toRows)
private def box27034_15_gram191_run0 : Option (Grid 12) := box27034_15_gram191_run0Rows.map Grid.ofRows
private theorem box27034_15_gram191_run0_eq : (box27034_15_gram190_left.bind (run row27034Orientation.signs 3 0x64b0b460b496)) = box27034_15_gram191_run0 := by decide +kernel

private theorem box27034_15_gram191_run : box27034_15_gram190_left.bind (run row27034Orientation.signs 3 0x64b0b460b496) = box27034_15_gram191_run0 :=
  box27034_15_gram191_run0_eq

def box27034_15_gram191 : Tree 12 := .close 3 0x64b0b460b496
private theorem box27034_15_gram191_checked : box27034_15_gram191.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram190_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram191_run (by decide +kernel)

private def box27034_15_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram190_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_15_gram192_run0 : Option (Grid 12) := box27034_15_gram192_run0Rows.map Grid.ofRows
private theorem box27034_15_gram192_run0_eq : (box27034_15_gram190_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_15_gram192_run0 := by decide +kernel

private theorem box27034_15_gram192_run : box27034_15_gram190_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_15_gram192_run0 :=
  box27034_15_gram192_run0_eq

def box27034_15_gram192 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_15_gram192_checked : box27034_15_gram192.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram190_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram192_run (by decide +kernel)

def box27034_15_gram190 : Tree 12 := .split 0 0x0 4 6 (-187221046937460) box27034_15_gram191 box27034_15_gram192
private theorem box27034_15_gram190_checked : box27034_15_gram190.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram189_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram190_run box27034_15_gram190_left_eq box27034_15_gram190_right_eq box27034_15_gram191_checked box27034_15_gram192_checked

private theorem box27034_15_gram193_run : box27034_15_gram189_right.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram189_right :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram189_right

private def box27034_15_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram189_right 0 0 4 6 (-187221046937460) false).map Grid.toRows)
private def box27034_15_gram193_left : Option (Grid 12) := box27034_15_gram193_leftRows.map Grid.ofRows
private theorem box27034_15_gram193_left_eq : splitChild? row27034Orientation.signs box27034_15_gram189_right 0 0 4 6 (-187221046937460) false = box27034_15_gram193_left := by decide +kernel

private def box27034_15_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram189_right 0 0 4 6 (-187221046937460) true).map Grid.toRows)
private def box27034_15_gram193_right : Option (Grid 12) := box27034_15_gram193_rightRows.map Grid.ofRows
private theorem box27034_15_gram193_right_eq : splitChild? row27034Orientation.signs box27034_15_gram189_right 0 0 4 6 (-187221046937460) true = box27034_15_gram193_right := by decide +kernel

private def box27034_15_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram193_left.bind (run row27034Orientation.signs 3 0xb041b460b496))).map Grid.toRows)
private def box27034_15_gram194_run0 : Option (Grid 12) := box27034_15_gram194_run0Rows.map Grid.ofRows
private theorem box27034_15_gram194_run0_eq : (box27034_15_gram193_left.bind (run row27034Orientation.signs 3 0xb041b460b496)) = box27034_15_gram194_run0 := by decide +kernel

private theorem box27034_15_gram194_run : box27034_15_gram193_left.bind (run row27034Orientation.signs 3 0xb041b460b496) = box27034_15_gram194_run0 :=
  box27034_15_gram194_run0_eq

def box27034_15_gram194 : Tree 12 := .close 3 0xb041b460b496
private theorem box27034_15_gram194_checked : box27034_15_gram194.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram193_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram194_run (by decide +kernel)

private def box27034_15_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram193_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_15_gram195_run0 : Option (Grid 12) := box27034_15_gram195_run0Rows.map Grid.ofRows
private theorem box27034_15_gram195_run0_eq : (box27034_15_gram193_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_15_gram195_run0 := by decide +kernel

private theorem box27034_15_gram195_run : box27034_15_gram193_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_15_gram195_run0 :=
  box27034_15_gram195_run0_eq

def box27034_15_gram195 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_15_gram195_checked : box27034_15_gram195.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram193_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram195_run (by decide +kernel)

def box27034_15_gram193 : Tree 12 := .split 0 0x0 4 6 (-187221046937460) box27034_15_gram194 box27034_15_gram195
private theorem box27034_15_gram193_checked : box27034_15_gram193.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram189_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram193_run box27034_15_gram193_left_eq box27034_15_gram193_right_eq box27034_15_gram194_checked box27034_15_gram195_checked

def box27034_15_gram189 : Tree 12 := .split 1 0xb410 0 6 (52354182665581) box27034_15_gram190 box27034_15_gram193
private theorem box27034_15_gram189_checked : box27034_15_gram189.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram185_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram189_run box27034_15_gram189_left_eq box27034_15_gram189_right_eq box27034_15_gram190_checked box27034_15_gram193_checked

def box27034_15_gram185 : Tree 12 := .split 5 0x90439364b49663946340 0 11 (93823002524366) box27034_15_gram186 box27034_15_gram189
private theorem box27034_15_gram185_checked : box27034_15_gram185.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram184_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram185_run box27034_15_gram185_left_eq box27034_15_gram185_right_eq box27034_15_gram186_checked box27034_15_gram189_checked

private theorem box27034_15_gram196_run : box27034_15_gram184_right.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram184_right :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram184_right

private def box27034_15_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram184_right 0 0 0 11 (93823002524366) false).map Grid.toRows)
private def box27034_15_gram196_left : Option (Grid 12) := box27034_15_gram196_leftRows.map Grid.ofRows
private theorem box27034_15_gram196_left_eq : splitChild? row27034Orientation.signs box27034_15_gram184_right 0 0 0 11 (93823002524366) false = box27034_15_gram196_left := by decide +kernel

private def box27034_15_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram184_right 0 0 0 11 (93823002524366) true).map Grid.toRows)
private def box27034_15_gram196_right : Option (Grid 12) := box27034_15_gram196_rightRows.map Grid.ofRows
private theorem box27034_15_gram196_right_eq : splitChild? row27034Orientation.signs box27034_15_gram184_right 0 0 0 11 (93823002524366) true = box27034_15_gram196_right := by decide +kernel

private def box27034_15_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram196_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_15_gram197_run0 : Option (Grid 12) := box27034_15_gram197_run0Rows.map Grid.ofRows
private theorem box27034_15_gram197_run0_eq : (box27034_15_gram196_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_15_gram197_run0 := by decide +kernel

private theorem box27034_15_gram197_run : box27034_15_gram196_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_15_gram197_run0 :=
  box27034_15_gram197_run0_eq

private def box27034_15_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram197_run0 0 0 0 6 (52354182665581) false).map Grid.toRows)
private def box27034_15_gram197_left : Option (Grid 12) := box27034_15_gram197_leftRows.map Grid.ofRows
private theorem box27034_15_gram197_left_eq : splitChild? row27034Orientation.signs box27034_15_gram197_run0 0 0 0 6 (52354182665581) false = box27034_15_gram197_left := by decide +kernel

private def box27034_15_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram197_run0 0 0 0 6 (52354182665581) true).map Grid.toRows)
private def box27034_15_gram197_right : Option (Grid 12) := box27034_15_gram197_rightRows.map Grid.ofRows
private theorem box27034_15_gram197_right_eq : splitChild? row27034Orientation.signs box27034_15_gram197_run0 0 0 0 6 (52354182665581) true = box27034_15_gram197_right := by decide +kernel

private def box27034_15_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram197_left.bind (run row27034Orientation.signs 3 0xb49664b0b460))).map Grid.toRows)
private def box27034_15_gram198_run0 : Option (Grid 12) := box27034_15_gram198_run0Rows.map Grid.ofRows
private theorem box27034_15_gram198_run0_eq : (box27034_15_gram197_left.bind (run row27034Orientation.signs 3 0xb49664b0b460)) = box27034_15_gram198_run0 := by decide +kernel

private theorem box27034_15_gram198_run : box27034_15_gram197_left.bind (run row27034Orientation.signs 3 0xb49664b0b460) = box27034_15_gram198_run0 :=
  box27034_15_gram198_run0_eq

def box27034_15_gram198 : Tree 12 := .close 3 0xb49664b0b460
private theorem box27034_15_gram198_checked : box27034_15_gram198.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram197_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram198_run (by decide +kernel)

private def box27034_15_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram197_right.bind (run row27034Orientation.signs 4 0x40b6b49664b0b460))).map Grid.toRows)
private def box27034_15_gram199_run0 : Option (Grid 12) := box27034_15_gram199_run0Rows.map Grid.ofRows
private theorem box27034_15_gram199_run0_eq : (box27034_15_gram197_right.bind (run row27034Orientation.signs 4 0x40b6b49664b0b460)) = box27034_15_gram199_run0 := by decide +kernel

private theorem box27034_15_gram199_run : box27034_15_gram197_right.bind (run row27034Orientation.signs 4 0x40b6b49664b0b460) = box27034_15_gram199_run0 :=
  box27034_15_gram199_run0_eq

def box27034_15_gram199 : Tree 12 := .close 4 0x40b6b49664b0b460
private theorem box27034_15_gram199_checked : box27034_15_gram199.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram197_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram199_run (by decide +kernel)

def box27034_15_gram197 : Tree 12 := .split 1 0xb410 0 6 (52354182665581) box27034_15_gram198 box27034_15_gram199
private theorem box27034_15_gram197_checked : box27034_15_gram197.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram196_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram197_run box27034_15_gram197_left_eq box27034_15_gram197_right_eq box27034_15_gram198_checked box27034_15_gram199_checked

private def box27034_15_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram196_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_15_gram200_run0 : Option (Grid 12) := box27034_15_gram200_run0Rows.map Grid.ofRows
private theorem box27034_15_gram200_run0_eq : (box27034_15_gram196_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_15_gram200_run0 := by decide +kernel

private theorem box27034_15_gram200_run : box27034_15_gram196_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_15_gram200_run0 :=
  box27034_15_gram200_run0_eq

private def box27034_15_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram200_run0 0 0 0 6 (52354182665581) false).map Grid.toRows)
private def box27034_15_gram200_left : Option (Grid 12) := box27034_15_gram200_leftRows.map Grid.ofRows
private theorem box27034_15_gram200_left_eq : splitChild? row27034Orientation.signs box27034_15_gram200_run0 0 0 0 6 (52354182665581) false = box27034_15_gram200_left := by decide +kernel

private def box27034_15_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram200_run0 0 0 0 6 (52354182665581) true).map Grid.toRows)
private def box27034_15_gram200_right : Option (Grid 12) := box27034_15_gram200_rightRows.map Grid.ofRows
private theorem box27034_15_gram200_right_eq : splitChild? row27034Orientation.signs box27034_15_gram200_run0 0 0 0 6 (52354182665581) true = box27034_15_gram200_right := by decide +kernel

private theorem box27034_15_gram201_run : box27034_15_gram200_left.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram200_left :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram200_left

private def box27034_15_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram200_left 0 0 4 6 (-142265425513501) false).map Grid.toRows)
private def box27034_15_gram201_left : Option (Grid 12) := box27034_15_gram201_leftRows.map Grid.ofRows
private theorem box27034_15_gram201_left_eq : splitChild? row27034Orientation.signs box27034_15_gram200_left 0 0 4 6 (-142265425513501) false = box27034_15_gram201_left := by decide +kernel

private def box27034_15_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram200_left 0 0 4 6 (-142265425513501) true).map Grid.toRows)
private def box27034_15_gram201_right : Option (Grid 12) := box27034_15_gram201_rightRows.map Grid.ofRows
private theorem box27034_15_gram201_right_eq : splitChild? row27034Orientation.signs box27034_15_gram200_left 0 0 4 6 (-142265425513501) true = box27034_15_gram201_right := by decide +kernel

private def box27034_15_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram201_left.bind (run row27034Orientation.signs 3 0x64b0b460b496))).map Grid.toRows)
private def box27034_15_gram202_run0 : Option (Grid 12) := box27034_15_gram202_run0Rows.map Grid.ofRows
private theorem box27034_15_gram202_run0_eq : (box27034_15_gram201_left.bind (run row27034Orientation.signs 3 0x64b0b460b496)) = box27034_15_gram202_run0 := by decide +kernel

private theorem box27034_15_gram202_run : box27034_15_gram201_left.bind (run row27034Orientation.signs 3 0x64b0b460b496) = box27034_15_gram202_run0 :=
  box27034_15_gram202_run0_eq

def box27034_15_gram202 : Tree 12 := .close 3 0x64b0b460b496
private theorem box27034_15_gram202_checked : box27034_15_gram202.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram201_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram202_run (by decide +kernel)

private def box27034_15_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram201_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_15_gram203_run0 : Option (Grid 12) := box27034_15_gram203_run0Rows.map Grid.ofRows
private theorem box27034_15_gram203_run0_eq : (box27034_15_gram201_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_15_gram203_run0 := by decide +kernel

private theorem box27034_15_gram203_run : box27034_15_gram201_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_15_gram203_run0 :=
  box27034_15_gram203_run0_eq

def box27034_15_gram203 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_15_gram203_checked : box27034_15_gram203.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram201_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram203_run (by decide +kernel)

def box27034_15_gram201 : Tree 12 := .split 0 0x0 4 6 (-142265425513501) box27034_15_gram202 box27034_15_gram203
private theorem box27034_15_gram201_checked : box27034_15_gram201.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram200_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram201_run box27034_15_gram201_left_eq box27034_15_gram201_right_eq box27034_15_gram202_checked box27034_15_gram203_checked

private theorem box27034_15_gram204_run : box27034_15_gram200_right.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram200_right :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram200_right

private def box27034_15_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram200_right 0 0 4 6 (-142265425513501) false).map Grid.toRows)
private def box27034_15_gram204_left : Option (Grid 12) := box27034_15_gram204_leftRows.map Grid.ofRows
private theorem box27034_15_gram204_left_eq : splitChild? row27034Orientation.signs box27034_15_gram200_right 0 0 4 6 (-142265425513501) false = box27034_15_gram204_left := by decide +kernel

private def box27034_15_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram200_right 0 0 4 6 (-142265425513501) true).map Grid.toRows)
private def box27034_15_gram204_right : Option (Grid 12) := box27034_15_gram204_rightRows.map Grid.ofRows
private theorem box27034_15_gram204_right_eq : splitChild? row27034Orientation.signs box27034_15_gram200_right 0 0 4 6 (-142265425513501) true = box27034_15_gram204_right := by decide +kernel

private def box27034_15_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram204_left.bind (run row27034Orientation.signs 3 0x64b0b460b496))).map Grid.toRows)
private def box27034_15_gram205_run0 : Option (Grid 12) := box27034_15_gram205_run0Rows.map Grid.ofRows
private theorem box27034_15_gram205_run0_eq : (box27034_15_gram204_left.bind (run row27034Orientation.signs 3 0x64b0b460b496)) = box27034_15_gram205_run0 := by decide +kernel

private theorem box27034_15_gram205_run : box27034_15_gram204_left.bind (run row27034Orientation.signs 3 0x64b0b460b496) = box27034_15_gram205_run0 :=
  box27034_15_gram205_run0_eq

def box27034_15_gram205 : Tree 12 := .close 3 0x64b0b460b496
private theorem box27034_15_gram205_checked : box27034_15_gram205.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram204_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram205_run (by decide +kernel)

private def box27034_15_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram204_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_15_gram206_run0 : Option (Grid 12) := box27034_15_gram206_run0Rows.map Grid.ofRows
private theorem box27034_15_gram206_run0_eq : (box27034_15_gram204_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_15_gram206_run0 := by decide +kernel

private theorem box27034_15_gram206_run : box27034_15_gram204_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_15_gram206_run0 :=
  box27034_15_gram206_run0_eq

def box27034_15_gram206 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_15_gram206_checked : box27034_15_gram206.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram204_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram206_run (by decide +kernel)

def box27034_15_gram204 : Tree 12 := .split 0 0x0 4 6 (-142265425513501) box27034_15_gram205 box27034_15_gram206
private theorem box27034_15_gram204_checked : box27034_15_gram204.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram200_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram204_run box27034_15_gram204_left_eq box27034_15_gram204_right_eq box27034_15_gram205_checked box27034_15_gram206_checked

def box27034_15_gram200 : Tree 12 := .split 1 0xb410 0 6 (52354182665581) box27034_15_gram201 box27034_15_gram204
private theorem box27034_15_gram200_checked : box27034_15_gram200.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram196_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram200_run box27034_15_gram200_left_eq box27034_15_gram200_right_eq box27034_15_gram201_checked box27034_15_gram204_checked

def box27034_15_gram196 : Tree 12 := .split 0 0x0 0 11 (93823002524366) box27034_15_gram197 box27034_15_gram200
private theorem box27034_15_gram196_checked : box27034_15_gram196.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram184_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram196_run box27034_15_gram196_left_eq box27034_15_gram196_right_eq box27034_15_gram197_checked box27034_15_gram200_checked

def box27034_15_gram184 : Tree 12 := .split 0 0x0 4 6 (-164743236225480) box27034_15_gram185 box27034_15_gram196
private theorem box27034_15_gram184_checked : box27034_15_gram184.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram183_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram184_run box27034_15_gram184_left_eq box27034_15_gram184_right_eq box27034_15_gram185_checked box27034_15_gram196_checked

private theorem box27034_15_gram207_run : box27034_15_gram183_right.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram183_right :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram183_right

private def box27034_15_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram183_right 0 0 4 6 (-164743236225480) false).map Grid.toRows)
private def box27034_15_gram207_left : Option (Grid 12) := box27034_15_gram207_leftRows.map Grid.ofRows
private theorem box27034_15_gram207_left_eq : splitChild? row27034Orientation.signs box27034_15_gram183_right 0 0 4 6 (-164743236225480) false = box27034_15_gram207_left := by decide +kernel

private def box27034_15_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram183_right 0 0 4 6 (-164743236225480) true).map Grid.toRows)
private def box27034_15_gram207_right : Option (Grid 12) := box27034_15_gram207_rightRows.map Grid.ofRows
private theorem box27034_15_gram207_right_eq : splitChild? row27034Orientation.signs box27034_15_gram183_right 0 0 4 6 (-164743236225480) true = box27034_15_gram207_right := by decide +kernel

private def box27034_15_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram207_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_15_gram208_run0 : Option (Grid 12) := box27034_15_gram208_run0Rows.map Grid.ofRows
private theorem box27034_15_gram208_run0_eq : (box27034_15_gram207_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_15_gram208_run0 := by decide +kernel

private theorem box27034_15_gram208_run : box27034_15_gram207_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_15_gram208_run0 :=
  box27034_15_gram208_run0_eq

private def box27034_15_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram208_run0 0 0 0 11 (93823002524366) false).map Grid.toRows)
private def box27034_15_gram208_left : Option (Grid 12) := box27034_15_gram208_leftRows.map Grid.ofRows
private theorem box27034_15_gram208_left_eq : splitChild? row27034Orientation.signs box27034_15_gram208_run0 0 0 0 11 (93823002524366) false = box27034_15_gram208_left := by decide +kernel

private def box27034_15_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram208_run0 0 0 0 11 (93823002524366) true).map Grid.toRows)
private def box27034_15_gram208_right : Option (Grid 12) := box27034_15_gram208_rightRows.map Grid.ofRows
private theorem box27034_15_gram208_right_eq : splitChild? row27034Orientation.signs box27034_15_gram208_run0 0 0 0 11 (93823002524366) true = box27034_15_gram208_right := by decide +kernel

private def box27034_15_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram208_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_15_gram209_run0 : Option (Grid 12) := box27034_15_gram209_run0Rows.map Grid.ofRows
private theorem box27034_15_gram209_run0_eq : (box27034_15_gram208_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_15_gram209_run0 := by decide +kernel

private theorem box27034_15_gram209_run : box27034_15_gram208_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_15_gram209_run0 :=
  box27034_15_gram209_run0_eq

private def box27034_15_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram209_run0 0 0 0 6 (97309804089540) false).map Grid.toRows)
private def box27034_15_gram209_left : Option (Grid 12) := box27034_15_gram209_leftRows.map Grid.ofRows
private theorem box27034_15_gram209_left_eq : splitChild? row27034Orientation.signs box27034_15_gram209_run0 0 0 0 6 (97309804089540) false = box27034_15_gram209_left := by decide +kernel

private def box27034_15_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram209_run0 0 0 0 6 (97309804089540) true).map Grid.toRows)
private def box27034_15_gram209_right : Option (Grid 12) := box27034_15_gram209_rightRows.map Grid.ofRows
private theorem box27034_15_gram209_right_eq : splitChild? row27034Orientation.signs box27034_15_gram209_run0 0 0 0 6 (97309804089540) true = box27034_15_gram209_right := by decide +kernel

private def box27034_15_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram209_left.bind (run row27034Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box27034_15_gram210_run0 : Option (Grid 12) := box27034_15_gram210_run0Rows.map Grid.ofRows
private theorem box27034_15_gram210_run0_eq : (box27034_15_gram209_left.bind (run row27034Orientation.signs 1 0x90b6)) = box27034_15_gram210_run0 := by decide +kernel

private theorem box27034_15_gram210_run : box27034_15_gram209_left.bind (run row27034Orientation.signs 1 0x90b6) = box27034_15_gram210_run0 :=
  box27034_15_gram210_run0_eq

private def box27034_15_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram210_run0 0 0 4 6 (-187221046937460) false).map Grid.toRows)
private def box27034_15_gram210_left : Option (Grid 12) := box27034_15_gram210_leftRows.map Grid.ofRows
private theorem box27034_15_gram210_left_eq : splitChild? row27034Orientation.signs box27034_15_gram210_run0 0 0 4 6 (-187221046937460) false = box27034_15_gram210_left := by decide +kernel

private def box27034_15_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram210_run0 0 0 4 6 (-187221046937460) true).map Grid.toRows)
private def box27034_15_gram210_right : Option (Grid 12) := box27034_15_gram210_rightRows.map Grid.ofRows
private theorem box27034_15_gram210_right_eq : splitChild? row27034Orientation.signs box27034_15_gram210_run0 0 0 4 6 (-187221046937460) true = box27034_15_gram210_right := by decide +kernel

private def box27034_15_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram210_left.bind (run row27034Orientation.signs 6 0xb964b94090b6b496b964b460))).map Grid.toRows)
private def box27034_15_gram211_run0 : Option (Grid 12) := box27034_15_gram211_run0Rows.map Grid.ofRows
private theorem box27034_15_gram211_run0_eq : (box27034_15_gram210_left.bind (run row27034Orientation.signs 6 0xb964b94090b6b496b964b460)) = box27034_15_gram211_run0 := by decide +kernel

private theorem box27034_15_gram211_run : box27034_15_gram210_left.bind (run row27034Orientation.signs 6 0xb964b94090b6b496b964b460) = box27034_15_gram211_run0 :=
  box27034_15_gram211_run0_eq

def box27034_15_gram211 : Tree 12 := .close 6 0xb964b94090b6b496b964b460
private theorem box27034_15_gram211_checked : box27034_15_gram211.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram210_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram211_run (by decide +kernel)

private def box27034_15_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram210_right.bind (run row27034Orientation.signs 4 0xb094b964b064b460))).map Grid.toRows)
private def box27034_15_gram212_run0 : Option (Grid 12) := box27034_15_gram212_run0Rows.map Grid.ofRows
private theorem box27034_15_gram212_run0_eq : (box27034_15_gram210_right.bind (run row27034Orientation.signs 4 0xb094b964b064b460)) = box27034_15_gram212_run0 := by decide +kernel

private theorem box27034_15_gram212_run : box27034_15_gram210_right.bind (run row27034Orientation.signs 4 0xb094b964b064b460) = box27034_15_gram212_run0 :=
  box27034_15_gram212_run0_eq

def box27034_15_gram212 : Tree 12 := .close 4 0xb094b964b064b460
private theorem box27034_15_gram212_checked : box27034_15_gram212.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram210_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram212_run (by decide +kernel)

def box27034_15_gram210 : Tree 12 := .split 1 0x90b6 4 6 (-187221046937460) box27034_15_gram211 box27034_15_gram212
private theorem box27034_15_gram210_checked : box27034_15_gram210.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram209_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram210_run box27034_15_gram210_left_eq box27034_15_gram210_right_eq box27034_15_gram211_checked box27034_15_gram212_checked

private def box27034_15_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram209_right.bind (run row27034Orientation.signs 2 0x90b6b260))).map Grid.toRows)
private def box27034_15_gram213_run0 : Option (Grid 12) := box27034_15_gram213_run0Rows.map Grid.ofRows
private theorem box27034_15_gram213_run0_eq : (box27034_15_gram209_right.bind (run row27034Orientation.signs 2 0x90b6b260)) = box27034_15_gram213_run0 := by decide +kernel

private theorem box27034_15_gram213_run : box27034_15_gram209_right.bind (run row27034Orientation.signs 2 0x90b6b260) = box27034_15_gram213_run0 :=
  box27034_15_gram213_run0_eq

private def box27034_15_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram213_run0 0 0 4 6 (-187221046937460) false).map Grid.toRows)
private def box27034_15_gram213_left : Option (Grid 12) := box27034_15_gram213_leftRows.map Grid.ofRows
private theorem box27034_15_gram213_left_eq : splitChild? row27034Orientation.signs box27034_15_gram213_run0 0 0 4 6 (-187221046937460) false = box27034_15_gram213_left := by decide +kernel

private def box27034_15_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram213_run0 0 0 4 6 (-187221046937460) true).map Grid.toRows)
private def box27034_15_gram213_right : Option (Grid 12) := box27034_15_gram213_rightRows.map Grid.ofRows
private theorem box27034_15_gram213_right_eq : splitChild? row27034Orientation.signs box27034_15_gram213_run0 0 0 4 6 (-187221046937460) true = box27034_15_gram213_right := by decide +kernel

private def box27034_15_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram213_left.bind (run row27034Orientation.signs 16 0x9041914091309062903192b090b4b96390639143b3109364b140b49663946340))).map Grid.toRows)
private def box27034_15_gram214_run0 : Option (Grid 12) := box27034_15_gram214_run0Rows.map Grid.ofRows
private theorem box27034_15_gram214_run0_eq : (box27034_15_gram213_left.bind (run row27034Orientation.signs 16 0x9041914091309062903192b090b4b96390639143b3109364b140b49663946340)) = box27034_15_gram214_run0 := by decide +kernel

private theorem box27034_15_gram214_run : box27034_15_gram213_left.bind (run row27034Orientation.signs 16 0x9041914091309062903192b090b4b96390639143b3109364b140b49663946340) = box27034_15_gram214_run0 :=
  box27034_15_gram214_run0_eq

def box27034_15_gram214 : Tree 12 := .close 16 0x9041914091309062903192b090b4b96390639143b3109364b140b49663946340
private theorem box27034_15_gram214_checked : box27034_15_gram214.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram213_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram214_run (by decide +kernel)

private def box27034_15_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram213_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460))).map Grid.toRows)
private def box27034_15_gram215_run0 : Option (Grid 12) := box27034_15_gram215_run0Rows.map Grid.ofRows
private theorem box27034_15_gram215_run0_eq : (box27034_15_gram213_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460)) = box27034_15_gram215_run0 := by decide +kernel

private theorem box27034_15_gram215_run : box27034_15_gram213_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460) = box27034_15_gram215_run0 :=
  box27034_15_gram215_run0_eq

def box27034_15_gram215 : Tree 12 := .close 6 0x209692b490b4b96442b0b460
private theorem box27034_15_gram215_checked : box27034_15_gram215.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram213_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram215_run (by decide +kernel)

def box27034_15_gram213 : Tree 12 := .split 2 0x90b6b260 4 6 (-187221046937460) box27034_15_gram214 box27034_15_gram215
private theorem box27034_15_gram213_checked : box27034_15_gram213.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram209_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram213_run box27034_15_gram213_left_eq box27034_15_gram213_right_eq box27034_15_gram214_checked box27034_15_gram215_checked

def box27034_15_gram209 : Tree 12 := .split 1 0xb410 0 6 (97309804089540) box27034_15_gram210 box27034_15_gram213
private theorem box27034_15_gram209_checked : box27034_15_gram209.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram208_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram209_run box27034_15_gram209_left_eq box27034_15_gram209_right_eq box27034_15_gram210_checked box27034_15_gram213_checked

private def box27034_15_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram208_right.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_15_gram216_run0 : Option (Grid 12) := box27034_15_gram216_run0Rows.map Grid.ofRows
private theorem box27034_15_gram216_run0_eq : (box27034_15_gram208_right.bind (run row27034Orientation.signs 1 0xb310)) = box27034_15_gram216_run0 := by decide +kernel

private theorem box27034_15_gram216_run : box27034_15_gram208_right.bind (run row27034Orientation.signs 1 0xb310) = box27034_15_gram216_run0 :=
  box27034_15_gram216_run0_eq

private def box27034_15_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram216_run0 0 0 0 6 (97309804089540) false).map Grid.toRows)
private def box27034_15_gram216_left : Option (Grid 12) := box27034_15_gram216_leftRows.map Grid.ofRows
private theorem box27034_15_gram216_left_eq : splitChild? row27034Orientation.signs box27034_15_gram216_run0 0 0 0 6 (97309804089540) false = box27034_15_gram216_left := by decide +kernel

private def box27034_15_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram216_run0 0 0 0 6 (97309804089540) true).map Grid.toRows)
private def box27034_15_gram216_right : Option (Grid 12) := box27034_15_gram216_rightRows.map Grid.ofRows
private theorem box27034_15_gram216_right_eq : splitChild? row27034Orientation.signs box27034_15_gram216_run0 0 0 0 6 (97309804089540) true = box27034_15_gram216_right := by decide +kernel

private theorem box27034_15_gram217_run : box27034_15_gram216_left.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram216_left :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram216_left

private def box27034_15_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram216_left 0 0 4 6 (-187221046937460) false).map Grid.toRows)
private def box27034_15_gram217_left : Option (Grid 12) := box27034_15_gram217_leftRows.map Grid.ofRows
private theorem box27034_15_gram217_left_eq : splitChild? row27034Orientation.signs box27034_15_gram216_left 0 0 4 6 (-187221046937460) false = box27034_15_gram217_left := by decide +kernel

private def box27034_15_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram216_left 0 0 4 6 (-187221046937460) true).map Grid.toRows)
private def box27034_15_gram217_right : Option (Grid 12) := box27034_15_gram217_rightRows.map Grid.ofRows
private theorem box27034_15_gram217_right_eq : splitChild? row27034Orientation.signs box27034_15_gram216_left 0 0 4 6 (-187221046937460) true = box27034_15_gram217_right := by decide +kernel

private def box27034_15_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram217_left.bind (run row27034Orientation.signs 10 0x60949064903190b6b96391439043936463946340))).map Grid.toRows)
private def box27034_15_gram218_run0 : Option (Grid 12) := box27034_15_gram218_run0Rows.map Grid.ofRows
private theorem box27034_15_gram218_run0_eq : (box27034_15_gram217_left.bind (run row27034Orientation.signs 10 0x60949064903190b6b96391439043936463946340)) = box27034_15_gram218_run0 := by decide +kernel

private theorem box27034_15_gram218_run : box27034_15_gram217_left.bind (run row27034Orientation.signs 10 0x60949064903190b6b96391439043936463946340) = box27034_15_gram218_run0 :=
  box27034_15_gram218_run0_eq

def box27034_15_gram218 : Tree 12 := .close 10 0x60949064903190b6b96391439043936463946340
private theorem box27034_15_gram218_checked : box27034_15_gram218.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram217_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram218_run (by decide +kernel)

private def box27034_15_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram217_right.bind (run row27034Orientation.signs 4 0xb460b064b4636340))).map Grid.toRows)
private def box27034_15_gram219_run0 : Option (Grid 12) := box27034_15_gram219_run0Rows.map Grid.ofRows
private theorem box27034_15_gram219_run0_eq : (box27034_15_gram217_right.bind (run row27034Orientation.signs 4 0xb460b064b4636340)) = box27034_15_gram219_run0 := by decide +kernel

private theorem box27034_15_gram219_run : box27034_15_gram217_right.bind (run row27034Orientation.signs 4 0xb460b064b4636340) = box27034_15_gram219_run0 :=
  box27034_15_gram219_run0_eq

def box27034_15_gram219 : Tree 12 := .close 4 0xb460b064b4636340
private theorem box27034_15_gram219_checked : box27034_15_gram219.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram217_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram219_run (by decide +kernel)

def box27034_15_gram217 : Tree 12 := .split 0 0x0 4 6 (-187221046937460) box27034_15_gram218 box27034_15_gram219
private theorem box27034_15_gram217_checked : box27034_15_gram217.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram216_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram217_run box27034_15_gram217_left_eq box27034_15_gram217_right_eq box27034_15_gram218_checked box27034_15_gram219_checked

private def box27034_15_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram216_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_15_gram220_run0 : Option (Grid 12) := box27034_15_gram220_run0Rows.map Grid.ofRows
private theorem box27034_15_gram220_run0_eq : (box27034_15_gram216_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_15_gram220_run0 := by decide +kernel

private theorem box27034_15_gram220_run : box27034_15_gram216_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_15_gram220_run0 :=
  box27034_15_gram220_run0_eq

private def box27034_15_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram220_run0 0 0 4 6 (-187221046937460) false).map Grid.toRows)
private def box27034_15_gram220_left : Option (Grid 12) := box27034_15_gram220_leftRows.map Grid.ofRows
private theorem box27034_15_gram220_left_eq : splitChild? row27034Orientation.signs box27034_15_gram220_run0 0 0 4 6 (-187221046937460) false = box27034_15_gram220_left := by decide +kernel

private def box27034_15_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram220_run0 0 0 4 6 (-187221046937460) true).map Grid.toRows)
private def box27034_15_gram220_right : Option (Grid 12) := box27034_15_gram220_rightRows.map Grid.ofRows
private theorem box27034_15_gram220_right_eq : splitChild? row27034Orientation.signs box27034_15_gram220_run0 0 0 4 6 (-187221046937460) true = box27034_15_gram220_right := by decide +kernel

private def box27034_15_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram220_left.bind (run row27034Orientation.signs 18 0x90419140913090629231903191b090b6b963906391433210936421b0b140b49663946340))).map Grid.toRows)
private def box27034_15_gram221_run0 : Option (Grid 12) := box27034_15_gram221_run0Rows.map Grid.ofRows
private theorem box27034_15_gram221_run0_eq : (box27034_15_gram220_left.bind (run row27034Orientation.signs 18 0x90419140913090629231903191b090b6b963906391433210936421b0b140b49663946340)) = box27034_15_gram221_run0 := by decide +kernel

private theorem box27034_15_gram221_run : box27034_15_gram220_left.bind (run row27034Orientation.signs 18 0x90419140913090629231903191b090b6b963906391433210936421b0b140b49663946340) = box27034_15_gram221_run0 :=
  box27034_15_gram221_run0_eq

def box27034_15_gram221 : Tree 12 := .close 18 0x90419140913090629231903191b090b6b963906391433210936421b0b140b49663946340
private theorem box27034_15_gram221_checked : box27034_15_gram221.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram220_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram221_run (by decide +kernel)

private def box27034_15_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram220_right.bind (run row27034Orientation.signs 9 0x209692b490b4b96442b0b46090b6b4636340))).map Grid.toRows)
private def box27034_15_gram222_run0 : Option (Grid 12) := box27034_15_gram222_run0Rows.map Grid.ofRows
private theorem box27034_15_gram222_run0_eq : (box27034_15_gram220_right.bind (run row27034Orientation.signs 9 0x209692b490b4b96442b0b46090b6b4636340)) = box27034_15_gram222_run0 := by decide +kernel

private theorem box27034_15_gram222_run : box27034_15_gram220_right.bind (run row27034Orientation.signs 9 0x209692b490b4b96442b0b46090b6b4636340) = box27034_15_gram222_run0 :=
  box27034_15_gram222_run0_eq

def box27034_15_gram222 : Tree 12 := .close 9 0x209692b490b4b96442b0b46090b6b4636340
private theorem box27034_15_gram222_checked : box27034_15_gram222.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram220_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram222_run (by decide +kernel)

def box27034_15_gram220 : Tree 12 := .split 1 0xb260 4 6 (-187221046937460) box27034_15_gram221 box27034_15_gram222
private theorem box27034_15_gram220_checked : box27034_15_gram220.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram216_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram220_run box27034_15_gram220_left_eq box27034_15_gram220_right_eq box27034_15_gram221_checked box27034_15_gram222_checked

def box27034_15_gram216 : Tree 12 := .split 1 0xb310 0 6 (97309804089540) box27034_15_gram217 box27034_15_gram220
private theorem box27034_15_gram216_checked : box27034_15_gram216.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram208_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram216_run box27034_15_gram216_left_eq box27034_15_gram216_right_eq box27034_15_gram217_checked box27034_15_gram220_checked

def box27034_15_gram208 : Tree 12 := .split 2 0xb4966394 0 11 (93823002524366) box27034_15_gram209 box27034_15_gram216
private theorem box27034_15_gram208_checked : box27034_15_gram208.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram207_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram208_run box27034_15_gram208_left_eq box27034_15_gram208_right_eq box27034_15_gram209_checked box27034_15_gram216_checked

private theorem box27034_15_gram223_run : box27034_15_gram207_right.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram207_right :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram207_right

private def box27034_15_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram207_right 0 0 0 11 (93823002524366) false).map Grid.toRows)
private def box27034_15_gram223_left : Option (Grid 12) := box27034_15_gram223_leftRows.map Grid.ofRows
private theorem box27034_15_gram223_left_eq : splitChild? row27034Orientation.signs box27034_15_gram207_right 0 0 0 11 (93823002524366) false = box27034_15_gram223_left := by decide +kernel

private def box27034_15_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram207_right 0 0 0 11 (93823002524366) true).map Grid.toRows)
private def box27034_15_gram223_right : Option (Grid 12) := box27034_15_gram223_rightRows.map Grid.ofRows
private theorem box27034_15_gram223_right_eq : splitChild? row27034Orientation.signs box27034_15_gram207_right 0 0 0 11 (93823002524366) true = box27034_15_gram223_right := by decide +kernel

private def box27034_15_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram223_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_15_gram224_run0 : Option (Grid 12) := box27034_15_gram224_run0Rows.map Grid.ofRows
private theorem box27034_15_gram224_run0_eq : (box27034_15_gram223_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_15_gram224_run0 := by decide +kernel

private theorem box27034_15_gram224_run : box27034_15_gram223_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_15_gram224_run0 :=
  box27034_15_gram224_run0_eq

private def box27034_15_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram224_run0 0 0 0 6 (97309804089540) false).map Grid.toRows)
private def box27034_15_gram224_left : Option (Grid 12) := box27034_15_gram224_leftRows.map Grid.ofRows
private theorem box27034_15_gram224_left_eq : splitChild? row27034Orientation.signs box27034_15_gram224_run0 0 0 0 6 (97309804089540) false = box27034_15_gram224_left := by decide +kernel

private def box27034_15_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram224_run0 0 0 0 6 (97309804089540) true).map Grid.toRows)
private def box27034_15_gram224_right : Option (Grid 12) := box27034_15_gram224_rightRows.map Grid.ofRows
private theorem box27034_15_gram224_right_eq : splitChild? row27034Orientation.signs box27034_15_gram224_run0 0 0 0 6 (97309804089540) true = box27034_15_gram224_right := by decide +kernel

private def box27034_15_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram224_left.bind (run row27034Orientation.signs 12 0x30949364906464b0634064b990b6b49663b4b96464b0b460))).map Grid.toRows)
private def box27034_15_gram225_run0 : Option (Grid 12) := box27034_15_gram225_run0Rows.map Grid.ofRows
private theorem box27034_15_gram225_run0_eq : (box27034_15_gram224_left.bind (run row27034Orientation.signs 12 0x30949364906464b0634064b990b6b49663b4b96464b0b460)) = box27034_15_gram225_run0 := by decide +kernel

private theorem box27034_15_gram225_run : box27034_15_gram224_left.bind (run row27034Orientation.signs 12 0x30949364906464b0634064b990b6b49663b4b96464b0b460) = box27034_15_gram225_run0 :=
  box27034_15_gram225_run0_eq

def box27034_15_gram225 : Tree 12 := .close 12 0x30949364906464b0634064b990b6b49663b4b96464b0b460
private theorem box27034_15_gram225_checked : box27034_15_gram225.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram224_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram225_run (by decide +kernel)

private def box27034_15_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram224_right.bind (run row27034Orientation.signs 12 0x429692b3b9636340936463b0b340324063b442b0b460b260))).map Grid.toRows)
private def box27034_15_gram226_run0 : Option (Grid 12) := box27034_15_gram226_run0Rows.map Grid.ofRows
private theorem box27034_15_gram226_run0_eq : (box27034_15_gram224_right.bind (run row27034Orientation.signs 12 0x429692b3b9636340936463b0b340324063b442b0b460b260)) = box27034_15_gram226_run0 := by decide +kernel

private theorem box27034_15_gram226_run : box27034_15_gram224_right.bind (run row27034Orientation.signs 12 0x429692b3b9636340936463b0b340324063b442b0b460b260) = box27034_15_gram226_run0 :=
  box27034_15_gram226_run0_eq

def box27034_15_gram226 : Tree 12 := .close 12 0x429692b3b9636340936463b0b340324063b442b0b460b260
private theorem box27034_15_gram226_checked : box27034_15_gram226.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram224_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram226_run (by decide +kernel)

def box27034_15_gram224 : Tree 12 := .split 1 0xb410 0 6 (97309804089540) box27034_15_gram225 box27034_15_gram226
private theorem box27034_15_gram224_checked : box27034_15_gram224.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram223_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram224_run box27034_15_gram224_left_eq box27034_15_gram224_right_eq box27034_15_gram225_checked box27034_15_gram226_checked

private def box27034_15_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram223_right.bind (run row27034Orientation.signs 3 0xb430b410b310))).map Grid.toRows)
private def box27034_15_gram227_run0 : Option (Grid 12) := box27034_15_gram227_run0Rows.map Grid.ofRows
private theorem box27034_15_gram227_run0_eq : (box27034_15_gram223_right.bind (run row27034Orientation.signs 3 0xb430b410b310)) = box27034_15_gram227_run0 := by decide +kernel

private theorem box27034_15_gram227_run : box27034_15_gram223_right.bind (run row27034Orientation.signs 3 0xb430b410b310) = box27034_15_gram227_run0 :=
  box27034_15_gram227_run0_eq

private def box27034_15_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram227_run0 0 0 0 6 (97309804089540) false).map Grid.toRows)
private def box27034_15_gram227_left : Option (Grid 12) := box27034_15_gram227_leftRows.map Grid.ofRows
private theorem box27034_15_gram227_left_eq : splitChild? row27034Orientation.signs box27034_15_gram227_run0 0 0 0 6 (97309804089540) false = box27034_15_gram227_left := by decide +kernel

private def box27034_15_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram227_run0 0 0 0 6 (97309804089540) true).map Grid.toRows)
private def box27034_15_gram227_right : Option (Grid 12) := box27034_15_gram227_rightRows.map Grid.ofRows
private theorem box27034_15_gram227_right_eq : splitChild? row27034Orientation.signs box27034_15_gram227_run0 0 0 0 6 (97309804089540) true = box27034_15_gram227_right := by decide +kernel

private theorem box27034_15_gram228_run : box27034_15_gram227_left.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram227_left :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram227_left

private def box27034_15_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram227_left 0 0 4 6 (-142265425513501) false).map Grid.toRows)
private def box27034_15_gram228_left : Option (Grid 12) := box27034_15_gram228_leftRows.map Grid.ofRows
private theorem box27034_15_gram228_left_eq : splitChild? row27034Orientation.signs box27034_15_gram227_left 0 0 4 6 (-142265425513501) false = box27034_15_gram228_left := by decide +kernel

private def box27034_15_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram227_left 0 0 4 6 (-142265425513501) true).map Grid.toRows)
private def box27034_15_gram228_right : Option (Grid 12) := box27034_15_gram228_rightRows.map Grid.ofRows
private theorem box27034_15_gram228_right_eq : splitChild? row27034Orientation.signs box27034_15_gram227_left 0 0 4 6 (-142265425513501) true = box27034_15_gram228_right := by decide +kernel

private def box27034_15_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram228_left.bind (run row27034Orientation.signs 5 0xb064b4636340b4966394))).map Grid.toRows)
private def box27034_15_gram229_run0 : Option (Grid 12) := box27034_15_gram229_run0Rows.map Grid.ofRows
private theorem box27034_15_gram229_run0_eq : (box27034_15_gram228_left.bind (run row27034Orientation.signs 5 0xb064b4636340b4966394)) = box27034_15_gram229_run0 := by decide +kernel

private theorem box27034_15_gram229_run : box27034_15_gram228_left.bind (run row27034Orientation.signs 5 0xb064b4636340b4966394) = box27034_15_gram229_run0 :=
  box27034_15_gram229_run0_eq

def box27034_15_gram229 : Tree 12 := .close 5 0xb064b4636340b4966394
private theorem box27034_15_gram229_checked : box27034_15_gram229.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram228_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram229_run (by decide +kernel)

private def box27034_15_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram228_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_15_gram230_run0 : Option (Grid 12) := box27034_15_gram230_run0Rows.map Grid.ofRows
private theorem box27034_15_gram230_run0_eq : (box27034_15_gram228_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_15_gram230_run0 := by decide +kernel

private theorem box27034_15_gram230_run : box27034_15_gram228_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_15_gram230_run0 :=
  box27034_15_gram230_run0_eq

def box27034_15_gram230 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_15_gram230_checked : box27034_15_gram230.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram228_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram230_run (by decide +kernel)

def box27034_15_gram228 : Tree 12 := .split 0 0x0 4 6 (-142265425513501) box27034_15_gram229 box27034_15_gram230
private theorem box27034_15_gram228_checked : box27034_15_gram228.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram227_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram228_run box27034_15_gram228_left_eq box27034_15_gram228_right_eq box27034_15_gram229_checked box27034_15_gram230_checked

private def box27034_15_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram227_right.bind (run row27034Orientation.signs 3 0x631061406120))).map Grid.toRows)
private def box27034_15_gram231_run0 : Option (Grid 12) := box27034_15_gram231_run0Rows.map Grid.ofRows
private theorem box27034_15_gram231_run0_eq : (box27034_15_gram227_right.bind (run row27034Orientation.signs 3 0x631061406120)) = box27034_15_gram231_run0 := by decide +kernel

private theorem box27034_15_gram231_run : box27034_15_gram227_right.bind (run row27034Orientation.signs 3 0x631061406120) = box27034_15_gram231_run0 :=
  box27034_15_gram231_run0_eq

private def box27034_15_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram231_run0 0 0 4 6 (-142265425513501) false).map Grid.toRows)
private def box27034_15_gram231_left : Option (Grid 12) := box27034_15_gram231_leftRows.map Grid.ofRows
private theorem box27034_15_gram231_left_eq : splitChild? row27034Orientation.signs box27034_15_gram231_run0 0 0 4 6 (-142265425513501) false = box27034_15_gram231_left := by decide +kernel

private def box27034_15_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram231_run0 0 0 4 6 (-142265425513501) true).map Grid.toRows)
private def box27034_15_gram231_right : Option (Grid 12) := box27034_15_gram231_rightRows.map Grid.ofRows
private theorem box27034_15_gram231_right_eq : splitChild? row27034Orientation.signs box27034_15_gram231_run0 0 0 4 6 (-142265425513501) true = box27034_15_gram231_right := by decide +kernel

private def box27034_15_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram231_left.bind (run row27034Orientation.signs 9 0x60949064906390b6b96493646340b4966394))).map Grid.toRows)
private def box27034_15_gram232_run0 : Option (Grid 12) := box27034_15_gram232_run0Rows.map Grid.ofRows
private theorem box27034_15_gram232_run0_eq : (box27034_15_gram231_left.bind (run row27034Orientation.signs 9 0x60949064906390b6b96493646340b4966394)) = box27034_15_gram232_run0 := by decide +kernel

private theorem box27034_15_gram232_run : box27034_15_gram231_left.bind (run row27034Orientation.signs 9 0x60949064906390b6b96493646340b4966394) = box27034_15_gram232_run0 :=
  box27034_15_gram232_run0_eq

def box27034_15_gram232 : Tree 12 := .close 9 0x60949064906390b6b96493646340b4966394
private theorem box27034_15_gram232_checked : box27034_15_gram232.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram231_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram232_run (by decide +kernel)

private def box27034_15_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram231_right.bind (run row27034Orientation.signs 17 0x906490539543904350b164b054b0b460b1606140b13090b6b9649364b46361436340))).map Grid.toRows)
private def box27034_15_gram233_run0 : Option (Grid 12) := box27034_15_gram233_run0Rows.map Grid.ofRows
private theorem box27034_15_gram233_run0_eq : (box27034_15_gram231_right.bind (run row27034Orientation.signs 17 0x906490539543904350b164b054b0b460b1606140b13090b6b9649364b46361436340)) = box27034_15_gram233_run0 := by decide +kernel

private theorem box27034_15_gram233_run : box27034_15_gram231_right.bind (run row27034Orientation.signs 17 0x906490539543904350b164b054b0b460b1606140b13090b6b9649364b46361436340) = box27034_15_gram233_run0 :=
  box27034_15_gram233_run0_eq

def box27034_15_gram233 : Tree 12 := .close 17 0x906490539543904350b164b054b0b460b1606140b13090b6b9649364b46361436340
private theorem box27034_15_gram233_checked : box27034_15_gram233.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram231_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram233_run (by decide +kernel)

def box27034_15_gram231 : Tree 12 := .split 3 0x631061406120 4 6 (-142265425513501) box27034_15_gram232 box27034_15_gram233
private theorem box27034_15_gram231_checked : box27034_15_gram231.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram227_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram231_run box27034_15_gram231_left_eq box27034_15_gram231_right_eq box27034_15_gram232_checked box27034_15_gram233_checked

def box27034_15_gram227 : Tree 12 := .split 3 0xb430b410b310 0 6 (97309804089540) box27034_15_gram228 box27034_15_gram231
private theorem box27034_15_gram227_checked : box27034_15_gram227.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram223_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram227_run box27034_15_gram227_left_eq box27034_15_gram227_right_eq box27034_15_gram228_checked box27034_15_gram231_checked

def box27034_15_gram223 : Tree 12 := .split 0 0x0 0 11 (93823002524366) box27034_15_gram224 box27034_15_gram227
private theorem box27034_15_gram223_checked : box27034_15_gram223.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram207_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram223_run box27034_15_gram223_left_eq box27034_15_gram223_right_eq box27034_15_gram224_checked box27034_15_gram227_checked

def box27034_15_gram207 : Tree 12 := .split 0 0x0 4 6 (-164743236225480) box27034_15_gram208 box27034_15_gram223
private theorem box27034_15_gram207_checked : box27034_15_gram207.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram183_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram207_run box27034_15_gram207_left_eq box27034_15_gram207_right_eq box27034_15_gram208_checked box27034_15_gram223_checked

def box27034_15_gram183 : Tree 12 := .split 0 0x0 0 6 (74831993377561) box27034_15_gram184 box27034_15_gram207
private theorem box27034_15_gram183_checked : box27034_15_gram183.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram155_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram183_run box27034_15_gram183_left_eq box27034_15_gram183_right_eq box27034_15_gram184_checked box27034_15_gram207_checked

def box27034_15_gram155 : Tree 12 := .split 1 0xb496 0 11 (70647831499352) box27034_15_gram156 box27034_15_gram183
private theorem box27034_15_gram155_checked : box27034_15_gram155.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram154_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram155_run box27034_15_gram155_left_eq box27034_15_gram155_right_eq box27034_15_gram156_checked box27034_15_gram183_checked

private theorem box27034_15_gram234_run : box27034_15_gram154_right.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram154_right :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram154_right

private def box27034_15_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram154_right 0 0 0 11 (70647831499352) false).map Grid.toRows)
private def box27034_15_gram234_left : Option (Grid 12) := box27034_15_gram234_leftRows.map Grid.ofRows
private theorem box27034_15_gram234_left_eq : splitChild? row27034Orientation.signs box27034_15_gram154_right 0 0 0 11 (70647831499352) false = box27034_15_gram234_left := by decide +kernel

private def box27034_15_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram154_right 0 0 0 11 (70647831499352) true).map Grid.toRows)
private def box27034_15_gram234_right : Option (Grid 12) := box27034_15_gram234_rightRows.map Grid.ofRows
private theorem box27034_15_gram234_right_eq : splitChild? row27034Orientation.signs box27034_15_gram154_right 0 0 0 11 (70647831499352) true = box27034_15_gram234_right := by decide +kernel

private def box27034_15_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram234_left.bind (run row27034Orientation.signs 4 0xb430b130b410b310))).map Grid.toRows)
private def box27034_15_gram235_run0 : Option (Grid 12) := box27034_15_gram235_run0Rows.map Grid.ofRows
private theorem box27034_15_gram235_run0_eq : (box27034_15_gram234_left.bind (run row27034Orientation.signs 4 0xb430b130b410b310)) = box27034_15_gram235_run0 := by decide +kernel

private theorem box27034_15_gram235_run : box27034_15_gram234_left.bind (run row27034Orientation.signs 4 0xb430b130b410b310) = box27034_15_gram235_run0 :=
  box27034_15_gram235_run0_eq

private def box27034_15_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram235_run0 0 0 4 6 (-74831993377562) false).map Grid.toRows)
private def box27034_15_gram235_left : Option (Grid 12) := box27034_15_gram235_leftRows.map Grid.ofRows
private theorem box27034_15_gram235_left_eq : splitChild? row27034Orientation.signs box27034_15_gram235_run0 0 0 4 6 (-74831993377562) false = box27034_15_gram235_left := by decide +kernel

private def box27034_15_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram235_run0 0 0 4 6 (-74831993377562) true).map Grid.toRows)
private def box27034_15_gram235_right : Option (Grid 12) := box27034_15_gram235_rightRows.map Grid.ofRows
private theorem box27034_15_gram235_right_eq : splitChild? row27034Orientation.signs box27034_15_gram235_run0 0 0 4 6 (-74831993377562) true = box27034_15_gram235_right := by decide +kernel

private def box27034_15_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram235_left.bind (run row27034Orientation.signs 1 0xb496))).map Grid.toRows)
private def box27034_15_gram236_run0 : Option (Grid 12) := box27034_15_gram236_run0Rows.map Grid.ofRows
private theorem box27034_15_gram236_run0_eq : (box27034_15_gram235_left.bind (run row27034Orientation.signs 1 0xb496)) = box27034_15_gram236_run0 := by decide +kernel

private theorem box27034_15_gram236_run : box27034_15_gram235_left.bind (run row27034Orientation.signs 1 0xb496) = box27034_15_gram236_run0 :=
  box27034_15_gram236_run0_eq

private def box27034_15_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram236_run0 0 0 0 6 (74831993377561) false).map Grid.toRows)
private def box27034_15_gram236_left : Option (Grid 12) := box27034_15_gram236_leftRows.map Grid.ofRows
private theorem box27034_15_gram236_left_eq : splitChild? row27034Orientation.signs box27034_15_gram236_run0 0 0 0 6 (74831993377561) false = box27034_15_gram236_left := by decide +kernel

private def box27034_15_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram236_run0 0 0 0 6 (74831993377561) true).map Grid.toRows)
private def box27034_15_gram236_right : Option (Grid 12) := box27034_15_gram236_rightRows.map Grid.ofRows
private theorem box27034_15_gram236_right_eq : splitChild? row27034Orientation.signs box27034_15_gram236_run0 0 0 0 6 (74831993377561) true = box27034_15_gram236_right := by decide +kernel

private def box27034_15_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram236_left.bind (run row27034Orientation.signs 16 0xb06550b4b064b054504165b054b0b460b4506540b054504154b050b1b140b460))).map Grid.toRows)
private def box27034_15_gram237_run0 : Option (Grid 12) := box27034_15_gram237_run0Rows.map Grid.ofRows
private theorem box27034_15_gram237_run0_eq : (box27034_15_gram236_left.bind (run row27034Orientation.signs 16 0xb06550b4b064b054504165b054b0b460b4506540b054504154b050b1b140b460)) = box27034_15_gram237_run0 := by decide +kernel

private theorem box27034_15_gram237_run : box27034_15_gram236_left.bind (run row27034Orientation.signs 16 0xb06550b4b064b054504165b054b0b460b4506540b054504154b050b1b140b460) = box27034_15_gram237_run0 :=
  box27034_15_gram237_run0_eq

def box27034_15_gram237 : Tree 12 := .close 16 0xb06550b4b064b054504165b054b0b460b4506540b054504154b050b1b140b460
private theorem box27034_15_gram237_checked : box27034_15_gram237.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram236_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram237_run (by decide +kernel)

private theorem box27034_15_gram238_run : box27034_15_gram236_right.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram236_right :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram236_right

private def box27034_15_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram236_right 0 0 0 11 (47472660474338) false).map Grid.toRows)
private def box27034_15_gram238_left : Option (Grid 12) := box27034_15_gram238_leftRows.map Grid.ofRows
private theorem box27034_15_gram238_left_eq : splitChild? row27034Orientation.signs box27034_15_gram236_right 0 0 0 11 (47472660474338) false = box27034_15_gram238_left := by decide +kernel

private def box27034_15_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram236_right 0 0 0 11 (47472660474338) true).map Grid.toRows)
private def box27034_15_gram238_right : Option (Grid 12) := box27034_15_gram238_rightRows.map Grid.ofRows
private theorem box27034_15_gram238_right_eq : splitChild? row27034Orientation.signs box27034_15_gram236_right 0 0 0 11 (47472660474338) true = box27034_15_gram238_right := by decide +kernel

private def box27034_15_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram238_left.bind (run row27034Orientation.signs 22 0xb062b240429692b3b963b450b3509364504154b0b45063405410631050b132b061b0b340b140b460b260b130))).map Grid.toRows)
private def box27034_15_gram239_run0 : Option (Grid 12) := box27034_15_gram239_run0Rows.map Grid.ofRows
private theorem box27034_15_gram239_run0_eq : (box27034_15_gram238_left.bind (run row27034Orientation.signs 22 0xb062b240429692b3b963b450b3509364504154b0b45063405410631050b132b061b0b340b140b460b260b130)) = box27034_15_gram239_run0 := by decide +kernel

private theorem box27034_15_gram239_run : box27034_15_gram238_left.bind (run row27034Orientation.signs 22 0xb062b240429692b3b963b450b3509364504154b0b45063405410631050b132b061b0b340b140b460b260b130) = box27034_15_gram239_run0 :=
  box27034_15_gram239_run0_eq

def box27034_15_gram239 : Tree 12 := .close 22 0xb062b240429692b3b963b450b3509364504154b0b45063405410631050b132b061b0b340b140b460b260b130
private theorem box27034_15_gram239_checked : box27034_15_gram239.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram238_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram239_run (by decide +kernel)

private def box27034_15_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram238_right.bind (run row27034Orientation.signs 13 0x6420429692b3936432b0b340634063b4b96442b0b460b260b410))).map Grid.toRows)
private def box27034_15_gram240_run0 : Option (Grid 12) := box27034_15_gram240_run0Rows.map Grid.ofRows
private theorem box27034_15_gram240_run0_eq : (box27034_15_gram238_right.bind (run row27034Orientation.signs 13 0x6420429692b3936432b0b340634063b4b96442b0b460b260b410)) = box27034_15_gram240_run0 := by decide +kernel

private theorem box27034_15_gram240_run : box27034_15_gram238_right.bind (run row27034Orientation.signs 13 0x6420429692b3936432b0b340634063b4b96442b0b460b260b410) = box27034_15_gram240_run0 :=
  box27034_15_gram240_run0_eq

def box27034_15_gram240 : Tree 12 := .close 13 0x6420429692b3936432b0b340634063b4b96442b0b460b260b410
private theorem box27034_15_gram240_checked : box27034_15_gram240.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram238_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram240_run (by decide +kernel)

def box27034_15_gram238 : Tree 12 := .split 0 0x0 0 11 (47472660474338) box27034_15_gram239 box27034_15_gram240
private theorem box27034_15_gram238_checked : box27034_15_gram238.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram236_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram238_run box27034_15_gram238_left_eq box27034_15_gram238_right_eq box27034_15_gram239_checked box27034_15_gram240_checked

def box27034_15_gram236 : Tree 12 := .split 1 0xb496 0 6 (74831993377561) box27034_15_gram237 box27034_15_gram238
private theorem box27034_15_gram236_checked : box27034_15_gram236.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram235_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram236_run box27034_15_gram236_left_eq box27034_15_gram236_right_eq box27034_15_gram237_checked box27034_15_gram238_checked

private def box27034_15_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram235_right.bind (run row27034Orientation.signs 2 0x61436340))).map Grid.toRows)
private def box27034_15_gram241_run0 : Option (Grid 12) := box27034_15_gram241_run0Rows.map Grid.ofRows
private theorem box27034_15_gram241_run0_eq : (box27034_15_gram235_right.bind (run row27034Orientation.signs 2 0x61436340)) = box27034_15_gram241_run0 := by decide +kernel

private theorem box27034_15_gram241_run : box27034_15_gram235_right.bind (run row27034Orientation.signs 2 0x61436340) = box27034_15_gram241_run0 :=
  box27034_15_gram241_run0_eq

private def box27034_15_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram241_run0 0 0 0 6 (74831993377561) false).map Grid.toRows)
private def box27034_15_gram241_left : Option (Grid 12) := box27034_15_gram241_leftRows.map Grid.ofRows
private theorem box27034_15_gram241_left_eq : splitChild? row27034Orientation.signs box27034_15_gram241_run0 0 0 0 6 (74831993377561) false = box27034_15_gram241_left := by decide +kernel

private def box27034_15_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram241_run0 0 0 0 6 (74831993377561) true).map Grid.toRows)
private def box27034_15_gram241_right : Option (Grid 12) := box27034_15_gram241_rightRows.map Grid.ofRows
private theorem box27034_15_gram241_right_eq : splitChild? row27034Orientation.signs box27034_15_gram241_run0 0 0 0 6 (74831993377561) true = box27034_15_gram241_right := by decide +kernel

private def box27034_15_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram241_left.bind (run row27034Orientation.signs 7 0xb460b43060b4b064b46363406310))).map Grid.toRows)
private def box27034_15_gram242_run0 : Option (Grid 12) := box27034_15_gram242_run0Rows.map Grid.ofRows
private theorem box27034_15_gram242_run0_eq : (box27034_15_gram241_left.bind (run row27034Orientation.signs 7 0xb460b43060b4b064b46363406310)) = box27034_15_gram242_run0 := by decide +kernel

private theorem box27034_15_gram242_run : box27034_15_gram241_left.bind (run row27034Orientation.signs 7 0xb460b43060b4b064b46363406310) = box27034_15_gram242_run0 :=
  box27034_15_gram242_run0_eq

def box27034_15_gram242 : Tree 12 := .close 7 0xb460b43060b4b064b46363406310
private theorem box27034_15_gram242_checked : box27034_15_gram242.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram241_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram242_run (by decide +kernel)

private def box27034_15_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram241_right.bind (run row27034Orientation.signs 18 0xb064b054b451504154b0b140b130b04350b1b460b1606140b46361436340631061436340))).map Grid.toRows)
private def box27034_15_gram243_run0 : Option (Grid 12) := box27034_15_gram243_run0Rows.map Grid.ofRows
private theorem box27034_15_gram243_run0_eq : (box27034_15_gram241_right.bind (run row27034Orientation.signs 18 0xb064b054b451504154b0b140b130b04350b1b460b1606140b46361436340631061436340)) = box27034_15_gram243_run0 := by decide +kernel

private theorem box27034_15_gram243_run : box27034_15_gram241_right.bind (run row27034Orientation.signs 18 0xb064b054b451504154b0b140b130b04350b1b460b1606140b46361436340631061436340) = box27034_15_gram243_run0 :=
  box27034_15_gram243_run0_eq

def box27034_15_gram243 : Tree 12 := .close 18 0xb064b054b451504154b0b140b130b04350b1b460b1606140b46361436340631061436340
private theorem box27034_15_gram243_checked : box27034_15_gram243.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram241_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram243_run (by decide +kernel)

def box27034_15_gram241 : Tree 12 := .split 2 0x61436340 0 6 (74831993377561) box27034_15_gram242 box27034_15_gram243
private theorem box27034_15_gram241_checked : box27034_15_gram241.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram235_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram241_run box27034_15_gram241_left_eq box27034_15_gram241_right_eq box27034_15_gram242_checked box27034_15_gram243_checked

def box27034_15_gram235 : Tree 12 := .split 4 0xb430b130b410b310 4 6 (-74831993377562) box27034_15_gram236 box27034_15_gram241
private theorem box27034_15_gram235_checked : box27034_15_gram235.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram234_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram235_run box27034_15_gram235_left_eq box27034_15_gram235_right_eq box27034_15_gram236_checked box27034_15_gram241_checked

private def box27034_15_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram234_right.bind (run row27034Orientation.signs 2 0xb430b310))).map Grid.toRows)
private def box27034_15_gram244_run0 : Option (Grid 12) := box27034_15_gram244_run0Rows.map Grid.ofRows
private theorem box27034_15_gram244_run0_eq : (box27034_15_gram234_right.bind (run row27034Orientation.signs 2 0xb430b310)) = box27034_15_gram244_run0 := by decide +kernel

private theorem box27034_15_gram244_run : box27034_15_gram234_right.bind (run row27034Orientation.signs 2 0xb430b310) = box27034_15_gram244_run0 :=
  box27034_15_gram244_run0_eq

private def box27034_15_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram244_run0 0 0 4 6 (-74831993377562) false).map Grid.toRows)
private def box27034_15_gram244_left : Option (Grid 12) := box27034_15_gram244_leftRows.map Grid.ofRows
private theorem box27034_15_gram244_left_eq : splitChild? row27034Orientation.signs box27034_15_gram244_run0 0 0 4 6 (-74831993377562) false = box27034_15_gram244_left := by decide +kernel

private def box27034_15_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram244_run0 0 0 4 6 (-74831993377562) true).map Grid.toRows)
private def box27034_15_gram244_right : Option (Grid 12) := box27034_15_gram244_rightRows.map Grid.ofRows
private theorem box27034_15_gram244_right_eq : splitChild? row27034Orientation.signs box27034_15_gram244_run0 0 0 4 6 (-74831993377562) true = box27034_15_gram244_right := by decide +kernel

private theorem box27034_15_gram245_run : box27034_15_gram244_left.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram244_left :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram244_left

private def box27034_15_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram244_left 0 0 0 6 (74831993377561) false).map Grid.toRows)
private def box27034_15_gram245_left : Option (Grid 12) := box27034_15_gram245_leftRows.map Grid.ofRows
private theorem box27034_15_gram245_left_eq : splitChild? row27034Orientation.signs box27034_15_gram244_left 0 0 0 6 (74831993377561) false = box27034_15_gram245_left := by decide +kernel

private def box27034_15_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram244_left 0 0 0 6 (74831993377561) true).map Grid.toRows)
private def box27034_15_gram245_right : Option (Grid 12) := box27034_15_gram245_rightRows.map Grid.ofRows
private theorem box27034_15_gram245_right_eq : splitChild? row27034Orientation.signs box27034_15_gram244_left 0 0 0 6 (74831993377561) true = box27034_15_gram245_right := by decide +kernel

private def box27034_15_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram245_left.bind (run row27034Orientation.signs 12 0xb043b460b064b46363406310614363106143634061406320))).map Grid.toRows)
private def box27034_15_gram246_run0 : Option (Grid 12) := box27034_15_gram246_run0Rows.map Grid.ofRows
private theorem box27034_15_gram246_run0_eq : (box27034_15_gram245_left.bind (run row27034Orientation.signs 12 0xb043b460b064b46363406310614363106143634061406320)) = box27034_15_gram246_run0 := by decide +kernel

private theorem box27034_15_gram246_run : box27034_15_gram245_left.bind (run row27034Orientation.signs 12 0xb043b460b064b46363406310614363106143634061406320) = box27034_15_gram246_run0 :=
  box27034_15_gram246_run0_eq

def box27034_15_gram246 : Tree 12 := .close 12 0xb043b460b064b46363406310614363106143634061406320
private theorem box27034_15_gram246_checked : box27034_15_gram246.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram245_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram246_run (by decide +kernel)

private theorem box27034_15_gram247_run : box27034_15_gram245_right.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram245_right :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram245_right

private def box27034_15_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram245_right 0 0 0 11 (93823002524366) false).map Grid.toRows)
private def box27034_15_gram247_left : Option (Grid 12) := box27034_15_gram247_leftRows.map Grid.ofRows
private theorem box27034_15_gram247_left_eq : splitChild? row27034Orientation.signs box27034_15_gram245_right 0 0 0 11 (93823002524366) false = box27034_15_gram247_left := by decide +kernel

private def box27034_15_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram245_right 0 0 0 11 (93823002524366) true).map Grid.toRows)
private def box27034_15_gram247_right : Option (Grid 12) := box27034_15_gram247_rightRows.map Grid.ofRows
private theorem box27034_15_gram247_right_eq : splitChild? row27034Orientation.signs box27034_15_gram245_right 0 0 0 11 (93823002524366) true = box27034_15_gram247_right := by decide +kernel

private def box27034_15_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram247_left.bind (run row27034Orientation.signs 2 0xb430b410))).map Grid.toRows)
private def box27034_15_gram248_run0 : Option (Grid 12) := box27034_15_gram248_run0Rows.map Grid.ofRows
private theorem box27034_15_gram248_run0_eq : (box27034_15_gram247_left.bind (run row27034Orientation.signs 2 0xb430b410)) = box27034_15_gram248_run0 := by decide +kernel

private theorem box27034_15_gram248_run : box27034_15_gram247_left.bind (run row27034Orientation.signs 2 0xb430b410) = box27034_15_gram248_run0 :=
  box27034_15_gram248_run0_eq

private def box27034_15_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram248_run0 0 0 0 6 (97309804089540) false).map Grid.toRows)
private def box27034_15_gram248_left : Option (Grid 12) := box27034_15_gram248_leftRows.map Grid.ofRows
private theorem box27034_15_gram248_left_eq : splitChild? row27034Orientation.signs box27034_15_gram248_run0 0 0 0 6 (97309804089540) false = box27034_15_gram248_left := by decide +kernel

private def box27034_15_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram248_run0 0 0 0 6 (97309804089540) true).map Grid.toRows)
private def box27034_15_gram248_right : Option (Grid 12) := box27034_15_gram248_rightRows.map Grid.ofRows
private theorem box27034_15_gram248_right_eq : splitChild? row27034Orientation.signs box27034_15_gram248_run0 0 0 0 6 (97309804089540) true = box27034_15_gram248_right := by decide +kernel

private def box27034_15_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram248_left.bind (run row27034Orientation.signs 2 0xb043b460))).map Grid.toRows)
private def box27034_15_gram249_run0 : Option (Grid 12) := box27034_15_gram249_run0Rows.map Grid.ofRows
private theorem box27034_15_gram249_run0_eq : (box27034_15_gram248_left.bind (run row27034Orientation.signs 2 0xb043b460)) = box27034_15_gram249_run0 := by decide +kernel

private theorem box27034_15_gram249_run : box27034_15_gram248_left.bind (run row27034Orientation.signs 2 0xb043b460) = box27034_15_gram249_run0 :=
  box27034_15_gram249_run0_eq

def box27034_15_gram249 : Tree 12 := .close 2 0xb043b460
private theorem box27034_15_gram249_checked : box27034_15_gram249.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram248_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram249_run (by decide +kernel)

private def box27034_15_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram248_right.bind (run row27034Orientation.signs 7 0xb294b964926464b042b0b460b260))).map Grid.toRows)
private def box27034_15_gram250_run0 : Option (Grid 12) := box27034_15_gram250_run0Rows.map Grid.ofRows
private theorem box27034_15_gram250_run0_eq : (box27034_15_gram248_right.bind (run row27034Orientation.signs 7 0xb294b964926464b042b0b460b260)) = box27034_15_gram250_run0 := by decide +kernel

private theorem box27034_15_gram250_run : box27034_15_gram248_right.bind (run row27034Orientation.signs 7 0xb294b964926464b042b0b460b260) = box27034_15_gram250_run0 :=
  box27034_15_gram250_run0_eq

def box27034_15_gram250 : Tree 12 := .close 7 0xb294b964926464b042b0b460b260
private theorem box27034_15_gram250_checked : box27034_15_gram250.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram248_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram250_run (by decide +kernel)

def box27034_15_gram248 : Tree 12 := .split 2 0xb430b410 0 6 (97309804089540) box27034_15_gram249 box27034_15_gram250
private theorem box27034_15_gram248_checked : box27034_15_gram248.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram247_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram248_run box27034_15_gram248_left_eq box27034_15_gram248_right_eq box27034_15_gram249_checked box27034_15_gram250_checked

private def box27034_15_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram247_right.bind (run row27034Orientation.signs 4 0x64b0b460b430b410))).map Grid.toRows)
private def box27034_15_gram251_run0 : Option (Grid 12) := box27034_15_gram251_run0Rows.map Grid.ofRows
private theorem box27034_15_gram251_run0_eq : (box27034_15_gram247_right.bind (run row27034Orientation.signs 4 0x64b0b460b430b410)) = box27034_15_gram251_run0 := by decide +kernel

private theorem box27034_15_gram251_run : box27034_15_gram247_right.bind (run row27034Orientation.signs 4 0x64b0b460b430b410) = box27034_15_gram251_run0 :=
  box27034_15_gram251_run0_eq

def box27034_15_gram251 : Tree 12 := .close 4 0x64b0b460b430b410
private theorem box27034_15_gram251_checked : box27034_15_gram251.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram247_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram251_run (by decide +kernel)

def box27034_15_gram247 : Tree 12 := .split 0 0x0 0 11 (93823002524366) box27034_15_gram248 box27034_15_gram251
private theorem box27034_15_gram247_checked : box27034_15_gram247.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram245_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram247_run box27034_15_gram247_left_eq box27034_15_gram247_right_eq box27034_15_gram248_checked box27034_15_gram251_checked

def box27034_15_gram245 : Tree 12 := .split 0 0x0 0 6 (74831993377561) box27034_15_gram246 box27034_15_gram247
private theorem box27034_15_gram245_checked : box27034_15_gram245.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram244_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram245_run box27034_15_gram245_left_eq box27034_15_gram245_right_eq box27034_15_gram246_checked box27034_15_gram247_checked

private def box27034_15_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram244_right.bind (run row27034Orientation.signs 2 0x61436340))).map Grid.toRows)
private def box27034_15_gram252_run0 : Option (Grid 12) := box27034_15_gram252_run0Rows.map Grid.ofRows
private theorem box27034_15_gram252_run0_eq : (box27034_15_gram244_right.bind (run row27034Orientation.signs 2 0x61436340)) = box27034_15_gram252_run0 := by decide +kernel

private theorem box27034_15_gram252_run : box27034_15_gram244_right.bind (run row27034Orientation.signs 2 0x61436340) = box27034_15_gram252_run0 :=
  box27034_15_gram252_run0_eq

private def box27034_15_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram252_run0 0 0 0 6 (74831993377561) false).map Grid.toRows)
private def box27034_15_gram252_left : Option (Grid 12) := box27034_15_gram252_leftRows.map Grid.ofRows
private theorem box27034_15_gram252_left_eq : splitChild? row27034Orientation.signs box27034_15_gram252_run0 0 0 0 6 (74831993377561) false = box27034_15_gram252_left := by decide +kernel

private def box27034_15_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram252_run0 0 0 0 6 (74831993377561) true).map Grid.toRows)
private def box27034_15_gram252_right : Option (Grid 12) := box27034_15_gram252_rightRows.map Grid.ofRows
private theorem box27034_15_gram252_right_eq : splitChild? row27034Orientation.signs box27034_15_gram252_run0 0 0 0 6 (74831993377561) true = box27034_15_gram252_right := by decide +kernel

private def box27034_15_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram252_left.bind (run row27034Orientation.signs 4 0xb463b46063406310))).map Grid.toRows)
private def box27034_15_gram253_run0 : Option (Grid 12) := box27034_15_gram253_run0Rows.map Grid.ofRows
private theorem box27034_15_gram253_run0_eq : (box27034_15_gram252_left.bind (run row27034Orientation.signs 4 0xb463b46063406310)) = box27034_15_gram253_run0 := by decide +kernel

private theorem box27034_15_gram253_run : box27034_15_gram252_left.bind (run row27034Orientation.signs 4 0xb463b46063406310) = box27034_15_gram253_run0 :=
  box27034_15_gram253_run0_eq

def box27034_15_gram253 : Tree 12 := .close 4 0xb463b46063406310
private theorem box27034_15_gram253_checked : box27034_15_gram253.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram252_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram253_run (by decide +kernel)

private def box27034_15_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram252_right.bind (run row27034Orientation.signs 7 0x643161b0b14063106143b4606340))).map Grid.toRows)
private def box27034_15_gram254_run0 : Option (Grid 12) := box27034_15_gram254_run0Rows.map Grid.ofRows
private theorem box27034_15_gram254_run0_eq : (box27034_15_gram252_right.bind (run row27034Orientation.signs 7 0x643161b0b14063106143b4606340)) = box27034_15_gram254_run0 := by decide +kernel

private theorem box27034_15_gram254_run : box27034_15_gram252_right.bind (run row27034Orientation.signs 7 0x643161b0b14063106143b4606340) = box27034_15_gram254_run0 :=
  box27034_15_gram254_run0_eq

def box27034_15_gram254 : Tree 12 := .close 7 0x643161b0b14063106143b4606340
private theorem box27034_15_gram254_checked : box27034_15_gram254.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram252_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram254_run (by decide +kernel)

def box27034_15_gram252 : Tree 12 := .split 2 0x61436340 0 6 (74831993377561) box27034_15_gram253 box27034_15_gram254
private theorem box27034_15_gram252_checked : box27034_15_gram252.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram244_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram252_run box27034_15_gram252_left_eq box27034_15_gram252_right_eq box27034_15_gram253_checked box27034_15_gram254_checked

def box27034_15_gram244 : Tree 12 := .split 2 0xb430b310 4 6 (-74831993377562) box27034_15_gram245 box27034_15_gram252
private theorem box27034_15_gram244_checked : box27034_15_gram244.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram234_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram244_run box27034_15_gram244_left_eq box27034_15_gram244_right_eq box27034_15_gram245_checked box27034_15_gram252_checked

def box27034_15_gram234 : Tree 12 := .split 0 0x0 0 11 (70647831499352) box27034_15_gram235 box27034_15_gram244
private theorem box27034_15_gram234_checked : box27034_15_gram234.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram154_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram234_run box27034_15_gram234_left_eq box27034_15_gram234_right_eq box27034_15_gram235_checked box27034_15_gram244_checked

def box27034_15_gram154 : Tree 12 := .split 2 0x61406320 4 6 (-119787614801521) box27034_15_gram155 box27034_15_gram234
theorem box27034_15_gram154_checked : box27034_15_gram154.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram153_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram154_run box27034_15_gram154_left_eq box27034_15_gram154_right_eq box27034_15_gram155_checked box27034_15_gram234_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
