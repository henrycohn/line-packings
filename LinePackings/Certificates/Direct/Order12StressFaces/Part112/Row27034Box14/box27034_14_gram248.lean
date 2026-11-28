module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box14.Bounds

/-! # Gram checks for row 27034 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_14_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram247_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_14_gram248_run0 : Option (Grid 12) := box27034_14_gram248_run0Rows.map Grid.ofRows
private theorem box27034_14_gram248_run0_eq : (box27034_14_gram247_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_14_gram248_run0 := by decide +kernel

private theorem box27034_14_gram248_run : box27034_14_gram247_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_14_gram248_run0 :=
  box27034_14_gram248_run0_eq

private def box27034_14_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram248_run0 0 0 0 11 (69947537724178) false).map Grid.toRows)
private def box27034_14_gram248_left : Option (Grid 12) := box27034_14_gram248_leftRows.map Grid.ofRows
private theorem box27034_14_gram248_left_eq : splitChild? row27034Orientation.signs box27034_14_gram248_run0 0 0 0 11 (69947537724178) false = box27034_14_gram248_left := by decide +kernel

private def box27034_14_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram248_run0 0 0 0 11 (69947537724178) true).map Grid.toRows)
private def box27034_14_gram248_right : Option (Grid 12) := box27034_14_gram248_rightRows.map Grid.ofRows
private theorem box27034_14_gram248_right_eq : splitChild? row27034Orientation.signs box27034_14_gram248_run0 0 0 0 11 (69947537724178) true = box27034_14_gram248_right := by decide +kernel

private theorem box27034_14_gram249_run : box27034_14_gram248_left.bind (run row27034Orientation.signs 0 0x0) = box27034_14_gram248_left :=
  run_from_zero row27034Orientation.signs 0 box27034_14_gram248_left

private def box27034_14_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram248_left 0 0 0 6 (164191656871557) false).map Grid.toRows)
private def box27034_14_gram249_left : Option (Grid 12) := box27034_14_gram249_leftRows.map Grid.ofRows
private theorem box27034_14_gram249_left_eq : splitChild? row27034Orientation.signs box27034_14_gram248_left 0 0 0 6 (164191656871557) false = box27034_14_gram249_left := by decide +kernel

private def box27034_14_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram248_left 0 0 0 6 (164191656871557) true).map Grid.toRows)
private def box27034_14_gram249_right : Option (Grid 12) := box27034_14_gram249_rightRows.map Grid.ofRows
private theorem box27034_14_gram249_right_eq : splitChild? row27034Orientation.signs box27034_14_gram248_left 0 0 0 6 (164191656871557) true = box27034_14_gram249_right := by decide +kernel

private def box27034_14_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram249_left.bind (run row27034Orientation.signs 1 0x9062))).map Grid.toRows)
private def box27034_14_gram250_run0 : Option (Grid 12) := box27034_14_gram250_run0Rows.map Grid.ofRows
private theorem box27034_14_gram250_run0_eq : (box27034_14_gram249_left.bind (run row27034Orientation.signs 1 0x9062)) = box27034_14_gram250_run0 := by decide +kernel

private theorem box27034_14_gram250_run : box27034_14_gram249_left.bind (run row27034Orientation.signs 1 0x9062) = box27034_14_gram250_run0 :=
  box27034_14_gram250_run0_eq

private def box27034_14_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram250_run0 0 0 4 6 (-164191656871557) false).map Grid.toRows)
private def box27034_14_gram250_left : Option (Grid 12) := box27034_14_gram250_leftRows.map Grid.ofRows
private theorem box27034_14_gram250_left_eq : splitChild? row27034Orientation.signs box27034_14_gram250_run0 0 0 4 6 (-164191656871557) false = box27034_14_gram250_left := by decide +kernel

private def box27034_14_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram250_run0 0 0 4 6 (-164191656871557) true).map Grid.toRows)
private def box27034_14_gram250_right : Option (Grid 12) := box27034_14_gram250_rightRows.map Grid.ofRows
private theorem box27034_14_gram250_right_eq : splitChild? row27034Orientation.signs box27034_14_gram250_run0 0 0 4 6 (-164191656871557) true = box27034_14_gram250_right := by decide +kernel

private def box27034_14_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram250_left.bind (run row27034Orientation.signs 4 0x9364b49663946340))).map Grid.toRows)
private def box27034_14_gram251_run0 : Option (Grid 12) := box27034_14_gram251_run0Rows.map Grid.ofRows
private theorem box27034_14_gram251_run0_eq : (box27034_14_gram250_left.bind (run row27034Orientation.signs 4 0x9364b49663946340)) = box27034_14_gram251_run0 := by decide +kernel

private theorem box27034_14_gram251_run : box27034_14_gram250_left.bind (run row27034Orientation.signs 4 0x9364b49663946340) = box27034_14_gram251_run0 :=
  box27034_14_gram251_run0_eq

private def box27034_14_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram251_run0 0 0 0 11 (46717223721123) false).map Grid.toRows)
private def box27034_14_gram251_left : Option (Grid 12) := box27034_14_gram251_leftRows.map Grid.ofRows
private theorem box27034_14_gram251_left_eq : splitChild? row27034Orientation.signs box27034_14_gram251_run0 0 0 0 11 (46717223721123) false = box27034_14_gram251_left := by decide +kernel

private def box27034_14_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram251_run0 0 0 0 11 (46717223721123) true).map Grid.toRows)
private def box27034_14_gram251_right : Option (Grid 12) := box27034_14_gram251_rightRows.map Grid.ofRows
private theorem box27034_14_gram251_right_eq : splitChild? row27034Orientation.signs box27034_14_gram251_run0 0 0 0 11 (46717223721123) true = box27034_14_gram251_right := by decide +kernel

private def box27034_14_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram251_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_14_gram252_run0 : Option (Grid 12) := box27034_14_gram252_run0Rows.map Grid.ofRows
private theorem box27034_14_gram252_run0_eq : (box27034_14_gram251_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_14_gram252_run0 := by decide +kernel

private theorem box27034_14_gram252_run : box27034_14_gram251_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_14_gram252_run0 :=
  box27034_14_gram252_run0_eq

private def box27034_14_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram252_run0 0 0 0 6 (141622774436082) false).map Grid.toRows)
private def box27034_14_gram252_left : Option (Grid 12) := box27034_14_gram252_leftRows.map Grid.ofRows
private theorem box27034_14_gram252_left_eq : splitChild? row27034Orientation.signs box27034_14_gram252_run0 0 0 0 6 (141622774436082) false = box27034_14_gram252_left := by decide +kernel

private def box27034_14_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram252_run0 0 0 0 6 (141622774436082) true).map Grid.toRows)
private def box27034_14_gram252_right : Option (Grid 12) := box27034_14_gram252_rightRows.map Grid.ofRows
private theorem box27034_14_gram252_right_eq : splitChild? row27034Orientation.signs box27034_14_gram252_run0 0 0 0 6 (141622774436082) true = box27034_14_gram252_right := by decide +kernel

private def box27034_14_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram252_left.bind (run row27034Orientation.signs 2 0xb460b260))).map Grid.toRows)
private def box27034_14_gram253_run0 : Option (Grid 12) := box27034_14_gram253_run0Rows.map Grid.ofRows
private theorem box27034_14_gram253_run0_eq : (box27034_14_gram252_left.bind (run row27034Orientation.signs 2 0xb460b260)) = box27034_14_gram253_run0 := by decide +kernel

private theorem box27034_14_gram253_run : box27034_14_gram252_left.bind (run row27034Orientation.signs 2 0xb460b260) = box27034_14_gram253_run0 :=
  box27034_14_gram253_run0_eq

private def box27034_14_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram253_run0 0 0 4 6 (-186760539307032) false).map Grid.toRows)
private def box27034_14_gram253_left : Option (Grid 12) := box27034_14_gram253_leftRows.map Grid.ofRows
private theorem box27034_14_gram253_left_eq : splitChild? row27034Orientation.signs box27034_14_gram253_run0 0 0 4 6 (-186760539307032) false = box27034_14_gram253_left := by decide +kernel

private def box27034_14_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram253_run0 0 0 4 6 (-186760539307032) true).map Grid.toRows)
private def box27034_14_gram253_right : Option (Grid 12) := box27034_14_gram253_rightRows.map Grid.ofRows
private theorem box27034_14_gram253_right_eq : splitChild? row27034Orientation.signs box27034_14_gram253_run0 0 0 4 6 (-186760539307032) true = box27034_14_gram253_right := by decide +kernel

private def box27034_14_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram253_left.bind (run row27034Orientation.signs 7 0xb240429692b4b96442b0b4604260))).map Grid.toRows)
private def box27034_14_gram254_run0 : Option (Grid 12) := box27034_14_gram254_run0Rows.map Grid.ofRows
private theorem box27034_14_gram254_run0_eq : (box27034_14_gram253_left.bind (run row27034Orientation.signs 7 0xb240429692b4b96442b0b4604260)) = box27034_14_gram254_run0 := by decide +kernel

private theorem box27034_14_gram254_run : box27034_14_gram253_left.bind (run row27034Orientation.signs 7 0xb240429692b4b96442b0b4604260) = box27034_14_gram254_run0 :=
  box27034_14_gram254_run0_eq

def box27034_14_gram254 : Tree 12 := .close 7 0xb240429692b4b96442b0b4604260
private theorem box27034_14_gram254_checked : box27034_14_gram254.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram253_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram254_run (by decide +kernel)

private def box27034_14_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram253_right.bind (run row27034Orientation.signs 9 0x60949064906292b092b690b4b96490636340))).map Grid.toRows)
private def box27034_14_gram255_run0 : Option (Grid 12) := box27034_14_gram255_run0Rows.map Grid.ofRows
private theorem box27034_14_gram255_run0_eq : (box27034_14_gram253_right.bind (run row27034Orientation.signs 9 0x60949064906292b092b690b4b96490636340)) = box27034_14_gram255_run0 := by decide +kernel

private theorem box27034_14_gram255_run : box27034_14_gram253_right.bind (run row27034Orientation.signs 9 0x60949064906292b092b690b4b96490636340) = box27034_14_gram255_run0 :=
  box27034_14_gram255_run0_eq

def box27034_14_gram255 : Tree 12 := .close 9 0x60949064906292b092b690b4b96490636340
private theorem box27034_14_gram255_checked : box27034_14_gram255.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram253_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram255_run (by decide +kernel)

def box27034_14_gram253 : Tree 12 := .split 2 0xb460b260 4 6 (-186760539307032) box27034_14_gram254 box27034_14_gram255
private theorem box27034_14_gram253_checked : box27034_14_gram253.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram252_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram253_run box27034_14_gram253_left_eq box27034_14_gram253_right_eq box27034_14_gram254_checked box27034_14_gram255_checked

private def box27034_14_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram252_right.bind (run row27034Orientation.signs 9 0xb940906292b092b690b4b9649063b460b260))).map Grid.toRows)
private def box27034_14_gram256_run0 : Option (Grid 12) := box27034_14_gram256_run0Rows.map Grid.ofRows
private theorem box27034_14_gram256_run0_eq : (box27034_14_gram252_right.bind (run row27034Orientation.signs 9 0xb940906292b092b690b4b9649063b460b260)) = box27034_14_gram256_run0 := by decide +kernel

private theorem box27034_14_gram256_run : box27034_14_gram252_right.bind (run row27034Orientation.signs 9 0xb940906292b092b690b4b9649063b460b260) = box27034_14_gram256_run0 :=
  box27034_14_gram256_run0_eq

def box27034_14_gram256 : Tree 12 := .close 9 0xb940906292b092b690b4b9649063b460b260
private theorem box27034_14_gram256_checked : box27034_14_gram256.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram252_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram256_run (by decide +kernel)

def box27034_14_gram252 : Tree 12 := .split 1 0xb410 0 6 (141622774436082) box27034_14_gram253 box27034_14_gram256
private theorem box27034_14_gram252_checked : box27034_14_gram252.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram251_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram252_run box27034_14_gram252_left_eq box27034_14_gram252_right_eq box27034_14_gram253_checked box27034_14_gram256_checked

private def box27034_14_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram251_right.bind (run row27034Orientation.signs 3 0xb310b140b410))).map Grid.toRows)
private def box27034_14_gram257_run0 : Option (Grid 12) := box27034_14_gram257_run0Rows.map Grid.ofRows
private theorem box27034_14_gram257_run0_eq : (box27034_14_gram251_right.bind (run row27034Orientation.signs 3 0xb310b140b410)) = box27034_14_gram257_run0 := by decide +kernel

private theorem box27034_14_gram257_run : box27034_14_gram251_right.bind (run row27034Orientation.signs 3 0xb310b140b410) = box27034_14_gram257_run0 :=
  box27034_14_gram257_run0_eq

private def box27034_14_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram257_run0 0 0 0 6 (141622774436082) false).map Grid.toRows)
private def box27034_14_gram257_left : Option (Grid 12) := box27034_14_gram257_leftRows.map Grid.ofRows
private theorem box27034_14_gram257_left_eq : splitChild? row27034Orientation.signs box27034_14_gram257_run0 0 0 0 6 (141622774436082) false = box27034_14_gram257_left := by decide +kernel

private def box27034_14_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram257_run0 0 0 0 6 (141622774436082) true).map Grid.toRows)
private def box27034_14_gram257_right : Option (Grid 12) := box27034_14_gram257_rightRows.map Grid.ofRows
private theorem box27034_14_gram257_right_eq : splitChild? row27034Orientation.signs box27034_14_gram257_run0 0 0 0 6 (141622774436082) true = box27034_14_gram257_right := by decide +kernel

private def box27034_14_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram257_left.bind (run row27034Orientation.signs 6 0x90b6b9633210906221b0b260))).map Grid.toRows)
private def box27034_14_gram258_run0 : Option (Grid 12) := box27034_14_gram258_run0Rows.map Grid.ofRows
private theorem box27034_14_gram258_run0_eq : (box27034_14_gram257_left.bind (run row27034Orientation.signs 6 0x90b6b9633210906221b0b260)) = box27034_14_gram258_run0 := by decide +kernel

private theorem box27034_14_gram258_run : box27034_14_gram257_left.bind (run row27034Orientation.signs 6 0x90b6b9633210906221b0b260) = box27034_14_gram258_run0 :=
  box27034_14_gram258_run0_eq

private def box27034_14_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram258_run0 0 0 4 6 (-186760539307032) false).map Grid.toRows)
private def box27034_14_gram258_left : Option (Grid 12) := box27034_14_gram258_leftRows.map Grid.ofRows
private theorem box27034_14_gram258_left_eq : splitChild? row27034Orientation.signs box27034_14_gram258_run0 0 0 4 6 (-186760539307032) false = box27034_14_gram258_left := by decide +kernel

private def box27034_14_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram258_run0 0 0 4 6 (-186760539307032) true).map Grid.toRows)
private def box27034_14_gram258_right : Option (Grid 12) := box27034_14_gram258_rightRows.map Grid.ofRows
private theorem box27034_14_gram258_right_eq : splitChild? row27034Orientation.signs box27034_14_gram258_run0 0 0 4 6 (-186760539307032) true = box27034_14_gram258_right := by decide +kernel

private def box27034_14_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram258_left.bind (run row27034Orientation.signs 10 0x3194916292b021b0b140b49690b4b964b4606140))).map Grid.toRows)
private def box27034_14_gram259_run0 : Option (Grid 12) := box27034_14_gram259_run0Rows.map Grid.ofRows
private theorem box27034_14_gram259_run0_eq : (box27034_14_gram258_left.bind (run row27034Orientation.signs 10 0x3194916292b021b0b140b49690b4b964b4606140)) = box27034_14_gram259_run0 := by decide +kernel

private theorem box27034_14_gram259_run : box27034_14_gram258_left.bind (run row27034Orientation.signs 10 0x3194916292b021b0b140b49690b4b964b4606140) = box27034_14_gram259_run0 :=
  box27034_14_gram259_run0_eq

def box27034_14_gram259 : Tree 12 := .close 10 0x3194916292b021b0b140b49690b4b964b4606140
private theorem box27034_14_gram259_checked : box27034_14_gram259.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram258_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram259_run (by decide +kernel)

private def box27034_14_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram258_right.bind (run row27034Orientation.signs 9 0xb420429692b492b3b963936442b0b4606340))).map Grid.toRows)
private def box27034_14_gram260_run0 : Option (Grid 12) := box27034_14_gram260_run0Rows.map Grid.ofRows
private theorem box27034_14_gram260_run0_eq : (box27034_14_gram258_right.bind (run row27034Orientation.signs 9 0xb420429692b492b3b963936442b0b4606340)) = box27034_14_gram260_run0 := by decide +kernel

private theorem box27034_14_gram260_run : box27034_14_gram258_right.bind (run row27034Orientation.signs 9 0xb420429692b492b3b963936442b0b4606340) = box27034_14_gram260_run0 :=
  box27034_14_gram260_run0_eq

def box27034_14_gram260 : Tree 12 := .close 9 0xb420429692b492b3b963936442b0b4606340
private theorem box27034_14_gram260_checked : box27034_14_gram260.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram258_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram260_run (by decide +kernel)

def box27034_14_gram258 : Tree 12 := .split 6 0x90b6b9633210906221b0b260 4 6 (-186760539307032) box27034_14_gram259 box27034_14_gram260
private theorem box27034_14_gram258_checked : box27034_14_gram258.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram257_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram258_run box27034_14_gram258_left_eq box27034_14_gram258_right_eq box27034_14_gram259_checked box27034_14_gram260_checked

private def box27034_14_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram257_right.bind (run row27034Orientation.signs 16 0x319491b0b940b140b4204296906292b0906292b690b4b9639063b460b2606340))).map Grid.toRows)
private def box27034_14_gram261_run0 : Option (Grid 12) := box27034_14_gram261_run0Rows.map Grid.ofRows
private theorem box27034_14_gram261_run0_eq : (box27034_14_gram257_right.bind (run row27034Orientation.signs 16 0x319491b0b940b140b4204296906292b0906292b690b4b9639063b460b2606340)) = box27034_14_gram261_run0 := by decide +kernel

private theorem box27034_14_gram261_run : box27034_14_gram257_right.bind (run row27034Orientation.signs 16 0x319491b0b940b140b4204296906292b0906292b690b4b9639063b460b2606340) = box27034_14_gram261_run0 :=
  box27034_14_gram261_run0_eq

def box27034_14_gram261 : Tree 12 := .close 16 0x319491b0b940b140b4204296906292b0906292b690b4b9639063b460b2606340
private theorem box27034_14_gram261_checked : box27034_14_gram261.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram257_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram261_run (by decide +kernel)

def box27034_14_gram257 : Tree 12 := .split 3 0xb310b140b410 0 6 (141622774436082) box27034_14_gram258 box27034_14_gram261
private theorem box27034_14_gram257_checked : box27034_14_gram257.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram251_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram257_run box27034_14_gram257_left_eq box27034_14_gram257_right_eq box27034_14_gram258_checked box27034_14_gram261_checked

def box27034_14_gram251 : Tree 12 := .split 4 0x9364b49663946340 0 11 (46717223721123) box27034_14_gram252 box27034_14_gram257
private theorem box27034_14_gram251_checked : box27034_14_gram251.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram250_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram251_run box27034_14_gram251_left_eq box27034_14_gram251_right_eq box27034_14_gram252_checked box27034_14_gram257_checked

private theorem box27034_14_gram262_run : box27034_14_gram250_right.bind (run row27034Orientation.signs 0 0x0) = box27034_14_gram250_right :=
  run_from_zero row27034Orientation.signs 0 box27034_14_gram250_right

private def box27034_14_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram250_right 0 0 0 11 (46717223721123) false).map Grid.toRows)
private def box27034_14_gram262_left : Option (Grid 12) := box27034_14_gram262_leftRows.map Grid.ofRows
private theorem box27034_14_gram262_left_eq : splitChild? row27034Orientation.signs box27034_14_gram250_right 0 0 0 11 (46717223721123) false = box27034_14_gram262_left := by decide +kernel

private def box27034_14_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram250_right 0 0 0 11 (46717223721123) true).map Grid.toRows)
private def box27034_14_gram262_right : Option (Grid 12) := box27034_14_gram262_rightRows.map Grid.ofRows
private theorem box27034_14_gram262_right_eq : splitChild? row27034Orientation.signs box27034_14_gram250_right 0 0 0 11 (46717223721123) true = box27034_14_gram262_right := by decide +kernel

private def box27034_14_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram262_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_14_gram263_run0 : Option (Grid 12) := box27034_14_gram263_run0Rows.map Grid.ofRows
private theorem box27034_14_gram263_run0_eq : (box27034_14_gram262_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_14_gram263_run0 := by decide +kernel

private theorem box27034_14_gram263_run : box27034_14_gram262_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_14_gram263_run0 :=
  box27034_14_gram263_run0_eq

private def box27034_14_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram263_run0 0 0 0 6 (141622774436082) false).map Grid.toRows)
private def box27034_14_gram263_left : Option (Grid 12) := box27034_14_gram263_leftRows.map Grid.ofRows
private theorem box27034_14_gram263_left_eq : splitChild? row27034Orientation.signs box27034_14_gram263_run0 0 0 0 6 (141622774436082) false = box27034_14_gram263_left := by decide +kernel

private def box27034_14_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram263_run0 0 0 0 6 (141622774436082) true).map Grid.toRows)
private def box27034_14_gram263_right : Option (Grid 12) := box27034_14_gram263_rightRows.map Grid.ofRows
private theorem box27034_14_gram263_right_eq : splitChild? row27034Orientation.signs box27034_14_gram263_run0 0 0 0 6 (141622774436082) true = box27034_14_gram263_right := by decide +kernel

private def box27034_14_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram263_left.bind (run row27034Orientation.signs 6 0x9364631061b0b26063406140))).map Grid.toRows)
private def box27034_14_gram264_run0 : Option (Grid 12) := box27034_14_gram264_run0Rows.map Grid.ofRows
private theorem box27034_14_gram264_run0_eq : (box27034_14_gram263_left.bind (run row27034Orientation.signs 6 0x9364631061b0b26063406140)) = box27034_14_gram264_run0 := by decide +kernel

private theorem box27034_14_gram264_run : box27034_14_gram263_left.bind (run row27034Orientation.signs 6 0x9364631061b0b26063406140) = box27034_14_gram264_run0 :=
  box27034_14_gram264_run0_eq

private def box27034_14_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram264_run0 0 0 4 6 (-141622774436083) false).map Grid.toRows)
private def box27034_14_gram264_left : Option (Grid 12) := box27034_14_gram264_leftRows.map Grid.ofRows
private theorem box27034_14_gram264_left_eq : splitChild? row27034Orientation.signs box27034_14_gram264_run0 0 0 4 6 (-141622774436083) false = box27034_14_gram264_left := by decide +kernel

private def box27034_14_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram264_run0 0 0 4 6 (-141622774436083) true).map Grid.toRows)
private def box27034_14_gram264_right : Option (Grid 12) := box27034_14_gram264_rightRows.map Grid.ofRows
private theorem box27034_14_gram264_right_eq : splitChild? row27034Orientation.signs box27034_14_gram264_run0 0 0 4 6 (-141622774436083) true = box27034_14_gram264_right := by decide +kernel

private def box27034_14_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram264_left.bind (run row27034Orientation.signs 6 0xb0949064906292b6b964b460))).map Grid.toRows)
private def box27034_14_gram265_run0 : Option (Grid 12) := box27034_14_gram265_run0Rows.map Grid.ofRows
private theorem box27034_14_gram265_run0_eq : (box27034_14_gram264_left.bind (run row27034Orientation.signs 6 0xb0949064906292b6b964b460)) = box27034_14_gram265_run0 := by decide +kernel

private theorem box27034_14_gram265_run : box27034_14_gram264_left.bind (run row27034Orientation.signs 6 0xb0949064906292b6b964b460) = box27034_14_gram265_run0 :=
  box27034_14_gram265_run0_eq

def box27034_14_gram265 : Tree 12 := .close 6 0xb0949064906292b6b964b460
private theorem box27034_14_gram265_checked : box27034_14_gram265.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram264_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram265_run (by decide +kernel)

private def box27034_14_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram264_right.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340))).map Grid.toRows)
private def box27034_14_gram266_run0 : Option (Grid 12) := box27034_14_gram266_run0Rows.map Grid.ofRows
private theorem box27034_14_gram266_run0_eq : (box27034_14_gram264_right.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340)) = box27034_14_gram266_run0 := by decide +kernel

private theorem box27034_14_gram266_run : box27034_14_gram264_right.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340) = box27034_14_gram266_run0 :=
  box27034_14_gram266_run0_eq

def box27034_14_gram266 : Tree 12 := .close 8 0x9064906292b690b4b9649063b4606340
private theorem box27034_14_gram266_checked : box27034_14_gram266.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram264_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram266_run (by decide +kernel)

def box27034_14_gram264 : Tree 12 := .split 6 0x9364631061b0b26063406140 4 6 (-141622774436083) box27034_14_gram265 box27034_14_gram266
private theorem box27034_14_gram264_checked : box27034_14_gram264.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram263_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram264_run box27034_14_gram264_left_eq box27034_14_gram264_right_eq box27034_14_gram265_checked box27034_14_gram266_checked

private def box27034_14_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram263_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_14_gram267_run0 : Option (Grid 12) := box27034_14_gram267_run0Rows.map Grid.ofRows
private theorem box27034_14_gram267_run0_eq : (box27034_14_gram263_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_14_gram267_run0 := by decide +kernel

private theorem box27034_14_gram267_run : box27034_14_gram263_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_14_gram267_run0 :=
  box27034_14_gram267_run0_eq

private def box27034_14_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram267_run0 0 0 4 6 (-141622774436083) false).map Grid.toRows)
private def box27034_14_gram267_left : Option (Grid 12) := box27034_14_gram267_leftRows.map Grid.ofRows
private theorem box27034_14_gram267_left_eq : splitChild? row27034Orientation.signs box27034_14_gram267_run0 0 0 4 6 (-141622774436083) false = box27034_14_gram267_left := by decide +kernel

private def box27034_14_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram267_run0 0 0 4 6 (-141622774436083) true).map Grid.toRows)
private def box27034_14_gram267_right : Option (Grid 12) := box27034_14_gram267_rightRows.map Grid.ofRows
private theorem box27034_14_gram267_right_eq : splitChild? row27034Orientation.signs box27034_14_gram267_run0 0 0 4 6 (-141622774436083) true = box27034_14_gram267_right := by decide +kernel

private def box27034_14_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram267_left.bind (run row27034Orientation.signs 9 0xb0949064906292b092b690b4b9649064b460))).map Grid.toRows)
private def box27034_14_gram268_run0 : Option (Grid 12) := box27034_14_gram268_run0Rows.map Grid.ofRows
private theorem box27034_14_gram268_run0_eq : (box27034_14_gram267_left.bind (run row27034Orientation.signs 9 0xb0949064906292b092b690b4b9649064b460)) = box27034_14_gram268_run0 := by decide +kernel

private theorem box27034_14_gram268_run : box27034_14_gram267_left.bind (run row27034Orientation.signs 9 0xb0949064906292b092b690b4b9649064b460) = box27034_14_gram268_run0 :=
  box27034_14_gram268_run0_eq

def box27034_14_gram268 : Tree 12 := .close 9 0xb0949064906292b092b690b4b9649064b460
private theorem box27034_14_gram268_checked : box27034_14_gram268.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram267_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram268_run (by decide +kernel)

private def box27034_14_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram267_right.bind (run row27034Orientation.signs 9 0x60949064906292b092b690b4b9649064b460))).map Grid.toRows)
private def box27034_14_gram269_run0 : Option (Grid 12) := box27034_14_gram269_run0Rows.map Grid.ofRows
private theorem box27034_14_gram269_run0_eq : (box27034_14_gram267_right.bind (run row27034Orientation.signs 9 0x60949064906292b092b690b4b9649064b460)) = box27034_14_gram269_run0 := by decide +kernel

private theorem box27034_14_gram269_run : box27034_14_gram267_right.bind (run row27034Orientation.signs 9 0x60949064906292b092b690b4b9649064b460) = box27034_14_gram269_run0 :=
  box27034_14_gram269_run0_eq

def box27034_14_gram269 : Tree 12 := .close 9 0x60949064906292b092b690b4b9649064b460
private theorem box27034_14_gram269_checked : box27034_14_gram269.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram267_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram269_run (by decide +kernel)

def box27034_14_gram267 : Tree 12 := .split 1 0xb260 4 6 (-141622774436083) box27034_14_gram268 box27034_14_gram269
private theorem box27034_14_gram267_checked : box27034_14_gram267.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram263_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram267_run box27034_14_gram267_left_eq box27034_14_gram267_right_eq box27034_14_gram268_checked box27034_14_gram269_checked

def box27034_14_gram263 : Tree 12 := .split 1 0xb410 0 6 (141622774436082) box27034_14_gram264 box27034_14_gram267
private theorem box27034_14_gram263_checked : box27034_14_gram263.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram262_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram263_run box27034_14_gram263_left_eq box27034_14_gram263_right_eq box27034_14_gram264_checked box27034_14_gram267_checked

private def box27034_14_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram262_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_14_gram270_run0 : Option (Grid 12) := box27034_14_gram270_run0Rows.map Grid.ofRows
private theorem box27034_14_gram270_run0_eq : (box27034_14_gram262_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_14_gram270_run0 := by decide +kernel

private theorem box27034_14_gram270_run : box27034_14_gram262_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_14_gram270_run0 :=
  box27034_14_gram270_run0_eq

private def box27034_14_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram270_run0 0 0 0 6 (141622774436082) false).map Grid.toRows)
private def box27034_14_gram270_left : Option (Grid 12) := box27034_14_gram270_leftRows.map Grid.ofRows
private theorem box27034_14_gram270_left_eq : splitChild? row27034Orientation.signs box27034_14_gram270_run0 0 0 0 6 (141622774436082) false = box27034_14_gram270_left := by decide +kernel

private def box27034_14_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram270_run0 0 0 0 6 (141622774436082) true).map Grid.toRows)
private def box27034_14_gram270_right : Option (Grid 12) := box27034_14_gram270_rightRows.map Grid.ofRows
private theorem box27034_14_gram270_right_eq : splitChild? row27034Orientation.signs box27034_14_gram270_run0 0 0 0 6 (141622774436082) true = box27034_14_gram270_right := by decide +kernel

private def box27034_14_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram270_left.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_14_gram271_run0 : Option (Grid 12) := box27034_14_gram271_run0Rows.map Grid.ofRows
private theorem box27034_14_gram271_run0_eq : (box27034_14_gram270_left.bind (run row27034Orientation.signs 1 0xb260)) = box27034_14_gram271_run0 := by decide +kernel

private theorem box27034_14_gram271_run : box27034_14_gram270_left.bind (run row27034Orientation.signs 1 0xb260) = box27034_14_gram271_run0 :=
  box27034_14_gram271_run0_eq

private def box27034_14_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram271_run0 0 0 4 6 (-141622774436083) false).map Grid.toRows)
private def box27034_14_gram271_left : Option (Grid 12) := box27034_14_gram271_leftRows.map Grid.ofRows
private theorem box27034_14_gram271_left_eq : splitChild? row27034Orientation.signs box27034_14_gram271_run0 0 0 4 6 (-141622774436083) false = box27034_14_gram271_left := by decide +kernel

private def box27034_14_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram271_run0 0 0 4 6 (-141622774436083) true).map Grid.toRows)
private def box27034_14_gram271_right : Option (Grid 12) := box27034_14_gram271_rightRows.map Grid.ofRows
private theorem box27034_14_gram271_right_eq : splitChild? row27034Orientation.signs box27034_14_gram271_run0 0 0 4 6 (-141622774436083) true = box27034_14_gram271_right := by decide +kernel

private def box27034_14_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram271_left.bind (run row27034Orientation.signs 8 0xb094b964906292b690b6b496b964b460))).map Grid.toRows)
private def box27034_14_gram272_run0 : Option (Grid 12) := box27034_14_gram272_run0Rows.map Grid.ofRows
private theorem box27034_14_gram272_run0_eq : (box27034_14_gram271_left.bind (run row27034Orientation.signs 8 0xb094b964906292b690b6b496b964b460)) = box27034_14_gram272_run0 := by decide +kernel

private theorem box27034_14_gram272_run : box27034_14_gram271_left.bind (run row27034Orientation.signs 8 0xb094b964906292b690b6b496b964b460) = box27034_14_gram272_run0 :=
  box27034_14_gram272_run0_eq

def box27034_14_gram272 : Tree 12 := .close 8 0xb094b964906292b690b6b496b964b460
private theorem box27034_14_gram272_checked : box27034_14_gram272.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram271_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram272_run (by decide +kernel)

private def box27034_14_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram271_right.bind (run row27034Orientation.signs 4 0x4296926442b0b460))).map Grid.toRows)
private def box27034_14_gram273_run0 : Option (Grid 12) := box27034_14_gram273_run0Rows.map Grid.ofRows
private theorem box27034_14_gram273_run0_eq : (box27034_14_gram271_right.bind (run row27034Orientation.signs 4 0x4296926442b0b460)) = box27034_14_gram273_run0 := by decide +kernel

private theorem box27034_14_gram273_run : box27034_14_gram271_right.bind (run row27034Orientation.signs 4 0x4296926442b0b460) = box27034_14_gram273_run0 :=
  box27034_14_gram273_run0_eq

def box27034_14_gram273 : Tree 12 := .close 4 0x4296926442b0b460
private theorem box27034_14_gram273_checked : box27034_14_gram273.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram271_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram273_run (by decide +kernel)

def box27034_14_gram271 : Tree 12 := .split 1 0xb260 4 6 (-141622774436083) box27034_14_gram272 box27034_14_gram273
private theorem box27034_14_gram271_checked : box27034_14_gram271.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram270_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram271_run box27034_14_gram271_left_eq box27034_14_gram271_right_eq box27034_14_gram272_checked box27034_14_gram273_checked

private def box27034_14_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram270_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_14_gram274_run0 : Option (Grid 12) := box27034_14_gram274_run0Rows.map Grid.ofRows
private theorem box27034_14_gram274_run0_eq : (box27034_14_gram270_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_14_gram274_run0 := by decide +kernel

private theorem box27034_14_gram274_run : box27034_14_gram270_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_14_gram274_run0 :=
  box27034_14_gram274_run0_eq

private def box27034_14_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram274_run0 0 0 4 6 (-141622774436083) false).map Grid.toRows)
private def box27034_14_gram274_left : Option (Grid 12) := box27034_14_gram274_leftRows.map Grid.ofRows
private theorem box27034_14_gram274_left_eq : splitChild? row27034Orientation.signs box27034_14_gram274_run0 0 0 4 6 (-141622774436083) false = box27034_14_gram274_left := by decide +kernel

private def box27034_14_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram274_run0 0 0 4 6 (-141622774436083) true).map Grid.toRows)
private def box27034_14_gram274_right : Option (Grid 12) := box27034_14_gram274_rightRows.map Grid.ofRows
private theorem box27034_14_gram274_right_eq : splitChild? row27034Orientation.signs box27034_14_gram274_run0 0 0 4 6 (-141622774436083) true = box27034_14_gram274_right := by decide +kernel

private def box27034_14_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram274_left.bind (run row27034Orientation.signs 8 0x429692b4b420429692b6b96442b0b460))).map Grid.toRows)
private def box27034_14_gram275_run0 : Option (Grid 12) := box27034_14_gram275_run0Rows.map Grid.ofRows
private theorem box27034_14_gram275_run0_eq : (box27034_14_gram274_left.bind (run row27034Orientation.signs 8 0x429692b4b420429692b6b96442b0b460)) = box27034_14_gram275_run0 := by decide +kernel

private theorem box27034_14_gram275_run : box27034_14_gram274_left.bind (run row27034Orientation.signs 8 0x429692b4b420429692b6b96442b0b460) = box27034_14_gram275_run0 :=
  box27034_14_gram275_run0_eq

def box27034_14_gram275 : Tree 12 := .close 8 0x429692b4b420429692b6b96442b0b460
private theorem box27034_14_gram275_checked : box27034_14_gram275.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram274_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram275_run (by decide +kernel)

private def box27034_14_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram274_right.bind (run row27034Orientation.signs 5 0x429692b6b96442b0b460))).map Grid.toRows)
private def box27034_14_gram276_run0 : Option (Grid 12) := box27034_14_gram276_run0Rows.map Grid.ofRows
private theorem box27034_14_gram276_run0_eq : (box27034_14_gram274_right.bind (run row27034Orientation.signs 5 0x429692b6b96442b0b460)) = box27034_14_gram276_run0 := by decide +kernel

private theorem box27034_14_gram276_run : box27034_14_gram274_right.bind (run row27034Orientation.signs 5 0x429692b6b96442b0b460) = box27034_14_gram276_run0 :=
  box27034_14_gram276_run0_eq

def box27034_14_gram276 : Tree 12 := .close 5 0x429692b6b96442b0b460
private theorem box27034_14_gram276_checked : box27034_14_gram276.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram274_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram276_run (by decide +kernel)

def box27034_14_gram274 : Tree 12 := .split 1 0xb260 4 6 (-141622774436083) box27034_14_gram275 box27034_14_gram276
private theorem box27034_14_gram274_checked : box27034_14_gram274.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram270_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram274_run box27034_14_gram274_left_eq box27034_14_gram274_right_eq box27034_14_gram275_checked box27034_14_gram276_checked

def box27034_14_gram270 : Tree 12 := .split 1 0xb410 0 6 (141622774436082) box27034_14_gram271 box27034_14_gram274
private theorem box27034_14_gram270_checked : box27034_14_gram270.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram262_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram270_run box27034_14_gram270_left_eq box27034_14_gram270_right_eq box27034_14_gram271_checked box27034_14_gram274_checked

def box27034_14_gram262 : Tree 12 := .split 0 0x0 0 11 (46717223721123) box27034_14_gram263 box27034_14_gram270
private theorem box27034_14_gram262_checked : box27034_14_gram262.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram250_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram262_run box27034_14_gram262_left_eq box27034_14_gram262_right_eq box27034_14_gram263_checked box27034_14_gram270_checked

def box27034_14_gram250 : Tree 12 := .split 1 0x9062 4 6 (-164191656871557) box27034_14_gram251 box27034_14_gram262
private theorem box27034_14_gram250_checked : box27034_14_gram250.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram249_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram250_run box27034_14_gram250_left_eq box27034_14_gram250_right_eq box27034_14_gram251_checked box27034_14_gram262_checked

private def box27034_14_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram249_right.bind (run row27034Orientation.signs 4 0x4261216061406120))).map Grid.toRows)
private def box27034_14_gram277_run0 : Option (Grid 12) := box27034_14_gram277_run0Rows.map Grid.ofRows
private theorem box27034_14_gram277_run0_eq : (box27034_14_gram249_right.bind (run row27034Orientation.signs 4 0x4261216061406120)) = box27034_14_gram277_run0 := by decide +kernel

private theorem box27034_14_gram277_run : box27034_14_gram249_right.bind (run row27034Orientation.signs 4 0x4261216061406120) = box27034_14_gram277_run0 :=
  box27034_14_gram277_run0_eq

private def box27034_14_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram277_run0 0 0 4 6 (-164191656871557) false).map Grid.toRows)
private def box27034_14_gram277_left : Option (Grid 12) := box27034_14_gram277_leftRows.map Grid.ofRows
private theorem box27034_14_gram277_left_eq : splitChild? row27034Orientation.signs box27034_14_gram277_run0 0 0 4 6 (-164191656871557) false = box27034_14_gram277_left := by decide +kernel

private def box27034_14_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram277_run0 0 0 4 6 (-164191656871557) true).map Grid.toRows)
private def box27034_14_gram277_right : Option (Grid 12) := box27034_14_gram277_rightRows.map Grid.ofRows
private theorem box27034_14_gram277_right_eq : splitChild? row27034Orientation.signs box27034_14_gram277_run0 0 0 4 6 (-164191656871557) true = box27034_14_gram277_right := by decide +kernel

private def box27034_14_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram277_left.bind (run row27034Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27034_14_gram278_run0 : Option (Grid 12) := box27034_14_gram278_run0Rows.map Grid.ofRows
private theorem box27034_14_gram278_run0_eq : (box27034_14_gram277_left.bind (run row27034Orientation.signs 1 0x6041)) = box27034_14_gram278_run0 := by decide +kernel

private theorem box27034_14_gram278_run : box27034_14_gram277_left.bind (run row27034Orientation.signs 1 0x6041) = box27034_14_gram278_run0 :=
  box27034_14_gram278_run0_eq

def box27034_14_gram278 : Tree 12 := .close 1 0x6041
private theorem box27034_14_gram278_checked : box27034_14_gram278.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram277_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram278_run (by decide +kernel)

private theorem box27034_14_gram279_run : box27034_14_gram277_right.bind (run row27034Orientation.signs 0 0x0) = box27034_14_gram277_right :=
  run_from_zero row27034Orientation.signs 0 box27034_14_gram277_right

private def box27034_14_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram277_right 0 0 0 6 (186760539307031) false).map Grid.toRows)
private def box27034_14_gram279_left : Option (Grid 12) := box27034_14_gram279_leftRows.map Grid.ofRows
private theorem box27034_14_gram279_left_eq : splitChild? row27034Orientation.signs box27034_14_gram277_right 0 0 0 6 (186760539307031) false = box27034_14_gram279_left := by decide +kernel

private def box27034_14_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram277_right 0 0 0 6 (186760539307031) true).map Grid.toRows)
private def box27034_14_gram279_right : Option (Grid 12) := box27034_14_gram279_rightRows.map Grid.ofRows
private theorem box27034_14_gram279_right_eq : splitChild? row27034Orientation.signs box27034_14_gram277_right 0 0 0 6 (186760539307031) true = box27034_14_gram279_right := by decide +kernel

private def box27034_14_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram279_left.bind (run row27034Orientation.signs 9 0xb260b06242b0b260b4103210b06221606140))).map Grid.toRows)
private def box27034_14_gram280_run0 : Option (Grid 12) := box27034_14_gram280_run0Rows.map Grid.ofRows
private theorem box27034_14_gram280_run0_eq : (box27034_14_gram279_left.bind (run row27034Orientation.signs 9 0xb260b06242b0b260b4103210b06221606140)) = box27034_14_gram280_run0 := by decide +kernel

private theorem box27034_14_gram280_run : box27034_14_gram279_left.bind (run row27034Orientation.signs 9 0xb260b06242b0b260b4103210b06221606140) = box27034_14_gram280_run0 :=
  box27034_14_gram280_run0_eq

private def box27034_14_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram280_run0 0 0 4 6 (-141622774436083) false).map Grid.toRows)
private def box27034_14_gram280_left : Option (Grid 12) := box27034_14_gram280_leftRows.map Grid.ofRows
private theorem box27034_14_gram280_left_eq : splitChild? row27034Orientation.signs box27034_14_gram280_run0 0 0 4 6 (-141622774436083) false = box27034_14_gram280_left := by decide +kernel

private def box27034_14_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram280_run0 0 0 4 6 (-141622774436083) true).map Grid.toRows)
private def box27034_14_gram280_right : Option (Grid 12) := box27034_14_gram280_rightRows.map Grid.ofRows
private theorem box27034_14_gram280_right_eq : splitChild? row27034Orientation.signs box27034_14_gram280_run0 0 0 4 6 (-141622774436083) true = box27034_14_gram280_right := by decide +kernel

private def box27034_14_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram280_left.bind (run row27034Orientation.signs 25 0x423032104296329692b4b964b2614231b1402140b420b41042969364b062b261b140321092b66394b964b460216063406140))).map Grid.toRows)
private def box27034_14_gram281_run0 : Option (Grid 12) := box27034_14_gram281_run0Rows.map Grid.ofRows
private theorem box27034_14_gram281_run0_eq : (box27034_14_gram280_left.bind (run row27034Orientation.signs 25 0x423032104296329692b4b964b2614231b1402140b420b41042969364b062b261b140321092b66394b964b460216063406140)) = box27034_14_gram281_run0 := by decide +kernel

private theorem box27034_14_gram281_run : box27034_14_gram280_left.bind (run row27034Orientation.signs 25 0x423032104296329692b4b964b2614231b1402140b420b41042969364b062b261b140321092b66394b964b460216063406140) = box27034_14_gram281_run0 :=
  box27034_14_gram281_run0_eq

def box27034_14_gram281 : Tree 12 := .close 25 0x423032104296329692b4b964b2614231b1402140b420b41042969364b062b261b140321092b66394b964b460216063406140
private theorem box27034_14_gram281_checked : box27034_14_gram281.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram280_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram281_run (by decide +kernel)

private def box27034_14_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram280_right.bind (run row27034Orientation.signs 14 0x6420429692b4b964b261b1402140b420429692319143936442606340))).map Grid.toRows)
private def box27034_14_gram282_run0 : Option (Grid 12) := box27034_14_gram282_run0Rows.map Grid.ofRows
private theorem box27034_14_gram282_run0_eq : (box27034_14_gram280_right.bind (run row27034Orientation.signs 14 0x6420429692b4b964b261b1402140b420429692319143936442606340)) = box27034_14_gram282_run0 := by decide +kernel

private theorem box27034_14_gram282_run : box27034_14_gram280_right.bind (run row27034Orientation.signs 14 0x6420429692b4b964b261b1402140b420429692319143936442606340) = box27034_14_gram282_run0 :=
  box27034_14_gram282_run0_eq

def box27034_14_gram282 : Tree 12 := .close 14 0x6420429692b4b964b261b1402140b420429692319143936442606340
private theorem box27034_14_gram282_checked : box27034_14_gram282.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram280_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram282_run (by decide +kernel)

def box27034_14_gram280 : Tree 12 := .split 9 0xb260b06242b0b260b4103210b06221606140 4 6 (-141622774436083) box27034_14_gram281 box27034_14_gram282
private theorem box27034_14_gram280_checked : box27034_14_gram280.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram279_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram280_run box27034_14_gram280_left_eq box27034_14_gram280_right_eq box27034_14_gram281_checked box27034_14_gram282_checked

private def box27034_14_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram279_right.bind (run row27034Orientation.signs 15 0x429692b4b96442b0b460b260b410641060b2b062b261b160216061406120))).map Grid.toRows)
private def box27034_14_gram283_run0 : Option (Grid 12) := box27034_14_gram283_run0Rows.map Grid.ofRows
private theorem box27034_14_gram283_run0_eq : (box27034_14_gram279_right.bind (run row27034Orientation.signs 15 0x429692b4b96442b0b460b260b410641060b2b062b261b160216061406120)) = box27034_14_gram283_run0 := by decide +kernel

private theorem box27034_14_gram283_run : box27034_14_gram279_right.bind (run row27034Orientation.signs 15 0x429692b4b96442b0b460b260b410641060b2b062b261b160216061406120) = box27034_14_gram283_run0 :=
  box27034_14_gram283_run0_eq

def box27034_14_gram283 : Tree 12 := .close 15 0x429692b4b96442b0b460b260b410641060b2b062b261b160216061406120
private theorem box27034_14_gram283_checked : box27034_14_gram283.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram279_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram283_run (by decide +kernel)

def box27034_14_gram279 : Tree 12 := .split 0 0x0 0 6 (186760539307031) box27034_14_gram280 box27034_14_gram283
private theorem box27034_14_gram279_checked : box27034_14_gram279.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram277_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram279_run box27034_14_gram279_left_eq box27034_14_gram279_right_eq box27034_14_gram280_checked box27034_14_gram283_checked

def box27034_14_gram277 : Tree 12 := .split 4 0x4261216061406120 4 6 (-164191656871557) box27034_14_gram278 box27034_14_gram279
private theorem box27034_14_gram277_checked : box27034_14_gram277.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram249_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram277_run box27034_14_gram277_left_eq box27034_14_gram277_right_eq box27034_14_gram278_checked box27034_14_gram279_checked

def box27034_14_gram249 : Tree 12 := .split 0 0x0 0 6 (164191656871557) box27034_14_gram250 box27034_14_gram277
private theorem box27034_14_gram249_checked : box27034_14_gram249.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram248_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram249_run box27034_14_gram249_left_eq box27034_14_gram249_right_eq box27034_14_gram250_checked box27034_14_gram277_checked

private theorem box27034_14_gram284_run : box27034_14_gram248_right.bind (run row27034Orientation.signs 0 0x0) = box27034_14_gram248_right :=
  run_from_zero row27034Orientation.signs 0 box27034_14_gram248_right

private def box27034_14_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram248_right 0 0 0 6 (164191656871557) false).map Grid.toRows)
private def box27034_14_gram284_left : Option (Grid 12) := box27034_14_gram284_leftRows.map Grid.ofRows
private theorem box27034_14_gram284_left_eq : splitChild? row27034Orientation.signs box27034_14_gram248_right 0 0 0 6 (164191656871557) false = box27034_14_gram284_left := by decide +kernel

private def box27034_14_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram248_right 0 0 0 6 (164191656871557) true).map Grid.toRows)
private def box27034_14_gram284_right : Option (Grid 12) := box27034_14_gram284_rightRows.map Grid.ofRows
private theorem box27034_14_gram284_right_eq : splitChild? row27034Orientation.signs box27034_14_gram248_right 0 0 0 6 (164191656871557) true = box27034_14_gram284_right := by decide +kernel

private theorem box27034_14_gram285_run : box27034_14_gram284_left.bind (run row27034Orientation.signs 0 0x0) = box27034_14_gram284_left :=
  run_from_zero row27034Orientation.signs 0 box27034_14_gram284_left

private def box27034_14_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram284_left 0 0 4 6 (-164191656871557) false).map Grid.toRows)
private def box27034_14_gram285_left : Option (Grid 12) := box27034_14_gram285_leftRows.map Grid.ofRows
private theorem box27034_14_gram285_left_eq : splitChild? row27034Orientation.signs box27034_14_gram284_left 0 0 4 6 (-164191656871557) false = box27034_14_gram285_left := by decide +kernel

private def box27034_14_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram284_left 0 0 4 6 (-164191656871557) true).map Grid.toRows)
private def box27034_14_gram285_right : Option (Grid 12) := box27034_14_gram285_rightRows.map Grid.ofRows
private theorem box27034_14_gram285_right_eq : splitChild? row27034Orientation.signs box27034_14_gram284_left 0 0 4 6 (-164191656871557) true = box27034_14_gram285_right := by decide +kernel

private def box27034_14_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram285_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_14_gram286_run0 : Option (Grid 12) := box27034_14_gram286_run0Rows.map Grid.ofRows
private theorem box27034_14_gram286_run0_eq : (box27034_14_gram285_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_14_gram286_run0 := by decide +kernel

private theorem box27034_14_gram286_run : box27034_14_gram285_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_14_gram286_run0 :=
  box27034_14_gram286_run0_eq

private def box27034_14_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram286_run0 0 0 0 11 (93177851727232) false).map Grid.toRows)
private def box27034_14_gram286_left : Option (Grid 12) := box27034_14_gram286_leftRows.map Grid.ofRows
private theorem box27034_14_gram286_left_eq : splitChild? row27034Orientation.signs box27034_14_gram286_run0 0 0 0 11 (93177851727232) false = box27034_14_gram286_left := by decide +kernel

private def box27034_14_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram286_run0 0 0 0 11 (93177851727232) true).map Grid.toRows)
private def box27034_14_gram286_right : Option (Grid 12) := box27034_14_gram286_rightRows.map Grid.ofRows
private theorem box27034_14_gram286_right_eq : splitChild? row27034Orientation.signs box27034_14_gram286_run0 0 0 0 11 (93177851727232) true = box27034_14_gram286_right := by decide +kernel

private def box27034_14_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram286_left.bind (run row27034Orientation.signs 3 0xb310b140b410))).map Grid.toRows)
private def box27034_14_gram287_run0 : Option (Grid 12) := box27034_14_gram287_run0Rows.map Grid.ofRows
private theorem box27034_14_gram287_run0_eq : (box27034_14_gram286_left.bind (run row27034Orientation.signs 3 0xb310b140b410)) = box27034_14_gram287_run0 := by decide +kernel

private theorem box27034_14_gram287_run : box27034_14_gram286_left.bind (run row27034Orientation.signs 3 0xb310b140b410) = box27034_14_gram287_run0 :=
  box27034_14_gram287_run0_eq

private def box27034_14_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram287_run0 0 0 0 6 (141622774436082) false).map Grid.toRows)
private def box27034_14_gram287_left : Option (Grid 12) := box27034_14_gram287_leftRows.map Grid.ofRows
private theorem box27034_14_gram287_left_eq : splitChild? row27034Orientation.signs box27034_14_gram287_run0 0 0 0 6 (141622774436082) false = box27034_14_gram287_left := by decide +kernel

private def box27034_14_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram287_run0 0 0 0 6 (141622774436082) true).map Grid.toRows)
private def box27034_14_gram287_right : Option (Grid 12) := box27034_14_gram287_rightRows.map Grid.ofRows
private theorem box27034_14_gram287_right_eq : splitChild? row27034Orientation.signs box27034_14_gram287_run0 0 0 0 6 (141622774436082) true = box27034_14_gram287_right := by decide +kernel

private def box27034_14_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram287_left.bind (run row27034Orientation.signs 6 0x42313210936421b0b2606340))).map Grid.toRows)
private def box27034_14_gram288_run0 : Option (Grid 12) := box27034_14_gram288_run0Rows.map Grid.ofRows
private theorem box27034_14_gram288_run0_eq : (box27034_14_gram287_left.bind (run row27034Orientation.signs 6 0x42313210936421b0b2606340)) = box27034_14_gram288_run0 := by decide +kernel

private theorem box27034_14_gram288_run : box27034_14_gram287_left.bind (run row27034Orientation.signs 6 0x42313210936421b0b2606340) = box27034_14_gram288_run0 :=
  box27034_14_gram288_run0_eq

private def box27034_14_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram288_run0 0 0 4 6 (-186760539307032) false).map Grid.toRows)
private def box27034_14_gram288_left : Option (Grid 12) := box27034_14_gram288_leftRows.map Grid.ofRows
private theorem box27034_14_gram288_left_eq : splitChild? row27034Orientation.signs box27034_14_gram288_run0 0 0 4 6 (-186760539307032) false = box27034_14_gram288_left := by decide +kernel

private def box27034_14_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram288_run0 0 0 4 6 (-186760539307032) true).map Grid.toRows)
private def box27034_14_gram288_right : Option (Grid 12) := box27034_14_gram288_rightRows.map Grid.ofRows
private theorem box27034_14_gram288_right_eq : splitChild? row27034Orientation.signs box27034_14_gram288_run0 0 0 4 6 (-186760539307032) true = box27034_14_gram288_right := by decide +kernel

private def box27034_14_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram288_left.bind (run row27034Orientation.signs 15 0x3194916292b0b9639063906221b0b14092b6b49663949364b96363406140))).map Grid.toRows)
private def box27034_14_gram289_run0 : Option (Grid 12) := box27034_14_gram289_run0Rows.map Grid.ofRows
private theorem box27034_14_gram289_run0_eq : (box27034_14_gram288_left.bind (run row27034Orientation.signs 15 0x3194916292b0b9639063906221b0b14092b6b49663949364b96363406140)) = box27034_14_gram289_run0 := by decide +kernel

private theorem box27034_14_gram289_run : box27034_14_gram288_left.bind (run row27034Orientation.signs 15 0x3194916292b0b9639063906221b0b14092b6b49663949364b96363406140) = box27034_14_gram289_run0 :=
  box27034_14_gram289_run0_eq

def box27034_14_gram289 : Tree 12 := .close 15 0x3194916292b0b9639063906221b0b14092b6b49663949364b96363406140
private theorem box27034_14_gram289_checked : box27034_14_gram289.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram288_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram289_run (by decide +kernel)

private def box27034_14_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram288_right.bind (run row27034Orientation.signs 8 0x62406420429692b3b963936442606340))).map Grid.toRows)
private def box27034_14_gram290_run0 : Option (Grid 12) := box27034_14_gram290_run0Rows.map Grid.ofRows
private theorem box27034_14_gram290_run0_eq : (box27034_14_gram288_right.bind (run row27034Orientation.signs 8 0x62406420429692b3b963936442606340)) = box27034_14_gram290_run0 := by decide +kernel

private theorem box27034_14_gram290_run : box27034_14_gram288_right.bind (run row27034Orientation.signs 8 0x62406420429692b3b963936442606340) = box27034_14_gram290_run0 :=
  box27034_14_gram290_run0_eq

def box27034_14_gram290 : Tree 12 := .close 8 0x62406420429692b3b963936442606340
private theorem box27034_14_gram290_checked : box27034_14_gram290.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram288_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram290_run (by decide +kernel)

def box27034_14_gram288 : Tree 12 := .split 6 0x42313210936421b0b2606340 4 6 (-186760539307032) box27034_14_gram289 box27034_14_gram290
private theorem box27034_14_gram288_checked : box27034_14_gram288.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram287_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram288_run box27034_14_gram288_left_eq box27034_14_gram288_right_eq box27034_14_gram289_checked box27034_14_gram290_checked

private def box27034_14_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram287_right.bind (run row27034Orientation.signs 32 0x9143936291429241423163213240214042303210429692b49162324142312140429692b4b4904296906292b0b96390639143906292b69364b963423163103210936421b0b260634061406120))).map Grid.toRows)
private def box27034_14_gram291_run0 : Option (Grid 12) := box27034_14_gram291_run0Rows.map Grid.ofRows
private theorem box27034_14_gram291_run0_eq : (box27034_14_gram287_right.bind (run row27034Orientation.signs 32 0x9143936291429241423163213240214042303210429692b49162324142312140429692b4b4904296906292b0b96390639143906292b69364b963423163103210936421b0b260634061406120)) = box27034_14_gram291_run0 := by decide +kernel

private def box27034_14_gram291_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram291_run0.bind (run row27034Orientation.signs 6 0x914393629142924142316321))).map Grid.toRows)
private def box27034_14_gram291_run32 : Option (Grid 12) := box27034_14_gram291_run32Rows.map Grid.ofRows
private theorem box27034_14_gram291_run32_eq : (box27034_14_gram291_run0.bind (run row27034Orientation.signs 6 0x914393629142924142316321)) = box27034_14_gram291_run32 := by decide +kernel

private theorem box27034_14_gram291_run : box27034_14_gram287_right.bind (run row27034Orientation.signs 38 0x9143936291429241423163213240214042303210429692b49162324142312140429692b4b4904296906292b0b96390639143906292b69364b963423163103210936421b0b260634061406120) = box27034_14_gram291_run32 :=
  run_from_eq row27034Orientation.signs 32 6 0x9143936291429241423163213240214042303210429692b49162324142312140429692b4b4904296906292b0b96390639143906292b69364b963423163103210936421b0b260634061406120 box27034_14_gram291_run0_eq (box27034_14_gram291_run32_eq)

def box27034_14_gram291 : Tree 12 := .close 38 0x9143936291429241423163213240214042303210429692b49162324142312140429692b4b4904296906292b0b96390639143906292b69364b963423163103210936421b0b260634061406120
private theorem box27034_14_gram291_checked : box27034_14_gram291.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram287_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram291_run (by decide +kernel)

def box27034_14_gram287 : Tree 12 := .split 3 0xb310b140b410 0 6 (141622774436082) box27034_14_gram288 box27034_14_gram291
private theorem box27034_14_gram287_checked : box27034_14_gram287.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram286_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram287_run box27034_14_gram287_left_eq box27034_14_gram287_right_eq box27034_14_gram288_checked box27034_14_gram291_checked

private def box27034_14_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram286_right.bind (run row27034Orientation.signs 1 0xb140))).map Grid.toRows)
private def box27034_14_gram292_run0 : Option (Grid 12) := box27034_14_gram292_run0Rows.map Grid.ofRows
private theorem box27034_14_gram292_run0_eq : (box27034_14_gram286_right.bind (run row27034Orientation.signs 1 0xb140)) = box27034_14_gram292_run0 := by decide +kernel

private theorem box27034_14_gram292_run : box27034_14_gram286_right.bind (run row27034Orientation.signs 1 0xb140) = box27034_14_gram292_run0 :=
  box27034_14_gram292_run0_eq

private def box27034_14_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram292_run0 0 0 0 6 (141622774436082) false).map Grid.toRows)
private def box27034_14_gram292_left : Option (Grid 12) := box27034_14_gram292_leftRows.map Grid.ofRows
private theorem box27034_14_gram292_left_eq : splitChild? row27034Orientation.signs box27034_14_gram292_run0 0 0 0 6 (141622774436082) false = box27034_14_gram292_left := by decide +kernel

private def box27034_14_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram292_run0 0 0 0 6 (141622774436082) true).map Grid.toRows)
private def box27034_14_gram292_right : Option (Grid 12) := box27034_14_gram292_rightRows.map Grid.ofRows
private theorem box27034_14_gram292_right_eq : splitChild? row27034Orientation.signs box27034_14_gram292_run0 0 0 0 6 (141622774436082) true = box27034_14_gram292_right := by decide +kernel

private def box27034_14_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram292_left.bind (run row27034Orientation.signs 9 0x4231b3103210429621b0b1209364b2606340))).map Grid.toRows)
private def box27034_14_gram293_run0 : Option (Grid 12) := box27034_14_gram293_run0Rows.map Grid.ofRows
private theorem box27034_14_gram293_run0_eq : (box27034_14_gram292_left.bind (run row27034Orientation.signs 9 0x4231b3103210429621b0b1209364b2606340)) = box27034_14_gram293_run0 := by decide +kernel

private theorem box27034_14_gram293_run : box27034_14_gram292_left.bind (run row27034Orientation.signs 9 0x4231b3103210429621b0b1209364b2606340) = box27034_14_gram293_run0 :=
  box27034_14_gram293_run0_eq

private def box27034_14_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram293_run0 0 0 4 6 (-186760539307032) false).map Grid.toRows)
private def box27034_14_gram293_left : Option (Grid 12) := box27034_14_gram293_leftRows.map Grid.ofRows
private theorem box27034_14_gram293_left_eq : splitChild? row27034Orientation.signs box27034_14_gram293_run0 0 0 4 6 (-186760539307032) false = box27034_14_gram293_left := by decide +kernel

private def box27034_14_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram293_run0 0 0 4 6 (-186760539307032) true).map Grid.toRows)
private def box27034_14_gram293_right : Option (Grid 12) := box27034_14_gram293_rightRows.map Grid.ofRows
private theorem box27034_14_gram293_right_eq : splitChild? row27034Orientation.signs box27034_14_gram293_run0 0 0 4 6 (-186760539307032) true = box27034_14_gram293_right := by decide +kernel

private def box27034_14_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram293_left.bind (run row27034Orientation.signs 21 0x3194916292b02140429692b492b3b963b46390639062423121b0b14092b6b49663949364b96363406140))).map Grid.toRows)
private def box27034_14_gram294_run0 : Option (Grid 12) := box27034_14_gram294_run0Rows.map Grid.ofRows
private theorem box27034_14_gram294_run0_eq : (box27034_14_gram293_left.bind (run row27034Orientation.signs 21 0x3194916292b02140429692b492b3b963b46390639062423121b0b14092b6b49663949364b96363406140)) = box27034_14_gram294_run0 := by decide +kernel

private theorem box27034_14_gram294_run : box27034_14_gram293_left.bind (run row27034Orientation.signs 21 0x3194916292b02140429692b492b3b963b46390639062423121b0b14092b6b49663949364b96363406140) = box27034_14_gram294_run0 :=
  box27034_14_gram294_run0_eq

def box27034_14_gram294 : Tree 12 := .close 21 0x3194916292b02140429692b492b3b963b46390639062423121b0b14092b6b49663949364b96363406140
private theorem box27034_14_gram294_checked : box27034_14_gram294.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram293_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram294_run (by decide +kernel)

private def box27034_14_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram293_right.bind (run row27034Orientation.signs 8 0x32404296329692b3b963936442606340))).map Grid.toRows)
private def box27034_14_gram295_run0 : Option (Grid 12) := box27034_14_gram295_run0Rows.map Grid.ofRows
private theorem box27034_14_gram295_run0_eq : (box27034_14_gram293_right.bind (run row27034Orientation.signs 8 0x32404296329692b3b963936442606340)) = box27034_14_gram295_run0 := by decide +kernel

private theorem box27034_14_gram295_run : box27034_14_gram293_right.bind (run row27034Orientation.signs 8 0x32404296329692b3b963936442606340) = box27034_14_gram295_run0 :=
  box27034_14_gram295_run0_eq

def box27034_14_gram295 : Tree 12 := .close 8 0x32404296329692b3b963936442606340
private theorem box27034_14_gram295_checked : box27034_14_gram295.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram293_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram295_run (by decide +kernel)

def box27034_14_gram293 : Tree 12 := .split 9 0x4231b3103210429621b0b1209364b2606340 4 6 (-186760539307032) box27034_14_gram294 box27034_14_gram295
private theorem box27034_14_gram293_checked : box27034_14_gram293.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram292_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram293_run box27034_14_gram293_left_eq box27034_14_gram293_right_eq box27034_14_gram294_checked box27034_14_gram295_checked

private def box27034_14_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram292_right.bind (run row27034Orientation.signs 32 0x9143936291429241423163213240214042303210429692b49162324142312140429692b4b96391434231b410b31032104296936492b3b96321b0b120b31063103210936421b0b260b160634061406120))).map Grid.toRows)
private def box27034_14_gram296_run0 : Option (Grid 12) := box27034_14_gram296_run0Rows.map Grid.ofRows
private theorem box27034_14_gram296_run0_eq : (box27034_14_gram292_right.bind (run row27034Orientation.signs 32 0x9143936291429241423163213240214042303210429692b49162324142312140429692b4b96391434231b410b31032104296936492b3b96321b0b120b31063103210936421b0b260b160634061406120)) = box27034_14_gram296_run0 := by decide +kernel

private def box27034_14_gram296_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram296_run0.bind (run row27034Orientation.signs 8 0x91439362914292414231632132402140))).map Grid.toRows)
private def box27034_14_gram296_run32 : Option (Grid 12) := box27034_14_gram296_run32Rows.map Grid.ofRows
private theorem box27034_14_gram296_run32_eq : (box27034_14_gram296_run0.bind (run row27034Orientation.signs 8 0x91439362914292414231632132402140)) = box27034_14_gram296_run32 := by decide +kernel

private theorem box27034_14_gram296_run : box27034_14_gram292_right.bind (run row27034Orientation.signs 40 0x9143936291429241423163213240214042303210429692b49162324142312140429692b4b96391434231b410b31032104296936492b3b96321b0b120b31063103210936421b0b260b160634061406120) = box27034_14_gram296_run32 :=
  run_from_eq row27034Orientation.signs 32 8 0x9143936291429241423163213240214042303210429692b49162324142312140429692b4b96391434231b410b31032104296936492b3b96321b0b120b31063103210936421b0b260b160634061406120 box27034_14_gram296_run0_eq (box27034_14_gram296_run32_eq)

def box27034_14_gram296 : Tree 12 := .close 40 0x9143936291429241423163213240214042303210429692b49162324142312140429692b4b96391434231b410b31032104296936492b3b96321b0b120b31063103210936421b0b260b160634061406120
private theorem box27034_14_gram296_checked : box27034_14_gram296.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram292_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram296_run (by decide +kernel)

def box27034_14_gram292 : Tree 12 := .split 1 0xb140 0 6 (141622774436082) box27034_14_gram293 box27034_14_gram296
private theorem box27034_14_gram292_checked : box27034_14_gram292.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram286_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram292_run box27034_14_gram292_left_eq box27034_14_gram292_right_eq box27034_14_gram293_checked box27034_14_gram296_checked

def box27034_14_gram286 : Tree 12 := .split 2 0xb4966394 0 11 (93177851727232) box27034_14_gram287 box27034_14_gram292
private theorem box27034_14_gram286_checked : box27034_14_gram286.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram285_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram286_run box27034_14_gram286_left_eq box27034_14_gram286_right_eq box27034_14_gram287_checked box27034_14_gram292_checked

private theorem box27034_14_gram297_run : box27034_14_gram285_right.bind (run row27034Orientation.signs 0 0x0) = box27034_14_gram285_right :=
  run_from_zero row27034Orientation.signs 0 box27034_14_gram285_right

private def box27034_14_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram285_right 0 0 0 11 (93177851727232) false).map Grid.toRows)
private def box27034_14_gram297_left : Option (Grid 12) := box27034_14_gram297_leftRows.map Grid.ofRows
private theorem box27034_14_gram297_left_eq : splitChild? row27034Orientation.signs box27034_14_gram285_right 0 0 0 11 (93177851727232) false = box27034_14_gram297_left := by decide +kernel

private def box27034_14_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram285_right 0 0 0 11 (93177851727232) true).map Grid.toRows)
private def box27034_14_gram297_right : Option (Grid 12) := box27034_14_gram297_rightRows.map Grid.ofRows
private theorem box27034_14_gram297_right_eq : splitChild? row27034Orientation.signs box27034_14_gram285_right 0 0 0 11 (93177851727232) true = box27034_14_gram297_right := by decide +kernel

private def box27034_14_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram297_left.bind (run row27034Orientation.signs 5 0x421021b0b260b410b310))).map Grid.toRows)
private def box27034_14_gram298_run0 : Option (Grid 12) := box27034_14_gram298_run0Rows.map Grid.ofRows
private theorem box27034_14_gram298_run0_eq : (box27034_14_gram297_left.bind (run row27034Orientation.signs 5 0x421021b0b260b410b310)) = box27034_14_gram298_run0 := by decide +kernel

private theorem box27034_14_gram298_run : box27034_14_gram297_left.bind (run row27034Orientation.signs 5 0x421021b0b260b410b310) = box27034_14_gram298_run0 :=
  box27034_14_gram298_run0_eq

private def box27034_14_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram298_run0 0 0 0 6 (141622774436082) false).map Grid.toRows)
private def box27034_14_gram298_left : Option (Grid 12) := box27034_14_gram298_leftRows.map Grid.ofRows
private theorem box27034_14_gram298_left_eq : splitChild? row27034Orientation.signs box27034_14_gram298_run0 0 0 0 6 (141622774436082) false = box27034_14_gram298_left := by decide +kernel

private def box27034_14_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram298_run0 0 0 0 6 (141622774436082) true).map Grid.toRows)
private def box27034_14_gram298_right : Option (Grid 12) := box27034_14_gram298_rightRows.map Grid.ofRows
private theorem box27034_14_gram298_right_eq : splitChild? row27034Orientation.signs box27034_14_gram298_run0 0 0 0 6 (141622774436082) true = box27034_14_gram298_right := by decide +kernel

private def box27034_14_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram298_left.bind (run row27034Orientation.signs 2 0x90b6b260))).map Grid.toRows)
private def box27034_14_gram299_run0 : Option (Grid 12) := box27034_14_gram299_run0Rows.map Grid.ofRows
private theorem box27034_14_gram299_run0_eq : (box27034_14_gram298_left.bind (run row27034Orientation.signs 2 0x90b6b260)) = box27034_14_gram299_run0 := by decide +kernel

private theorem box27034_14_gram299_run : box27034_14_gram298_left.bind (run row27034Orientation.signs 2 0x90b6b260) = box27034_14_gram299_run0 :=
  box27034_14_gram299_run0_eq

private def box27034_14_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram299_run0 0 0 4 6 (-141622774436083) false).map Grid.toRows)
private def box27034_14_gram299_left : Option (Grid 12) := box27034_14_gram299_leftRows.map Grid.ofRows
private theorem box27034_14_gram299_left_eq : splitChild? row27034Orientation.signs box27034_14_gram299_run0 0 0 4 6 (-141622774436083) false = box27034_14_gram299_left := by decide +kernel

private def box27034_14_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram299_run0 0 0 4 6 (-141622774436083) true).map Grid.toRows)
private def box27034_14_gram299_right : Option (Grid 12) := box27034_14_gram299_rightRows.map Grid.ofRows
private theorem box27034_14_gram299_right_eq : splitChild? row27034Orientation.signs box27034_14_gram299_run0 0 0 4 6 (-141622774436083) true = box27034_14_gram299_right := by decide +kernel

private def box27034_14_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram299_left.bind (run row27034Orientation.signs 14 0x429692b4b96492b3b963b34032406310b496936442b0b46063406140))).map Grid.toRows)
private def box27034_14_gram300_run0 : Option (Grid 12) := box27034_14_gram300_run0Rows.map Grid.ofRows
private theorem box27034_14_gram300_run0_eq : (box27034_14_gram299_left.bind (run row27034Orientation.signs 14 0x429692b4b96492b3b963b34032406310b496936442b0b46063406140)) = box27034_14_gram300_run0 := by decide +kernel

private theorem box27034_14_gram300_run : box27034_14_gram299_left.bind (run row27034Orientation.signs 14 0x429692b4b96492b3b963b34032406310b496936442b0b46063406140) = box27034_14_gram300_run0 :=
  box27034_14_gram300_run0_eq

def box27034_14_gram300 : Tree 12 := .close 14 0x429692b4b96492b3b963b34032406310b496936442b0b46063406140
private theorem box27034_14_gram300_checked : box27034_14_gram300.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram299_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram300_run (by decide +kernel)

private def box27034_14_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram299_right.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460))).map Grid.toRows)
private def box27034_14_gram301_run0 : Option (Grid 12) := box27034_14_gram301_run0Rows.map Grid.ofRows
private theorem box27034_14_gram301_run0_eq : (box27034_14_gram299_right.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460)) = box27034_14_gram301_run0 := by decide +kernel

private theorem box27034_14_gram301_run : box27034_14_gram299_right.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460) = box27034_14_gram301_run0 :=
  box27034_14_gram301_run0_eq

def box27034_14_gram301 : Tree 12 := .close 6 0xb960b92092b690b4b964b460
private theorem box27034_14_gram301_checked : box27034_14_gram301.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram299_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram301_run (by decide +kernel)

def box27034_14_gram299 : Tree 12 := .split 2 0x90b6b260 4 6 (-141622774436083) box27034_14_gram300 box27034_14_gram301
private theorem box27034_14_gram299_checked : box27034_14_gram299.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram298_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram299_run box27034_14_gram299_left_eq box27034_14_gram299_right_eq box27034_14_gram300_checked box27034_14_gram301_checked

private def box27034_14_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram298_right.bind (run row27034Orientation.signs 2 0x42b0b260))).map Grid.toRows)
private def box27034_14_gram302_run0 : Option (Grid 12) := box27034_14_gram302_run0Rows.map Grid.ofRows
private theorem box27034_14_gram302_run0_eq : (box27034_14_gram298_right.bind (run row27034Orientation.signs 2 0x42b0b260)) = box27034_14_gram302_run0 := by decide +kernel

private theorem box27034_14_gram302_run : box27034_14_gram298_right.bind (run row27034Orientation.signs 2 0x42b0b260) = box27034_14_gram302_run0 :=
  box27034_14_gram302_run0_eq

private def box27034_14_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram302_run0 0 0 4 6 (-141622774436083) false).map Grid.toRows)
private def box27034_14_gram302_left : Option (Grid 12) := box27034_14_gram302_leftRows.map Grid.ofRows
private theorem box27034_14_gram302_left_eq : splitChild? row27034Orientation.signs box27034_14_gram302_run0 0 0 4 6 (-141622774436083) false = box27034_14_gram302_left := by decide +kernel

private def box27034_14_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram302_run0 0 0 4 6 (-141622774436083) true).map Grid.toRows)
private def box27034_14_gram302_right : Option (Grid 12) := box27034_14_gram302_rightRows.map Grid.ofRows
private theorem box27034_14_gram302_right_eq : splitChild? row27034Orientation.signs box27034_14_gram302_run0 0 0 4 6 (-141622774436083) true = box27034_14_gram302_right := by decide +kernel

private def box27034_14_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram302_left.bind (run row27034Orientation.signs 12 0x6420429692b3b9633210936421b06340b140b49663944260))).map Grid.toRows)
private def box27034_14_gram303_run0 : Option (Grid 12) := box27034_14_gram303_run0Rows.map Grid.ofRows
private theorem box27034_14_gram303_run0_eq : (box27034_14_gram302_left.bind (run row27034Orientation.signs 12 0x6420429692b3b9633210936421b06340b140b49663944260)) = box27034_14_gram303_run0 := by decide +kernel

private theorem box27034_14_gram303_run : box27034_14_gram302_left.bind (run row27034Orientation.signs 12 0x6420429692b3b9633210936421b06340b140b49663944260) = box27034_14_gram303_run0 :=
  box27034_14_gram303_run0_eq

def box27034_14_gram303 : Tree 12 := .close 12 0x6420429692b3b9633210936421b06340b140b49663944260
private theorem box27034_14_gram303_checked : box27034_14_gram303.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram302_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram303_run (by decide +kernel)

private def box27034_14_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram302_right.bind (run row27034Orientation.signs 9 0x429692b3b96342b0b46032109364b4636340))).map Grid.toRows)
private def box27034_14_gram304_run0 : Option (Grid 12) := box27034_14_gram304_run0Rows.map Grid.ofRows
private theorem box27034_14_gram304_run0_eq : (box27034_14_gram302_right.bind (run row27034Orientation.signs 9 0x429692b3b96342b0b46032109364b4636340)) = box27034_14_gram304_run0 := by decide +kernel

private theorem box27034_14_gram304_run : box27034_14_gram302_right.bind (run row27034Orientation.signs 9 0x429692b3b96342b0b46032109364b4636340) = box27034_14_gram304_run0 :=
  box27034_14_gram304_run0_eq

def box27034_14_gram304 : Tree 12 := .close 9 0x429692b3b96342b0b46032109364b4636340
private theorem box27034_14_gram304_checked : box27034_14_gram304.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram302_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram304_run (by decide +kernel)

def box27034_14_gram302 : Tree 12 := .split 2 0x42b0b260 4 6 (-141622774436083) box27034_14_gram303 box27034_14_gram304
private theorem box27034_14_gram302_checked : box27034_14_gram302.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram298_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram302_run box27034_14_gram302_left_eq box27034_14_gram302_right_eq box27034_14_gram303_checked box27034_14_gram304_checked

def box27034_14_gram298 : Tree 12 := .split 5 0x421021b0b260b410b310 0 6 (141622774436082) box27034_14_gram299 box27034_14_gram302
private theorem box27034_14_gram298_checked : box27034_14_gram298.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram297_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram298_run box27034_14_gram298_left_eq box27034_14_gram298_right_eq box27034_14_gram299_checked box27034_14_gram302_checked

private def box27034_14_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram297_right.bind (run row27034Orientation.signs 6 0x4210321021b0b260b430b130))).map Grid.toRows)
private def box27034_14_gram305_run0 : Option (Grid 12) := box27034_14_gram305_run0Rows.map Grid.ofRows
private theorem box27034_14_gram305_run0_eq : (box27034_14_gram297_right.bind (run row27034Orientation.signs 6 0x4210321021b0b260b430b130)) = box27034_14_gram305_run0 := by decide +kernel

private theorem box27034_14_gram305_run : box27034_14_gram297_right.bind (run row27034Orientation.signs 6 0x4210321021b0b260b430b130) = box27034_14_gram305_run0 :=
  box27034_14_gram305_run0_eq

private def box27034_14_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram305_run0 0 0 0 6 (141622774436082) false).map Grid.toRows)
private def box27034_14_gram305_left : Option (Grid 12) := box27034_14_gram305_leftRows.map Grid.ofRows
private theorem box27034_14_gram305_left_eq : splitChild? row27034Orientation.signs box27034_14_gram305_run0 0 0 0 6 (141622774436082) false = box27034_14_gram305_left := by decide +kernel

private def box27034_14_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram305_run0 0 0 0 6 (141622774436082) true).map Grid.toRows)
private def box27034_14_gram305_right : Option (Grid 12) := box27034_14_gram305_rightRows.map Grid.ofRows
private theorem box27034_14_gram305_right_eq : splitChild? row27034Orientation.signs box27034_14_gram305_run0 0 0 0 6 (141622774436082) true = box27034_14_gram305_right := by decide +kernel

private def box27034_14_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram305_left.bind (run row27034Orientation.signs 2 0x90b6b260))).map Grid.toRows)
private def box27034_14_gram306_run0 : Option (Grid 12) := box27034_14_gram306_run0Rows.map Grid.ofRows
private theorem box27034_14_gram306_run0_eq : (box27034_14_gram305_left.bind (run row27034Orientation.signs 2 0x90b6b260)) = box27034_14_gram306_run0 := by decide +kernel

private theorem box27034_14_gram306_run : box27034_14_gram305_left.bind (run row27034Orientation.signs 2 0x90b6b260) = box27034_14_gram306_run0 :=
  box27034_14_gram306_run0_eq

private def box27034_14_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram306_run0 0 0 4 6 (-141622774436083) false).map Grid.toRows)
private def box27034_14_gram306_left : Option (Grid 12) := box27034_14_gram306_leftRows.map Grid.ofRows
private theorem box27034_14_gram306_left_eq : splitChild? row27034Orientation.signs box27034_14_gram306_run0 0 0 4 6 (-141622774436083) false = box27034_14_gram306_left := by decide +kernel

private def box27034_14_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram306_run0 0 0 4 6 (-141622774436083) true).map Grid.toRows)
private def box27034_14_gram306_right : Option (Grid 12) := box27034_14_gram306_rightRows.map Grid.ofRows
private theorem box27034_14_gram306_right_eq : splitChild? row27034Orientation.signs box27034_14_gram306_run0 0 0 4 6 (-141622774436083) true = box27034_14_gram306_right := by decide +kernel

private def box27034_14_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram306_left.bind (run row27034Orientation.signs 16 0x209692b490b4b96492b3b96342b0b460b410b3106310b4969364b16063406140))).map Grid.toRows)
private def box27034_14_gram307_run0 : Option (Grid 12) := box27034_14_gram307_run0Rows.map Grid.ofRows
private theorem box27034_14_gram307_run0_eq : (box27034_14_gram306_left.bind (run row27034Orientation.signs 16 0x209692b490b4b96492b3b96342b0b460b410b3106310b4969364b16063406140)) = box27034_14_gram307_run0 := by decide +kernel

private theorem box27034_14_gram307_run : box27034_14_gram306_left.bind (run row27034Orientation.signs 16 0x209692b490b4b96492b3b96342b0b460b410b3106310b4969364b16063406140) = box27034_14_gram307_run0 :=
  box27034_14_gram307_run0_eq

def box27034_14_gram307 : Tree 12 := .close 16 0x209692b490b4b96492b3b96342b0b460b410b3106310b4969364b16063406140
private theorem box27034_14_gram307_checked : box27034_14_gram307.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram306_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram307_run (by decide +kernel)

private def box27034_14_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram306_right.bind (run row27034Orientation.signs 18 0x60949064905390439062504154b0b46095b692b6b9649364b46350b1b321b16063406140))).map Grid.toRows)
private def box27034_14_gram308_run0 : Option (Grid 12) := box27034_14_gram308_run0Rows.map Grid.ofRows
private theorem box27034_14_gram308_run0_eq : (box27034_14_gram306_right.bind (run row27034Orientation.signs 18 0x60949064905390439062504154b0b46095b692b6b9649364b46350b1b321b16063406140)) = box27034_14_gram308_run0 := by decide +kernel

private theorem box27034_14_gram308_run : box27034_14_gram306_right.bind (run row27034Orientation.signs 18 0x60949064905390439062504154b0b46095b692b6b9649364b46350b1b321b16063406140) = box27034_14_gram308_run0 :=
  box27034_14_gram308_run0_eq

def box27034_14_gram308 : Tree 12 := .close 18 0x60949064905390439062504154b0b46095b692b6b9649364b46350b1b321b16063406140
private theorem box27034_14_gram308_checked : box27034_14_gram308.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram306_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram308_run (by decide +kernel)

def box27034_14_gram306 : Tree 12 := .split 2 0x90b6b260 4 6 (-141622774436083) box27034_14_gram307 box27034_14_gram308
private theorem box27034_14_gram306_checked : box27034_14_gram306.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram305_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram306_run box27034_14_gram306_left_eq box27034_14_gram306_right_eq box27034_14_gram307_checked box27034_14_gram308_checked

private def box27034_14_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram305_right.bind (run row27034Orientation.signs 6 0xb410b12090b6423121b0b260))).map Grid.toRows)
private def box27034_14_gram309_run0 : Option (Grid 12) := box27034_14_gram309_run0Rows.map Grid.ofRows
private theorem box27034_14_gram309_run0_eq : (box27034_14_gram305_right.bind (run row27034Orientation.signs 6 0xb410b12090b6423121b0b260)) = box27034_14_gram309_run0 := by decide +kernel

private theorem box27034_14_gram309_run : box27034_14_gram305_right.bind (run row27034Orientation.signs 6 0xb410b12090b6423121b0b260) = box27034_14_gram309_run0 :=
  box27034_14_gram309_run0_eq

private def box27034_14_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram309_run0 0 0 4 6 (-141622774436083) false).map Grid.toRows)
private def box27034_14_gram309_left : Option (Grid 12) := box27034_14_gram309_leftRows.map Grid.ofRows
private theorem box27034_14_gram309_left_eq : splitChild? row27034Orientation.signs box27034_14_gram309_run0 0 0 4 6 (-141622774436083) false = box27034_14_gram309_left := by decide +kernel

private def box27034_14_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram309_run0 0 0 4 6 (-141622774436083) true).map Grid.toRows)
private def box27034_14_gram309_right : Option (Grid 12) := box27034_14_gram309_rightRows.map Grid.ofRows
private theorem box27034_14_gram309_right_eq : splitChild? row27034Orientation.signs box27034_14_gram309_run0 0 0 4 6 (-141622774436083) true = box27034_14_gram309_right := by decide +kernel

private def box27034_14_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram309_left.bind (run row27034Orientation.signs 9 0x429692b3b96332109364b310639442606340))).map Grid.toRows)
private def box27034_14_gram310_run0 : Option (Grid 12) := box27034_14_gram310_run0Rows.map Grid.ofRows
private theorem box27034_14_gram310_run0_eq : (box27034_14_gram309_left.bind (run row27034Orientation.signs 9 0x429692b3b96332109364b310639442606340)) = box27034_14_gram310_run0 := by decide +kernel

private theorem box27034_14_gram310_run : box27034_14_gram309_left.bind (run row27034Orientation.signs 9 0x429692b3b96332109364b310639442606340) = box27034_14_gram310_run0 :=
  box27034_14_gram310_run0_eq

def box27034_14_gram310 : Tree 12 := .close 9 0x429692b3b96332109364b310639442606340
private theorem box27034_14_gram310_checked : box27034_14_gram310.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram309_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram310_run (by decide +kernel)

private def box27034_14_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram309_right.bind (run row27034Orientation.signs 5 0x906292b090b4b964b460))).map Grid.toRows)
private def box27034_14_gram311_run0 : Option (Grid 12) := box27034_14_gram311_run0Rows.map Grid.ofRows
private theorem box27034_14_gram311_run0_eq : (box27034_14_gram309_right.bind (run row27034Orientation.signs 5 0x906292b090b4b964b460)) = box27034_14_gram311_run0 := by decide +kernel

private theorem box27034_14_gram311_run : box27034_14_gram309_right.bind (run row27034Orientation.signs 5 0x906292b090b4b964b460) = box27034_14_gram311_run0 :=
  box27034_14_gram311_run0_eq

def box27034_14_gram311 : Tree 12 := .close 5 0x906292b090b4b964b460
private theorem box27034_14_gram311_checked : box27034_14_gram311.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram309_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram311_run (by decide +kernel)

def box27034_14_gram309 : Tree 12 := .split 6 0xb410b12090b6423121b0b260 4 6 (-141622774436083) box27034_14_gram310 box27034_14_gram311
private theorem box27034_14_gram309_checked : box27034_14_gram309.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram305_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram309_run box27034_14_gram309_left_eq box27034_14_gram309_right_eq box27034_14_gram310_checked box27034_14_gram311_checked

def box27034_14_gram305 : Tree 12 := .split 6 0x4210321021b0b260b430b130 0 6 (141622774436082) box27034_14_gram306 box27034_14_gram309
private theorem box27034_14_gram305_checked : box27034_14_gram305.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram297_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram305_run box27034_14_gram305_left_eq box27034_14_gram305_right_eq box27034_14_gram306_checked box27034_14_gram309_checked

def box27034_14_gram297 : Tree 12 := .split 0 0x0 0 11 (93177851727232) box27034_14_gram298 box27034_14_gram305
private theorem box27034_14_gram297_checked : box27034_14_gram297.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram285_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram297_run box27034_14_gram297_left_eq box27034_14_gram297_right_eq box27034_14_gram298_checked box27034_14_gram305_checked

def box27034_14_gram285 : Tree 12 := .split 0 0x0 4 6 (-164191656871557) box27034_14_gram286 box27034_14_gram297
private theorem box27034_14_gram285_checked : box27034_14_gram285.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram284_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram285_run box27034_14_gram285_left_eq box27034_14_gram285_right_eq box27034_14_gram286_checked box27034_14_gram297_checked

private def box27034_14_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram284_right.bind (run row27034Orientation.signs 3 0x426161406120))).map Grid.toRows)
private def box27034_14_gram312_run0 : Option (Grid 12) := box27034_14_gram312_run0Rows.map Grid.ofRows
private theorem box27034_14_gram312_run0_eq : (box27034_14_gram284_right.bind (run row27034Orientation.signs 3 0x426161406120)) = box27034_14_gram312_run0 := by decide +kernel

private theorem box27034_14_gram312_run : box27034_14_gram284_right.bind (run row27034Orientation.signs 3 0x426161406120) = box27034_14_gram312_run0 :=
  box27034_14_gram312_run0_eq

private def box27034_14_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram312_run0 0 0 4 6 (-164191656871557) false).map Grid.toRows)
private def box27034_14_gram312_left : Option (Grid 12) := box27034_14_gram312_leftRows.map Grid.ofRows
private theorem box27034_14_gram312_left_eq : splitChild? row27034Orientation.signs box27034_14_gram312_run0 0 0 4 6 (-164191656871557) false = box27034_14_gram312_left := by decide +kernel

private def box27034_14_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram312_run0 0 0 4 6 (-164191656871557) true).map Grid.toRows)
private def box27034_14_gram312_right : Option (Grid 12) := box27034_14_gram312_rightRows.map Grid.ofRows
private theorem box27034_14_gram312_right_eq : splitChild? row27034Orientation.signs box27034_14_gram312_run0 0 0 4 6 (-164191656871557) true = box27034_14_gram312_right := by decide +kernel

private def box27034_14_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram312_left.bind (run row27034Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27034_14_gram313_run0 : Option (Grid 12) := box27034_14_gram313_run0Rows.map Grid.ofRows
private theorem box27034_14_gram313_run0_eq : (box27034_14_gram312_left.bind (run row27034Orientation.signs 1 0x6041)) = box27034_14_gram313_run0 := by decide +kernel

private theorem box27034_14_gram313_run : box27034_14_gram312_left.bind (run row27034Orientation.signs 1 0x6041) = box27034_14_gram313_run0 :=
  box27034_14_gram313_run0_eq

def box27034_14_gram313 : Tree 12 := .close 1 0x6041
private theorem box27034_14_gram313_checked : box27034_14_gram313.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram312_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram313_run (by decide +kernel)

private theorem box27034_14_gram314_run : box27034_14_gram312_right.bind (run row27034Orientation.signs 0 0x0) = box27034_14_gram312_right :=
  run_from_zero row27034Orientation.signs 0 box27034_14_gram312_right

private def box27034_14_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram312_right 0 0 0 11 (93177851727232) false).map Grid.toRows)
private def box27034_14_gram314_left : Option (Grid 12) := box27034_14_gram314_leftRows.map Grid.ofRows
private theorem box27034_14_gram314_left_eq : splitChild? row27034Orientation.signs box27034_14_gram312_right 0 0 0 11 (93177851727232) false = box27034_14_gram314_left := by decide +kernel

private def box27034_14_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram312_right 0 0 0 11 (93177851727232) true).map Grid.toRows)
private def box27034_14_gram314_right : Option (Grid 12) := box27034_14_gram314_rightRows.map Grid.ofRows
private theorem box27034_14_gram314_right_eq : splitChild? row27034Orientation.signs box27034_14_gram312_right 0 0 0 11 (93177851727232) true = box27034_14_gram314_right := by decide +kernel

private def box27034_14_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram314_left.bind (run row27034Orientation.signs 2 0xb410b310))).map Grid.toRows)
private def box27034_14_gram315_run0 : Option (Grid 12) := box27034_14_gram315_run0Rows.map Grid.ofRows
private theorem box27034_14_gram315_run0_eq : (box27034_14_gram314_left.bind (run row27034Orientation.signs 2 0xb410b310)) = box27034_14_gram315_run0 := by decide +kernel

private theorem box27034_14_gram315_run : box27034_14_gram314_left.bind (run row27034Orientation.signs 2 0xb410b310) = box27034_14_gram315_run0 :=
  box27034_14_gram315_run0_eq

private def box27034_14_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram315_run0 0 0 0 6 (186760539307031) false).map Grid.toRows)
private def box27034_14_gram315_left : Option (Grid 12) := box27034_14_gram315_leftRows.map Grid.ofRows
private theorem box27034_14_gram315_left_eq : splitChild? row27034Orientation.signs box27034_14_gram315_run0 0 0 0 6 (186760539307031) false = box27034_14_gram315_left := by decide +kernel

private def box27034_14_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram315_run0 0 0 0 6 (186760539307031) true).map Grid.toRows)
private def box27034_14_gram315_right : Option (Grid 12) := box27034_14_gram315_rightRows.map Grid.ofRows
private theorem box27034_14_gram315_right_eq : splitChild? row27034Orientation.signs box27034_14_gram315_run0 0 0 0 6 (186760539307031) true = box27034_14_gram315_right := by decide +kernel

private def box27034_14_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram315_left.bind (run row27034Orientation.signs 4 0x3210b26021606140))).map Grid.toRows)
private def box27034_14_gram316_run0 : Option (Grid 12) := box27034_14_gram316_run0Rows.map Grid.ofRows
private theorem box27034_14_gram316_run0_eq : (box27034_14_gram315_left.bind (run row27034Orientation.signs 4 0x3210b26021606140)) = box27034_14_gram316_run0 := by decide +kernel

private theorem box27034_14_gram316_run : box27034_14_gram315_left.bind (run row27034Orientation.signs 4 0x3210b26021606140) = box27034_14_gram316_run0 :=
  box27034_14_gram316_run0_eq

private def box27034_14_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram316_run0 0 0 4 6 (-141622774436083) false).map Grid.toRows)
private def box27034_14_gram316_left : Option (Grid 12) := box27034_14_gram316_leftRows.map Grid.ofRows
private theorem box27034_14_gram316_left_eq : splitChild? row27034Orientation.signs box27034_14_gram316_run0 0 0 4 6 (-141622774436083) false = box27034_14_gram316_left := by decide +kernel

private def box27034_14_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram316_run0 0 0 4 6 (-141622774436083) true).map Grid.toRows)
private def box27034_14_gram316_right : Option (Grid 12) := box27034_14_gram316_rightRows.map Grid.ofRows
private theorem box27034_14_gram316_right_eq : splitChild? row27034Orientation.signs box27034_14_gram316_run0 0 0 4 6 (-141622774436083) true = box27034_14_gram316_right := by decide +kernel

private def box27034_14_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram316_left.bind (run row27034Orientation.signs 13 0x42304296329692b3b96342313210936421b0b1406394b4606340))).map Grid.toRows)
private def box27034_14_gram317_run0 : Option (Grid 12) := box27034_14_gram317_run0Rows.map Grid.ofRows
private theorem box27034_14_gram317_run0_eq : (box27034_14_gram316_left.bind (run row27034Orientation.signs 13 0x42304296329692b3b96342313210936421b0b1406394b4606340)) = box27034_14_gram317_run0 := by decide +kernel

private theorem box27034_14_gram317_run : box27034_14_gram316_left.bind (run row27034Orientation.signs 13 0x42304296329692b3b96342313210936421b0b1406394b4606340) = box27034_14_gram317_run0 :=
  box27034_14_gram317_run0_eq

def box27034_14_gram317 : Tree 12 := .close 13 0x42304296329692b3b96342313210936421b0b1406394b4606340
private theorem box27034_14_gram317_checked : box27034_14_gram317.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram316_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram317_run (by decide +kernel)

private def box27034_14_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram316_right.bind (run row27034Orientation.signs 12 0x429692b4b964423121b0b140b420429692b3b96393646340))).map Grid.toRows)
private def box27034_14_gram318_run0 : Option (Grid 12) := box27034_14_gram318_run0Rows.map Grid.ofRows
private theorem box27034_14_gram318_run0_eq : (box27034_14_gram316_right.bind (run row27034Orientation.signs 12 0x429692b4b964423121b0b140b420429692b3b96393646340)) = box27034_14_gram318_run0 := by decide +kernel

private theorem box27034_14_gram318_run : box27034_14_gram316_right.bind (run row27034Orientation.signs 12 0x429692b4b964423121b0b140b420429692b3b96393646340) = box27034_14_gram318_run0 :=
  box27034_14_gram318_run0_eq

def box27034_14_gram318 : Tree 12 := .close 12 0x429692b4b964423121b0b140b420429692b3b96393646340
private theorem box27034_14_gram318_checked : box27034_14_gram318.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram316_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram318_run (by decide +kernel)

def box27034_14_gram316 : Tree 12 := .split 4 0x3210b26021606140 4 6 (-141622774436083) box27034_14_gram317 box27034_14_gram318
private theorem box27034_14_gram316_checked : box27034_14_gram316.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram315_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram316_run box27034_14_gram316_left_eq box27034_14_gram316_right_eq box27034_14_gram317_checked box27034_14_gram318_checked

private def box27034_14_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram315_right.bind (run row27034Orientation.signs 18 0x43213240429692314231321093649164643121b0b1406140631060b2b460b26061406120))).map Grid.toRows)
private def box27034_14_gram319_run0 : Option (Grid 12) := box27034_14_gram319_run0Rows.map Grid.ofRows
private theorem box27034_14_gram319_run0_eq : (box27034_14_gram315_right.bind (run row27034Orientation.signs 18 0x43213240429692314231321093649164643121b0b1406140631060b2b460b26061406120)) = box27034_14_gram319_run0 := by decide +kernel

private theorem box27034_14_gram319_run : box27034_14_gram315_right.bind (run row27034Orientation.signs 18 0x43213240429692314231321093649164643121b0b1406140631060b2b460b26061406120) = box27034_14_gram319_run0 :=
  box27034_14_gram319_run0_eq

def box27034_14_gram319 : Tree 12 := .close 18 0x43213240429692314231321093649164643121b0b1406140631060b2b460b26061406120
private theorem box27034_14_gram319_checked : box27034_14_gram319.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram315_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram319_run (by decide +kernel)

def box27034_14_gram315 : Tree 12 := .split 2 0xb410b310 0 6 (186760539307031) box27034_14_gram316 box27034_14_gram319
private theorem box27034_14_gram315_checked : box27034_14_gram315.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram314_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram315_run box27034_14_gram315_left_eq box27034_14_gram315_right_eq box27034_14_gram316_checked box27034_14_gram319_checked

private theorem box27034_14_gram320_run : box27034_14_gram314_right.bind (run row27034Orientation.signs 0 0x0) = box27034_14_gram314_right :=
  run_from_zero row27034Orientation.signs 0 box27034_14_gram314_right

private def box27034_14_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram314_right 0 0 0 6 (186760539307031) false).map Grid.toRows)
private def box27034_14_gram320_left : Option (Grid 12) := box27034_14_gram320_leftRows.map Grid.ofRows
private theorem box27034_14_gram320_left_eq : splitChild? row27034Orientation.signs box27034_14_gram314_right 0 0 0 6 (186760539307031) false = box27034_14_gram320_left := by decide +kernel

private def box27034_14_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram314_right 0 0 0 6 (186760539307031) true).map Grid.toRows)
private def box27034_14_gram320_right : Option (Grid 12) := box27034_14_gram320_rightRows.map Grid.ofRows
private theorem box27034_14_gram320_right_eq : splitChild? row27034Orientation.signs box27034_14_gram314_right 0 0 0 6 (186760539307031) true = box27034_14_gram320_right := by decide +kernel

private def box27034_14_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram320_left.bind (run row27034Orientation.signs 7 0x4231b3103210b120b26021606140))).map Grid.toRows)
private def box27034_14_gram321_run0 : Option (Grid 12) := box27034_14_gram321_run0Rows.map Grid.ofRows
private theorem box27034_14_gram321_run0_eq : (box27034_14_gram320_left.bind (run row27034Orientation.signs 7 0x4231b3103210b120b26021606140)) = box27034_14_gram321_run0 := by decide +kernel

private theorem box27034_14_gram321_run : box27034_14_gram320_left.bind (run row27034Orientation.signs 7 0x4231b3103210b120b26021606140) = box27034_14_gram321_run0 :=
  box27034_14_gram321_run0_eq

private def box27034_14_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram321_run0 0 0 4 6 (-141622774436083) false).map Grid.toRows)
private def box27034_14_gram321_left : Option (Grid 12) := box27034_14_gram321_leftRows.map Grid.ofRows
private theorem box27034_14_gram321_left_eq : splitChild? row27034Orientation.signs box27034_14_gram321_run0 0 0 4 6 (-141622774436083) false = box27034_14_gram321_left := by decide +kernel

private def box27034_14_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram321_run0 0 0 4 6 (-141622774436083) true).map Grid.toRows)
private def box27034_14_gram321_right : Option (Grid 12) := box27034_14_gram321_rightRows.map Grid.ofRows
private theorem box27034_14_gram321_right_eq : splitChild? row27034Orientation.signs box27034_14_gram321_run0 0 0 4 6 (-141622774436083) true = box27034_14_gram321_right := by decide +kernel

private def box27034_14_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram321_left.bind (run row27034Orientation.signs 16 0x429692b34231214032104296936492b3b963423121b0b14063949364b4606340))).map Grid.toRows)
private def box27034_14_gram322_run0 : Option (Grid 12) := box27034_14_gram322_run0Rows.map Grid.ofRows
private theorem box27034_14_gram322_run0_eq : (box27034_14_gram321_left.bind (run row27034Orientation.signs 16 0x429692b34231214032104296936492b3b963423121b0b14063949364b4606340)) = box27034_14_gram322_run0 := by decide +kernel

private theorem box27034_14_gram322_run : box27034_14_gram321_left.bind (run row27034Orientation.signs 16 0x429692b34231214032104296936492b3b963423121b0b14063949364b4606340) = box27034_14_gram322_run0 :=
  box27034_14_gram322_run0_eq

def box27034_14_gram322 : Tree 12 := .close 16 0x429692b34231214032104296936492b3b963423121b0b14063949364b4606340
private theorem box27034_14_gram322_checked : box27034_14_gram322.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram321_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram322_run (by decide +kernel)

private def box27034_14_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram321_right.bind (run row27034Orientation.signs 7 0x6420429692b3b963936442606340))).map Grid.toRows)
private def box27034_14_gram323_run0 : Option (Grid 12) := box27034_14_gram323_run0Rows.map Grid.ofRows
private theorem box27034_14_gram323_run0_eq : (box27034_14_gram321_right.bind (run row27034Orientation.signs 7 0x6420429692b3b963936442606340)) = box27034_14_gram323_run0 := by decide +kernel

private theorem box27034_14_gram323_run : box27034_14_gram321_right.bind (run row27034Orientation.signs 7 0x6420429692b3b963936442606340) = box27034_14_gram323_run0 :=
  box27034_14_gram323_run0_eq

def box27034_14_gram323 : Tree 12 := .close 7 0x6420429692b3b963936442606340
private theorem box27034_14_gram323_checked : box27034_14_gram323.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram321_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram323_run (by decide +kernel)

def box27034_14_gram321 : Tree 12 := .split 7 0x4231b3103210b120b26021606140 4 6 (-141622774436083) box27034_14_gram322 box27034_14_gram323
private theorem box27034_14_gram321_checked : box27034_14_gram321.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram320_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram321_run box27034_14_gram321_left_eq box27034_14_gram321_right_eq box27034_14_gram322_checked box27034_14_gram323_checked

private def box27034_14_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram320_right.bind (run row27034Orientation.signs 18 0x43213240429692b3b9634231b31032109364643121b0b140b1206310b460b26061406120))).map Grid.toRows)
private def box27034_14_gram324_run0 : Option (Grid 12) := box27034_14_gram324_run0Rows.map Grid.ofRows
private theorem box27034_14_gram324_run0_eq : (box27034_14_gram320_right.bind (run row27034Orientation.signs 18 0x43213240429692b3b9634231b31032109364643121b0b140b1206310b460b26061406120)) = box27034_14_gram324_run0 := by decide +kernel

private theorem box27034_14_gram324_run : box27034_14_gram320_right.bind (run row27034Orientation.signs 18 0x43213240429692b3b9634231b31032109364643121b0b140b1206310b460b26061406120) = box27034_14_gram324_run0 :=
  box27034_14_gram324_run0_eq

def box27034_14_gram324 : Tree 12 := .close 18 0x43213240429692b3b9634231b31032109364643121b0b140b1206310b460b26061406120
private theorem box27034_14_gram324_checked : box27034_14_gram324.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram320_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram324_run (by decide +kernel)

def box27034_14_gram320 : Tree 12 := .split 0 0x0 0 6 (186760539307031) box27034_14_gram321 box27034_14_gram324
private theorem box27034_14_gram320_checked : box27034_14_gram320.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram314_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram320_run box27034_14_gram320_left_eq box27034_14_gram320_right_eq box27034_14_gram321_checked box27034_14_gram324_checked

def box27034_14_gram314 : Tree 12 := .split 0 0x0 0 11 (93177851727232) box27034_14_gram315 box27034_14_gram320
private theorem box27034_14_gram314_checked : box27034_14_gram314.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram312_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram314_run box27034_14_gram314_left_eq box27034_14_gram314_right_eq box27034_14_gram315_checked box27034_14_gram320_checked

def box27034_14_gram312 : Tree 12 := .split 3 0x426161406120 4 6 (-164191656871557) box27034_14_gram313 box27034_14_gram314
private theorem box27034_14_gram312_checked : box27034_14_gram312.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram284_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram312_run box27034_14_gram312_left_eq box27034_14_gram312_right_eq box27034_14_gram313_checked box27034_14_gram314_checked

def box27034_14_gram284 : Tree 12 := .split 0 0x0 0 6 (164191656871557) box27034_14_gram285 box27034_14_gram312
private theorem box27034_14_gram284_checked : box27034_14_gram284.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram248_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram284_run box27034_14_gram284_left_eq box27034_14_gram284_right_eq box27034_14_gram285_checked box27034_14_gram312_checked

def box27034_14_gram248 : Tree 12 := .split 2 0xb4966394 0 11 (69947537724178) box27034_14_gram249 box27034_14_gram284
theorem box27034_14_gram248_checked : box27034_14_gram248.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram247_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram248_run box27034_14_gram248_left_eq box27034_14_gram248_right_eq box27034_14_gram249_checked box27034_14_gram284_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
