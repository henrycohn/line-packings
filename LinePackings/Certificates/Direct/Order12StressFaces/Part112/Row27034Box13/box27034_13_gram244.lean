module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box13.Bounds

/-! # Gram checks for row 27034 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_13_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram243_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_13_gram244_run0 : Option (Grid 12) := box27034_13_gram244_run0Rows.map Grid.ofRows
private theorem box27034_13_gram244_run0_eq : (box27034_13_gram243_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_13_gram244_run0 := by decide +kernel

private theorem box27034_13_gram244_run : box27034_13_gram243_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_13_gram244_run0 :=
  box27034_13_gram244_run0_eq

private def box27034_13_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram244_run0 0 0 0 11 (69250730031354) false).map Grid.toRows)
private def box27034_13_gram244_left : Option (Grid 12) := box27034_13_gram244_leftRows.map Grid.ofRows
private theorem box27034_13_gram244_left_eq : splitChild? row27034Orientation.signs box27034_13_gram244_run0 0 0 0 11 (69250730031354) false = box27034_13_gram244_left := by decide +kernel

private def box27034_13_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram244_run0 0 0 0 11 (69250730031354) true).map Grid.toRows)
private def box27034_13_gram244_right : Option (Grid 12) := box27034_13_gram244_rightRows.map Grid.ofRows
private theorem box27034_13_gram244_right_eq : splitChild? row27034Orientation.signs box27034_13_gram244_run0 0 0 0 11 (69250730031354) true = box27034_13_gram244_right := by decide +kernel

private theorem box27034_13_gram245_run : box27034_13_gram244_left.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram244_left :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram244_left

private def box27034_13_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram244_left 0 0 0 6 (163640562402261) false).map Grid.toRows)
private def box27034_13_gram245_left : Option (Grid 12) := box27034_13_gram245_leftRows.map Grid.ofRows
private theorem box27034_13_gram245_left_eq : splitChild? row27034Orientation.signs box27034_13_gram244_left 0 0 0 6 (163640562402261) false = box27034_13_gram245_left := by decide +kernel

private def box27034_13_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram244_left 0 0 0 6 (163640562402261) true).map Grid.toRows)
private def box27034_13_gram245_right : Option (Grid 12) := box27034_13_gram245_rightRows.map Grid.ofRows
private theorem box27034_13_gram245_right_eq : splitChild? row27034Orientation.signs box27034_13_gram244_left 0 0 0 6 (163640562402261) true = box27034_13_gram245_right := by decide +kernel

private theorem box27034_13_gram246_run : box27034_13_gram245_left.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram245_left :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram245_left

private def box27034_13_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram245_left 0 0 4 6 (-163640562402262) false).map Grid.toRows)
private def box27034_13_gram246_left : Option (Grid 12) := box27034_13_gram246_leftRows.map Grid.ofRows
private theorem box27034_13_gram246_left_eq : splitChild? row27034Orientation.signs box27034_13_gram245_left 0 0 4 6 (-163640562402262) false = box27034_13_gram246_left := by decide +kernel

private def box27034_13_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram245_left 0 0 4 6 (-163640562402262) true).map Grid.toRows)
private def box27034_13_gram246_right : Option (Grid 12) := box27034_13_gram246_rightRows.map Grid.ofRows
private theorem box27034_13_gram246_right_eq : splitChild? row27034Orientation.signs box27034_13_gram245_left 0 0 4 6 (-163640562402262) true = box27034_13_gram246_right := by decide +kernel

private def box27034_13_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram246_left.bind (run row27034Orientation.signs 5 0x936442b6b49663946340))).map Grid.toRows)
private def box27034_13_gram247_run0 : Option (Grid 12) := box27034_13_gram247_run0Rows.map Grid.ofRows
private theorem box27034_13_gram247_run0_eq : (box27034_13_gram246_left.bind (run row27034Orientation.signs 5 0x936442b6b49663946340)) = box27034_13_gram247_run0 := by decide +kernel

private theorem box27034_13_gram247_run : box27034_13_gram246_left.bind (run row27034Orientation.signs 5 0x936442b6b49663946340) = box27034_13_gram247_run0 :=
  box27034_13_gram247_run0_eq

private def box27034_13_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram247_run0 0 0 0 11 (45965854063984) false).map Grid.toRows)
private def box27034_13_gram247_left : Option (Grid 12) := box27034_13_gram247_leftRows.map Grid.ofRows
private theorem box27034_13_gram247_left_eq : splitChild? row27034Orientation.signs box27034_13_gram247_run0 0 0 0 11 (45965854063984) false = box27034_13_gram247_left := by decide +kernel

private def box27034_13_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram247_run0 0 0 0 11 (45965854063984) true).map Grid.toRows)
private def box27034_13_gram247_right : Option (Grid 12) := box27034_13_gram247_rightRows.map Grid.ofRows
private theorem box27034_13_gram247_right_eq : splitChild? row27034Orientation.signs box27034_13_gram247_run0 0 0 0 11 (45965854063984) true = box27034_13_gram247_right := by decide +kernel

private def box27034_13_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram247_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_13_gram248_run0 : Option (Grid 12) := box27034_13_gram248_run0Rows.map Grid.ofRows
private theorem box27034_13_gram248_run0_eq : (box27034_13_gram247_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_13_gram248_run0 := by decide +kernel

private theorem box27034_13_gram248_run : box27034_13_gram247_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_13_gram248_run0 :=
  box27034_13_gram248_run0_eq

private def box27034_13_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram248_run0 0 0 0 6 (140980850685605) false).map Grid.toRows)
private def box27034_13_gram248_left : Option (Grid 12) := box27034_13_gram248_leftRows.map Grid.ofRows
private theorem box27034_13_gram248_left_eq : splitChild? row27034Orientation.signs box27034_13_gram248_run0 0 0 0 6 (140980850685605) false = box27034_13_gram248_left := by decide +kernel

private def box27034_13_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram248_run0 0 0 0 6 (140980850685605) true).map Grid.toRows)
private def box27034_13_gram248_right : Option (Grid 12) := box27034_13_gram248_rightRows.map Grid.ofRows
private theorem box27034_13_gram248_right_eq : splitChild? row27034Orientation.signs box27034_13_gram248_run0 0 0 0 6 (140980850685605) true = box27034_13_gram248_right := by decide +kernel

private def box27034_13_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram248_left.bind (run row27034Orientation.signs 3 0x42b0b460b260))).map Grid.toRows)
private def box27034_13_gram249_run0 : Option (Grid 12) := box27034_13_gram249_run0Rows.map Grid.ofRows
private theorem box27034_13_gram249_run0_eq : (box27034_13_gram248_left.bind (run row27034Orientation.signs 3 0x42b0b460b260)) = box27034_13_gram249_run0 := by decide +kernel

private theorem box27034_13_gram249_run : box27034_13_gram248_left.bind (run row27034Orientation.signs 3 0x42b0b460b260) = box27034_13_gram249_run0 :=
  box27034_13_gram249_run0_eq

private def box27034_13_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram249_run0 0 0 4 6 (-186300274118918) false).map Grid.toRows)
private def box27034_13_gram249_left : Option (Grid 12) := box27034_13_gram249_leftRows.map Grid.ofRows
private theorem box27034_13_gram249_left_eq : splitChild? row27034Orientation.signs box27034_13_gram249_run0 0 0 4 6 (-186300274118918) false = box27034_13_gram249_left := by decide +kernel

private def box27034_13_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram249_run0 0 0 4 6 (-186300274118918) true).map Grid.toRows)
private def box27034_13_gram249_right : Option (Grid 12) := box27034_13_gram249_rightRows.map Grid.ofRows
private theorem box27034_13_gram249_right_eq : splitChild? row27034Orientation.signs box27034_13_gram249_run0 0 0 4 6 (-186300274118918) true = box27034_13_gram249_right := by decide +kernel

private def box27034_13_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram249_left.bind (run row27034Orientation.signs 5 0xb094906292b6b964b460))).map Grid.toRows)
private def box27034_13_gram250_run0 : Option (Grid 12) := box27034_13_gram250_run0Rows.map Grid.ofRows
private theorem box27034_13_gram250_run0_eq : (box27034_13_gram249_left.bind (run row27034Orientation.signs 5 0xb094906292b6b964b460)) = box27034_13_gram250_run0 := by decide +kernel

private theorem box27034_13_gram250_run : box27034_13_gram249_left.bind (run row27034Orientation.signs 5 0xb094906292b6b964b460) = box27034_13_gram250_run0 :=
  box27034_13_gram250_run0_eq

def box27034_13_gram250 : Tree 12 := .close 5 0xb094906292b6b964b460
private theorem box27034_13_gram250_checked : box27034_13_gram250.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram249_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram250_run (by decide +kernel)

private def box27034_13_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram249_right.bind (run row27034Orientation.signs 4 0x6240429692b6b964))).map Grid.toRows)
private def box27034_13_gram251_run0 : Option (Grid 12) := box27034_13_gram251_run0Rows.map Grid.ofRows
private theorem box27034_13_gram251_run0_eq : (box27034_13_gram249_right.bind (run row27034Orientation.signs 4 0x6240429692b6b964)) = box27034_13_gram251_run0 := by decide +kernel

private theorem box27034_13_gram251_run : box27034_13_gram249_right.bind (run row27034Orientation.signs 4 0x6240429692b6b964) = box27034_13_gram251_run0 :=
  box27034_13_gram251_run0_eq

def box27034_13_gram251 : Tree 12 := .close 4 0x6240429692b6b964
private theorem box27034_13_gram251_checked : box27034_13_gram251.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram249_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram251_run (by decide +kernel)

def box27034_13_gram249 : Tree 12 := .split 3 0x42b0b460b260 4 6 (-186300274118918) box27034_13_gram250 box27034_13_gram251
private theorem box27034_13_gram249_checked : box27034_13_gram249.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram248_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram249_run box27034_13_gram249_left_eq box27034_13_gram249_right_eq box27034_13_gram250_checked box27034_13_gram251_checked

private def box27034_13_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram248_right.bind (run row27034Orientation.signs 16 0x964292b042b0b940b240b420429692b4906292b690b4b964906342b0b460b260))).map Grid.toRows)
private def box27034_13_gram252_run0 : Option (Grid 12) := box27034_13_gram252_run0Rows.map Grid.ofRows
private theorem box27034_13_gram252_run0_eq : (box27034_13_gram248_right.bind (run row27034Orientation.signs 16 0x964292b042b0b940b240b420429692b4906292b690b4b964906342b0b460b260)) = box27034_13_gram252_run0 := by decide +kernel

private theorem box27034_13_gram252_run : box27034_13_gram248_right.bind (run row27034Orientation.signs 16 0x964292b042b0b940b240b420429692b4906292b690b4b964906342b0b460b260) = box27034_13_gram252_run0 :=
  box27034_13_gram252_run0_eq

def box27034_13_gram252 : Tree 12 := .close 16 0x964292b042b0b940b240b420429692b4906292b690b4b964906342b0b460b260
private theorem box27034_13_gram252_checked : box27034_13_gram252.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram248_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram252_run (by decide +kernel)

def box27034_13_gram248 : Tree 12 := .split 1 0xb410 0 6 (140980850685605) box27034_13_gram249 box27034_13_gram252
private theorem box27034_13_gram248_checked : box27034_13_gram248.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram247_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram248_run box27034_13_gram248_left_eq box27034_13_gram248_right_eq box27034_13_gram249_checked box27034_13_gram252_checked

private def box27034_13_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram247_right.bind (run row27034Orientation.signs 2 0xb410b310))).map Grid.toRows)
private def box27034_13_gram253_run0 : Option (Grid 12) := box27034_13_gram253_run0Rows.map Grid.ofRows
private theorem box27034_13_gram253_run0_eq : (box27034_13_gram247_right.bind (run row27034Orientation.signs 2 0xb410b310)) = box27034_13_gram253_run0 := by decide +kernel

private theorem box27034_13_gram253_run : box27034_13_gram247_right.bind (run row27034Orientation.signs 2 0xb410b310) = box27034_13_gram253_run0 :=
  box27034_13_gram253_run0_eq

private def box27034_13_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram253_run0 0 0 0 6 (140980850685605) false).map Grid.toRows)
private def box27034_13_gram253_left : Option (Grid 12) := box27034_13_gram253_leftRows.map Grid.ofRows
private theorem box27034_13_gram253_left_eq : splitChild? row27034Orientation.signs box27034_13_gram253_run0 0 0 0 6 (140980850685605) false = box27034_13_gram253_left := by decide +kernel

private def box27034_13_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram253_run0 0 0 0 6 (140980850685605) true).map Grid.toRows)
private def box27034_13_gram253_right : Option (Grid 12) := box27034_13_gram253_rightRows.map Grid.ofRows
private theorem box27034_13_gram253_right_eq : splitChild? row27034Orientation.signs box27034_13_gram253_run0 0 0 0 6 (140980850685605) true = box27034_13_gram253_right := by decide +kernel

private def box27034_13_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram253_left.bind (run row27034Orientation.signs 4 0x90b6b963b2606340))).map Grid.toRows)
private def box27034_13_gram254_run0 : Option (Grid 12) := box27034_13_gram254_run0Rows.map Grid.ofRows
private theorem box27034_13_gram254_run0_eq : (box27034_13_gram253_left.bind (run row27034Orientation.signs 4 0x90b6b963b2606340)) = box27034_13_gram254_run0 := by decide +kernel

private theorem box27034_13_gram254_run : box27034_13_gram253_left.bind (run row27034Orientation.signs 4 0x90b6b963b2606340) = box27034_13_gram254_run0 :=
  box27034_13_gram254_run0_eq

private def box27034_13_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram254_run0 0 0 4 6 (-186300274118918) false).map Grid.toRows)
private def box27034_13_gram254_left : Option (Grid 12) := box27034_13_gram254_leftRows.map Grid.ofRows
private theorem box27034_13_gram254_left_eq : splitChild? row27034Orientation.signs box27034_13_gram254_run0 0 0 4 6 (-186300274118918) false = box27034_13_gram254_left := by decide +kernel

private def box27034_13_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram254_run0 0 0 4 6 (-186300274118918) true).map Grid.toRows)
private def box27034_13_gram254_right : Option (Grid 12) := box27034_13_gram254_rightRows.map Grid.ofRows
private theorem box27034_13_gram254_right_eq : splitChild? row27034Orientation.signs box27034_13_gram254_run0 0 0 4 6 (-186300274118918) true = box27034_13_gram254_right := by decide +kernel

private def box27034_13_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram254_left.bind (run row27034Orientation.signs 13 0x3194916292b090b4b9639063906221b0b340b140b49663946140))).map Grid.toRows)
private def box27034_13_gram255_run0 : Option (Grid 12) := box27034_13_gram255_run0Rows.map Grid.ofRows
private theorem box27034_13_gram255_run0_eq : (box27034_13_gram254_left.bind (run row27034Orientation.signs 13 0x3194916292b090b4b9639063906221b0b340b140b49663946140)) = box27034_13_gram255_run0 := by decide +kernel

private theorem box27034_13_gram255_run : box27034_13_gram254_left.bind (run row27034Orientation.signs 13 0x3194916292b090b4b9639063906221b0b340b140b49663946140) = box27034_13_gram255_run0 :=
  box27034_13_gram255_run0_eq

def box27034_13_gram255 : Tree 12 := .close 13 0x3194916292b090b4b9639063906221b0b340b140b49663946140
private theorem box27034_13_gram255_checked : box27034_13_gram255.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram254_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram255_run (by decide +kernel)

private def box27034_13_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram254_right.bind (run row27034Orientation.signs 7 0x9064906292b092b690b4b964b460))).map Grid.toRows)
private def box27034_13_gram256_run0 : Option (Grid 12) := box27034_13_gram256_run0Rows.map Grid.ofRows
private theorem box27034_13_gram256_run0_eq : (box27034_13_gram254_right.bind (run row27034Orientation.signs 7 0x9064906292b092b690b4b964b460)) = box27034_13_gram256_run0 := by decide +kernel

private theorem box27034_13_gram256_run : box27034_13_gram254_right.bind (run row27034Orientation.signs 7 0x9064906292b092b690b4b964b460) = box27034_13_gram256_run0 :=
  box27034_13_gram256_run0_eq

def box27034_13_gram256 : Tree 12 := .close 7 0x9064906292b092b690b4b964b460
private theorem box27034_13_gram256_checked : box27034_13_gram256.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram254_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram256_run (by decide +kernel)

def box27034_13_gram254 : Tree 12 := .split 4 0x90b6b963b2606340 4 6 (-186300274118918) box27034_13_gram255 box27034_13_gram256
private theorem box27034_13_gram254_checked : box27034_13_gram254.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram253_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram254_run box27034_13_gram254_left_eq box27034_13_gram254_right_eq box27034_13_gram255_checked box27034_13_gram256_checked

private def box27034_13_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram253_right.bind (run row27034Orientation.signs 18 0x319491b0b940b140b4204296906292b090b4b9639063906292b69364b963b460b2606340))).map Grid.toRows)
private def box27034_13_gram257_run0 : Option (Grid 12) := box27034_13_gram257_run0Rows.map Grid.ofRows
private theorem box27034_13_gram257_run0_eq : (box27034_13_gram253_right.bind (run row27034Orientation.signs 18 0x319491b0b940b140b4204296906292b090b4b9639063906292b69364b963b460b2606340)) = box27034_13_gram257_run0 := by decide +kernel

private theorem box27034_13_gram257_run : box27034_13_gram253_right.bind (run row27034Orientation.signs 18 0x319491b0b940b140b4204296906292b090b4b9639063906292b69364b963b460b2606340) = box27034_13_gram257_run0 :=
  box27034_13_gram257_run0_eq

def box27034_13_gram257 : Tree 12 := .close 18 0x319491b0b940b140b4204296906292b090b4b9639063906292b69364b963b460b2606340
private theorem box27034_13_gram257_checked : box27034_13_gram257.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram253_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram257_run (by decide +kernel)

def box27034_13_gram253 : Tree 12 := .split 2 0xb410b310 0 6 (140980850685605) box27034_13_gram254 box27034_13_gram257
private theorem box27034_13_gram253_checked : box27034_13_gram253.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram247_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram253_run box27034_13_gram253_left_eq box27034_13_gram253_right_eq box27034_13_gram254_checked box27034_13_gram257_checked

def box27034_13_gram247 : Tree 12 := .split 5 0x936442b6b49663946340 0 11 (45965854063984) box27034_13_gram248 box27034_13_gram253
private theorem box27034_13_gram247_checked : box27034_13_gram247.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram246_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram247_run box27034_13_gram247_left_eq box27034_13_gram247_right_eq box27034_13_gram248_checked box27034_13_gram253_checked

private theorem box27034_13_gram258_run : box27034_13_gram246_right.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram246_right :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram246_right

private def box27034_13_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram246_right 0 0 0 11 (45965854063984) false).map Grid.toRows)
private def box27034_13_gram258_left : Option (Grid 12) := box27034_13_gram258_leftRows.map Grid.ofRows
private theorem box27034_13_gram258_left_eq : splitChild? row27034Orientation.signs box27034_13_gram246_right 0 0 0 11 (45965854063984) false = box27034_13_gram258_left := by decide +kernel

private def box27034_13_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram246_right 0 0 0 11 (45965854063984) true).map Grid.toRows)
private def box27034_13_gram258_right : Option (Grid 12) := box27034_13_gram258_rightRows.map Grid.ofRows
private theorem box27034_13_gram258_right_eq : splitChild? row27034Orientation.signs box27034_13_gram246_right 0 0 0 11 (45965854063984) true = box27034_13_gram258_right := by decide +kernel

private def box27034_13_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram258_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_13_gram259_run0 : Option (Grid 12) := box27034_13_gram259_run0Rows.map Grid.ofRows
private theorem box27034_13_gram259_run0_eq : (box27034_13_gram258_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_13_gram259_run0 := by decide +kernel

private theorem box27034_13_gram259_run : box27034_13_gram258_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_13_gram259_run0 :=
  box27034_13_gram259_run0_eq

private def box27034_13_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram259_run0 0 0 0 6 (140980850685605) false).map Grid.toRows)
private def box27034_13_gram259_left : Option (Grid 12) := box27034_13_gram259_leftRows.map Grid.ofRows
private theorem box27034_13_gram259_left_eq : splitChild? row27034Orientation.signs box27034_13_gram259_run0 0 0 0 6 (140980850685605) false = box27034_13_gram259_left := by decide +kernel

private def box27034_13_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram259_run0 0 0 0 6 (140980850685605) true).map Grid.toRows)
private def box27034_13_gram259_right : Option (Grid 12) := box27034_13_gram259_rightRows.map Grid.ofRows
private theorem box27034_13_gram259_right_eq : splitChild? row27034Orientation.signs box27034_13_gram259_run0 0 0 0 6 (140980850685605) true = box27034_13_gram259_right := by decide +kernel

private def box27034_13_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram259_left.bind (run row27034Orientation.signs 20 0x6420429692b064204296906292b690b6b9639364634063106140b31061b0b340b14042b0b460b260))).map Grid.toRows)
private def box27034_13_gram260_run0 : Option (Grid 12) := box27034_13_gram260_run0Rows.map Grid.ofRows
private theorem box27034_13_gram260_run0_eq : (box27034_13_gram259_left.bind (run row27034Orientation.signs 20 0x6420429692b064204296906292b690b6b9639364634063106140b31061b0b340b14042b0b460b260)) = box27034_13_gram260_run0 := by decide +kernel

private theorem box27034_13_gram260_run : box27034_13_gram259_left.bind (run row27034Orientation.signs 20 0x6420429692b064204296906292b690b6b9639364634063106140b31061b0b340b14042b0b460b260) = box27034_13_gram260_run0 :=
  box27034_13_gram260_run0_eq

def box27034_13_gram260 : Tree 12 := .close 20 0x6420429692b064204296906292b690b6b9639364634063106140b31061b0b340b14042b0b460b260
private theorem box27034_13_gram260_checked : box27034_13_gram260.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram259_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram260_run (by decide +kernel)

private def box27034_13_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram259_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_13_gram261_run0 : Option (Grid 12) := box27034_13_gram261_run0Rows.map Grid.ofRows
private theorem box27034_13_gram261_run0_eq : (box27034_13_gram259_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_13_gram261_run0 := by decide +kernel

private theorem box27034_13_gram261_run : box27034_13_gram259_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_13_gram261_run0 :=
  box27034_13_gram261_run0_eq

private def box27034_13_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram261_run0 0 0 4 6 (-140980850685607) false).map Grid.toRows)
private def box27034_13_gram261_left : Option (Grid 12) := box27034_13_gram261_leftRows.map Grid.ofRows
private theorem box27034_13_gram261_left_eq : splitChild? row27034Orientation.signs box27034_13_gram261_run0 0 0 4 6 (-140980850685607) false = box27034_13_gram261_left := by decide +kernel

private def box27034_13_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram261_run0 0 0 4 6 (-140980850685607) true).map Grid.toRows)
private def box27034_13_gram261_right : Option (Grid 12) := box27034_13_gram261_rightRows.map Grid.ofRows
private theorem box27034_13_gram261_right_eq : splitChild? row27034Orientation.signs box27034_13_gram261_run0 0 0 4 6 (-140980850685607) true = box27034_13_gram261_right := by decide +kernel

private def box27034_13_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram261_left.bind (run row27034Orientation.signs 9 0xb0949064906292b092b690b4b9649064b460))).map Grid.toRows)
private def box27034_13_gram262_run0 : Option (Grid 12) := box27034_13_gram262_run0Rows.map Grid.ofRows
private theorem box27034_13_gram262_run0_eq : (box27034_13_gram261_left.bind (run row27034Orientation.signs 9 0xb0949064906292b092b690b4b9649064b460)) = box27034_13_gram262_run0 := by decide +kernel

private theorem box27034_13_gram262_run : box27034_13_gram261_left.bind (run row27034Orientation.signs 9 0xb0949064906292b092b690b4b9649064b460) = box27034_13_gram262_run0 :=
  box27034_13_gram262_run0_eq

def box27034_13_gram262 : Tree 12 := .close 9 0xb0949064906292b092b690b4b9649064b460
private theorem box27034_13_gram262_checked : box27034_13_gram262.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram261_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram262_run (by decide +kernel)

private def box27034_13_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram261_right.bind (run row27034Orientation.signs 8 0x9064906292b092b690b4b9649064b460))).map Grid.toRows)
private def box27034_13_gram263_run0 : Option (Grid 12) := box27034_13_gram263_run0Rows.map Grid.ofRows
private theorem box27034_13_gram263_run0_eq : (box27034_13_gram261_right.bind (run row27034Orientation.signs 8 0x9064906292b092b690b4b9649064b460)) = box27034_13_gram263_run0 := by decide +kernel

private theorem box27034_13_gram263_run : box27034_13_gram261_right.bind (run row27034Orientation.signs 8 0x9064906292b092b690b4b9649064b460) = box27034_13_gram263_run0 :=
  box27034_13_gram263_run0_eq

def box27034_13_gram263 : Tree 12 := .close 8 0x9064906292b092b690b4b9649064b460
private theorem box27034_13_gram263_checked : box27034_13_gram263.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram261_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram263_run (by decide +kernel)

def box27034_13_gram261 : Tree 12 := .split 1 0xb260 4 6 (-140980850685607) box27034_13_gram262 box27034_13_gram263
private theorem box27034_13_gram261_checked : box27034_13_gram261.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram259_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram261_run box27034_13_gram261_left_eq box27034_13_gram261_right_eq box27034_13_gram262_checked box27034_13_gram263_checked

def box27034_13_gram259 : Tree 12 := .split 1 0xb410 0 6 (140980850685605) box27034_13_gram260 box27034_13_gram261
private theorem box27034_13_gram259_checked : box27034_13_gram259.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram258_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram259_run box27034_13_gram259_left_eq box27034_13_gram259_right_eq box27034_13_gram260_checked box27034_13_gram261_checked

private def box27034_13_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram258_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_13_gram264_run0 : Option (Grid 12) := box27034_13_gram264_run0Rows.map Grid.ofRows
private theorem box27034_13_gram264_run0_eq : (box27034_13_gram258_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_13_gram264_run0 := by decide +kernel

private theorem box27034_13_gram264_run : box27034_13_gram258_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_13_gram264_run0 :=
  box27034_13_gram264_run0_eq

private def box27034_13_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram264_run0 0 0 0 6 (140980850685605) false).map Grid.toRows)
private def box27034_13_gram264_left : Option (Grid 12) := box27034_13_gram264_leftRows.map Grid.ofRows
private theorem box27034_13_gram264_left_eq : splitChild? row27034Orientation.signs box27034_13_gram264_run0 0 0 0 6 (140980850685605) false = box27034_13_gram264_left := by decide +kernel

private def box27034_13_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram264_run0 0 0 0 6 (140980850685605) true).map Grid.toRows)
private def box27034_13_gram264_right : Option (Grid 12) := box27034_13_gram264_rightRows.map Grid.ofRows
private theorem box27034_13_gram264_right_eq : splitChild? row27034Orientation.signs box27034_13_gram264_run0 0 0 0 6 (140980850685605) true = box27034_13_gram264_right := by decide +kernel

private def box27034_13_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram264_left.bind (run row27034Orientation.signs 14 0x429692b3b963936463406310614061b0b3403240b14042b0b460b260))).map Grid.toRows)
private def box27034_13_gram265_run0 : Option (Grid 12) := box27034_13_gram265_run0Rows.map Grid.ofRows
private theorem box27034_13_gram265_run0_eq : (box27034_13_gram264_left.bind (run row27034Orientation.signs 14 0x429692b3b963936463406310614061b0b3403240b14042b0b460b260)) = box27034_13_gram265_run0 := by decide +kernel

private theorem box27034_13_gram265_run : box27034_13_gram264_left.bind (run row27034Orientation.signs 14 0x429692b3b963936463406310614061b0b3403240b14042b0b460b260) = box27034_13_gram265_run0 :=
  box27034_13_gram265_run0_eq

def box27034_13_gram265 : Tree 12 := .close 14 0x429692b3b963936463406310614061b0b3403240b14042b0b460b260
private theorem box27034_13_gram265_checked : box27034_13_gram265.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram264_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram265_run (by decide +kernel)

private def box27034_13_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram264_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_13_gram266_run0 : Option (Grid 12) := box27034_13_gram266_run0Rows.map Grid.ofRows
private theorem box27034_13_gram266_run0_eq : (box27034_13_gram264_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_13_gram266_run0 := by decide +kernel

private theorem box27034_13_gram266_run : box27034_13_gram264_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_13_gram266_run0 :=
  box27034_13_gram266_run0_eq

private def box27034_13_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram266_run0 0 0 4 6 (-140980850685607) false).map Grid.toRows)
private def box27034_13_gram266_left : Option (Grid 12) := box27034_13_gram266_leftRows.map Grid.ofRows
private theorem box27034_13_gram266_left_eq : splitChild? row27034Orientation.signs box27034_13_gram266_run0 0 0 4 6 (-140980850685607) false = box27034_13_gram266_left := by decide +kernel

private def box27034_13_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram266_run0 0 0 4 6 (-140980850685607) true).map Grid.toRows)
private def box27034_13_gram266_right : Option (Grid 12) := box27034_13_gram266_rightRows.map Grid.ofRows
private theorem box27034_13_gram266_right_eq : splitChild? row27034Orientation.signs box27034_13_gram266_run0 0 0 4 6 (-140980850685607) true = box27034_13_gram266_right := by decide +kernel

private def box27034_13_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram266_left.bind (run row27034Orientation.signs 6 0x6240429692b6b96442b0b460))).map Grid.toRows)
private def box27034_13_gram267_run0 : Option (Grid 12) := box27034_13_gram267_run0Rows.map Grid.ofRows
private theorem box27034_13_gram267_run0_eq : (box27034_13_gram266_left.bind (run row27034Orientation.signs 6 0x6240429692b6b96442b0b460)) = box27034_13_gram267_run0 := by decide +kernel

private theorem box27034_13_gram267_run : box27034_13_gram266_left.bind (run row27034Orientation.signs 6 0x6240429692b6b96442b0b460) = box27034_13_gram267_run0 :=
  box27034_13_gram267_run0_eq

def box27034_13_gram267 : Tree 12 := .close 6 0x6240429692b6b96442b0b460
private theorem box27034_13_gram267_checked : box27034_13_gram267.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram266_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram267_run (by decide +kernel)

private def box27034_13_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram266_right.bind (run row27034Orientation.signs 5 0x429692b6b96442b0b460))).map Grid.toRows)
private def box27034_13_gram268_run0 : Option (Grid 12) := box27034_13_gram268_run0Rows.map Grid.ofRows
private theorem box27034_13_gram268_run0_eq : (box27034_13_gram266_right.bind (run row27034Orientation.signs 5 0x429692b6b96442b0b460)) = box27034_13_gram268_run0 := by decide +kernel

private theorem box27034_13_gram268_run : box27034_13_gram266_right.bind (run row27034Orientation.signs 5 0x429692b6b96442b0b460) = box27034_13_gram268_run0 :=
  box27034_13_gram268_run0_eq

def box27034_13_gram268 : Tree 12 := .close 5 0x429692b6b96442b0b460
private theorem box27034_13_gram268_checked : box27034_13_gram268.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram266_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram268_run (by decide +kernel)

def box27034_13_gram266 : Tree 12 := .split 1 0xb260 4 6 (-140980850685607) box27034_13_gram267 box27034_13_gram268
private theorem box27034_13_gram266_checked : box27034_13_gram266.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram264_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram266_run box27034_13_gram266_left_eq box27034_13_gram266_right_eq box27034_13_gram267_checked box27034_13_gram268_checked

def box27034_13_gram264 : Tree 12 := .split 1 0xb410 0 6 (140980850685605) box27034_13_gram265 box27034_13_gram266
private theorem box27034_13_gram264_checked : box27034_13_gram264.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram258_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram264_run box27034_13_gram264_left_eq box27034_13_gram264_right_eq box27034_13_gram265_checked box27034_13_gram266_checked

def box27034_13_gram258 : Tree 12 := .split 0 0x0 0 11 (45965854063984) box27034_13_gram259 box27034_13_gram264
private theorem box27034_13_gram258_checked : box27034_13_gram258.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram246_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram258_run box27034_13_gram258_left_eq box27034_13_gram258_right_eq box27034_13_gram259_checked box27034_13_gram264_checked

def box27034_13_gram246 : Tree 12 := .split 0 0x0 4 6 (-163640562402262) box27034_13_gram247 box27034_13_gram258
private theorem box27034_13_gram246_checked : box27034_13_gram246.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram245_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram246_run box27034_13_gram246_left_eq box27034_13_gram246_right_eq box27034_13_gram247_checked box27034_13_gram258_checked

private def box27034_13_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram245_right.bind (run row27034Orientation.signs 4 0x4261216061406120))).map Grid.toRows)
private def box27034_13_gram269_run0 : Option (Grid 12) := box27034_13_gram269_run0Rows.map Grid.ofRows
private theorem box27034_13_gram269_run0_eq : (box27034_13_gram245_right.bind (run row27034Orientation.signs 4 0x4261216061406120)) = box27034_13_gram269_run0 := by decide +kernel

private theorem box27034_13_gram269_run : box27034_13_gram245_right.bind (run row27034Orientation.signs 4 0x4261216061406120) = box27034_13_gram269_run0 :=
  box27034_13_gram269_run0_eq

private def box27034_13_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram269_run0 0 0 4 6 (-163640562402262) false).map Grid.toRows)
private def box27034_13_gram269_left : Option (Grid 12) := box27034_13_gram269_leftRows.map Grid.ofRows
private theorem box27034_13_gram269_left_eq : splitChild? row27034Orientation.signs box27034_13_gram269_run0 0 0 4 6 (-163640562402262) false = box27034_13_gram269_left := by decide +kernel

private def box27034_13_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram269_run0 0 0 4 6 (-163640562402262) true).map Grid.toRows)
private def box27034_13_gram269_right : Option (Grid 12) := box27034_13_gram269_rightRows.map Grid.ofRows
private theorem box27034_13_gram269_right_eq : splitChild? row27034Orientation.signs box27034_13_gram269_run0 0 0 4 6 (-163640562402262) true = box27034_13_gram269_right := by decide +kernel

private def box27034_13_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram269_left.bind (run row27034Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27034_13_gram270_run0 : Option (Grid 12) := box27034_13_gram270_run0Rows.map Grid.ofRows
private theorem box27034_13_gram270_run0_eq : (box27034_13_gram269_left.bind (run row27034Orientation.signs 1 0x6041)) = box27034_13_gram270_run0 := by decide +kernel

private theorem box27034_13_gram270_run : box27034_13_gram269_left.bind (run row27034Orientation.signs 1 0x6041) = box27034_13_gram270_run0 :=
  box27034_13_gram270_run0_eq

def box27034_13_gram270 : Tree 12 := .close 1 0x6041
private theorem box27034_13_gram270_checked : box27034_13_gram270.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram269_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram270_run (by decide +kernel)

private theorem box27034_13_gram271_run : box27034_13_gram269_right.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram269_right :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram269_right

private def box27034_13_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram269_right 0 0 0 6 (186300274118917) false).map Grid.toRows)
private def box27034_13_gram271_left : Option (Grid 12) := box27034_13_gram271_leftRows.map Grid.ofRows
private theorem box27034_13_gram271_left_eq : splitChild? row27034Orientation.signs box27034_13_gram269_right 0 0 0 6 (186300274118917) false = box27034_13_gram271_left := by decide +kernel

private def box27034_13_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram269_right 0 0 0 6 (186300274118917) true).map Grid.toRows)
private def box27034_13_gram271_right : Option (Grid 12) := box27034_13_gram271_rightRows.map Grid.ofRows
private theorem box27034_13_gram271_right_eq : splitChild? row27034Orientation.signs box27034_13_gram269_right 0 0 0 6 (186300274118917) true = box27034_13_gram271_right := by decide +kernel

private def box27034_13_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram271_left.bind (run row27034Orientation.signs 5 0xb26042b0b410b062b260))).map Grid.toRows)
private def box27034_13_gram272_run0 : Option (Grid 12) := box27034_13_gram272_run0Rows.map Grid.ofRows
private theorem box27034_13_gram272_run0_eq : (box27034_13_gram271_left.bind (run row27034Orientation.signs 5 0xb26042b0b410b062b260)) = box27034_13_gram272_run0 := by decide +kernel

private theorem box27034_13_gram272_run : box27034_13_gram271_left.bind (run row27034Orientation.signs 5 0xb26042b0b410b062b260) = box27034_13_gram272_run0 :=
  box27034_13_gram272_run0_eq

private def box27034_13_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram272_run0 0 0 4 6 (-140980850685607) false).map Grid.toRows)
private def box27034_13_gram272_left : Option (Grid 12) := box27034_13_gram272_leftRows.map Grid.ofRows
private theorem box27034_13_gram272_left_eq : splitChild? row27034Orientation.signs box27034_13_gram272_run0 0 0 4 6 (-140980850685607) false = box27034_13_gram272_left := by decide +kernel

private def box27034_13_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram272_run0 0 0 4 6 (-140980850685607) true).map Grid.toRows)
private def box27034_13_gram272_right : Option (Grid 12) := box27034_13_gram272_rightRows.map Grid.ofRows
private theorem box27034_13_gram272_right_eq : splitChild? row27034Orientation.signs box27034_13_gram272_run0 0 0 4 6 (-140980850685607) true = box27034_13_gram272_right := by decide +kernel

private def box27034_13_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram272_left.bind (run row27034Orientation.signs 20 0x423032104296329692b4b26142312140b42042969364b140321092b66394b964b460216063406140))).map Grid.toRows)
private def box27034_13_gram273_run0 : Option (Grid 12) := box27034_13_gram273_run0Rows.map Grid.ofRows
private theorem box27034_13_gram273_run0_eq : (box27034_13_gram272_left.bind (run row27034Orientation.signs 20 0x423032104296329692b4b26142312140b42042969364b140321092b66394b964b460216063406140)) = box27034_13_gram273_run0 := by decide +kernel

private theorem box27034_13_gram273_run : box27034_13_gram272_left.bind (run row27034Orientation.signs 20 0x423032104296329692b4b26142312140b42042969364b140321092b66394b964b460216063406140) = box27034_13_gram273_run0 :=
  box27034_13_gram273_run0_eq

def box27034_13_gram273 : Tree 12 := .close 20 0x423032104296329692b4b26142312140b42042969364b140321092b66394b964b460216063406140
private theorem box27034_13_gram273_checked : box27034_13_gram273.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram272_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram273_run (by decide +kernel)

private def box27034_13_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram272_right.bind (run row27034Orientation.signs 8 0x62404296923191433210936421606340))).map Grid.toRows)
private def box27034_13_gram274_run0 : Option (Grid 12) := box27034_13_gram274_run0Rows.map Grid.ofRows
private theorem box27034_13_gram274_run0_eq : (box27034_13_gram272_right.bind (run row27034Orientation.signs 8 0x62404296923191433210936421606340)) = box27034_13_gram274_run0 := by decide +kernel

private theorem box27034_13_gram274_run : box27034_13_gram272_right.bind (run row27034Orientation.signs 8 0x62404296923191433210936421606340) = box27034_13_gram274_run0 :=
  box27034_13_gram274_run0_eq

def box27034_13_gram274 : Tree 12 := .close 8 0x62404296923191433210936421606340
private theorem box27034_13_gram274_checked : box27034_13_gram274.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram272_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram274_run (by decide +kernel)

def box27034_13_gram272 : Tree 12 := .split 5 0xb26042b0b410b062b260 4 6 (-140980850685607) box27034_13_gram273 box27034_13_gram274
private theorem box27034_13_gram272_checked : box27034_13_gram272.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram271_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram272_run box27034_13_gram272_left_eq box27034_13_gram272_right_eq box27034_13_gram273_checked box27034_13_gram274_checked

private def box27034_13_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram271_right.bind (run row27034Orientation.signs 26 0x90439362906292316310321090b6b9649364916460b221b0b460b260b1606140b4106410631060b2b062b261b160216061406120))).map Grid.toRows)
private def box27034_13_gram275_run0 : Option (Grid 12) := box27034_13_gram275_run0Rows.map Grid.ofRows
private theorem box27034_13_gram275_run0_eq : (box27034_13_gram271_right.bind (run row27034Orientation.signs 26 0x90439362906292316310321090b6b9649364916460b221b0b460b260b1606140b4106410631060b2b062b261b160216061406120)) = box27034_13_gram275_run0 := by decide +kernel

private theorem box27034_13_gram275_run : box27034_13_gram271_right.bind (run row27034Orientation.signs 26 0x90439362906292316310321090b6b9649364916460b221b0b460b260b1606140b4106410631060b2b062b261b160216061406120) = box27034_13_gram275_run0 :=
  box27034_13_gram275_run0_eq

def box27034_13_gram275 : Tree 12 := .close 26 0x90439362906292316310321090b6b9649364916460b221b0b460b260b1606140b4106410631060b2b062b261b160216061406120
private theorem box27034_13_gram275_checked : box27034_13_gram275.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram271_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram275_run (by decide +kernel)

def box27034_13_gram271 : Tree 12 := .split 0 0x0 0 6 (186300274118917) box27034_13_gram272 box27034_13_gram275
private theorem box27034_13_gram271_checked : box27034_13_gram271.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram269_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram271_run box27034_13_gram271_left_eq box27034_13_gram271_right_eq box27034_13_gram272_checked box27034_13_gram275_checked

def box27034_13_gram269 : Tree 12 := .split 4 0x4261216061406120 4 6 (-163640562402262) box27034_13_gram270 box27034_13_gram271
private theorem box27034_13_gram269_checked : box27034_13_gram269.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram245_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram269_run box27034_13_gram269_left_eq box27034_13_gram269_right_eq box27034_13_gram270_checked box27034_13_gram271_checked

def box27034_13_gram245 : Tree 12 := .split 0 0x0 0 6 (163640562402261) box27034_13_gram246 box27034_13_gram269
private theorem box27034_13_gram245_checked : box27034_13_gram245.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram244_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram245_run box27034_13_gram245_left_eq box27034_13_gram245_right_eq box27034_13_gram246_checked box27034_13_gram269_checked

private theorem box27034_13_gram276_run : box27034_13_gram244_right.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram244_right :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram244_right

private def box27034_13_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram244_right 0 0 0 6 (163640562402261) false).map Grid.toRows)
private def box27034_13_gram276_left : Option (Grid 12) := box27034_13_gram276_leftRows.map Grid.ofRows
private theorem box27034_13_gram276_left_eq : splitChild? row27034Orientation.signs box27034_13_gram244_right 0 0 0 6 (163640562402261) false = box27034_13_gram276_left := by decide +kernel

private def box27034_13_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram244_right 0 0 0 6 (163640562402261) true).map Grid.toRows)
private def box27034_13_gram276_right : Option (Grid 12) := box27034_13_gram276_rightRows.map Grid.ofRows
private theorem box27034_13_gram276_right_eq : splitChild? row27034Orientation.signs box27034_13_gram244_right 0 0 0 6 (163640562402261) true = box27034_13_gram276_right := by decide +kernel

private theorem box27034_13_gram277_run : box27034_13_gram276_left.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram276_left :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram276_left

private def box27034_13_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram276_left 0 0 4 6 (-163640562402262) false).map Grid.toRows)
private def box27034_13_gram277_left : Option (Grid 12) := box27034_13_gram277_leftRows.map Grid.ofRows
private theorem box27034_13_gram277_left_eq : splitChild? row27034Orientation.signs box27034_13_gram276_left 0 0 4 6 (-163640562402262) false = box27034_13_gram277_left := by decide +kernel

private def box27034_13_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram276_left 0 0 4 6 (-163640562402262) true).map Grid.toRows)
private def box27034_13_gram277_right : Option (Grid 12) := box27034_13_gram277_rightRows.map Grid.ofRows
private theorem box27034_13_gram277_right_eq : splitChild? row27034Orientation.signs box27034_13_gram276_left 0 0 4 6 (-163640562402262) true = box27034_13_gram277_right := by decide +kernel

private def box27034_13_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram277_left.bind (run row27034Orientation.signs 5 0x9364b496639442606340))).map Grid.toRows)
private def box27034_13_gram278_run0 : Option (Grid 12) := box27034_13_gram278_run0Rows.map Grid.ofRows
private theorem box27034_13_gram278_run0_eq : (box27034_13_gram277_left.bind (run row27034Orientation.signs 5 0x9364b496639442606340)) = box27034_13_gram278_run0 := by decide +kernel

private theorem box27034_13_gram278_run : box27034_13_gram277_left.bind (run row27034Orientation.signs 5 0x9364b496639442606340) = box27034_13_gram278_run0 :=
  box27034_13_gram278_run0_eq

private def box27034_13_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram278_run0 0 0 0 11 (92535605998724) false).map Grid.toRows)
private def box27034_13_gram278_left : Option (Grid 12) := box27034_13_gram278_leftRows.map Grid.ofRows
private theorem box27034_13_gram278_left_eq : splitChild? row27034Orientation.signs box27034_13_gram278_run0 0 0 0 11 (92535605998724) false = box27034_13_gram278_left := by decide +kernel

private def box27034_13_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram278_run0 0 0 0 11 (92535605998724) true).map Grid.toRows)
private def box27034_13_gram278_right : Option (Grid 12) := box27034_13_gram278_rightRows.map Grid.ofRows
private theorem box27034_13_gram278_right_eq : splitChild? row27034Orientation.signs box27034_13_gram278_run0 0 0 0 11 (92535605998724) true = box27034_13_gram278_right := by decide +kernel

private def box27034_13_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram278_left.bind (run row27034Orientation.signs 3 0xb310b140b410))).map Grid.toRows)
private def box27034_13_gram279_run0 : Option (Grid 12) := box27034_13_gram279_run0Rows.map Grid.ofRows
private theorem box27034_13_gram279_run0_eq : (box27034_13_gram278_left.bind (run row27034Orientation.signs 3 0xb310b140b410)) = box27034_13_gram279_run0 := by decide +kernel

private theorem box27034_13_gram279_run : box27034_13_gram278_left.bind (run row27034Orientation.signs 3 0xb310b140b410) = box27034_13_gram279_run0 :=
  box27034_13_gram279_run0_eq

private def box27034_13_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram279_run0 0 0 0 6 (140980850685605) false).map Grid.toRows)
private def box27034_13_gram279_left : Option (Grid 12) := box27034_13_gram279_leftRows.map Grid.ofRows
private theorem box27034_13_gram279_left_eq : splitChild? row27034Orientation.signs box27034_13_gram279_run0 0 0 0 6 (140980850685605) false = box27034_13_gram279_left := by decide +kernel

private def box27034_13_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram279_run0 0 0 0 6 (140980850685605) true).map Grid.toRows)
private def box27034_13_gram279_right : Option (Grid 12) := box27034_13_gram279_rightRows.map Grid.ofRows
private theorem box27034_13_gram279_right_eq : splitChild? row27034Orientation.signs box27034_13_gram279_run0 0 0 0 6 (140980850685605) true = box27034_13_gram279_right := by decide +kernel

private def box27034_13_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram279_left.bind (run row27034Orientation.signs 4 0x4231321021b0b260))).map Grid.toRows)
private def box27034_13_gram280_run0 : Option (Grid 12) := box27034_13_gram280_run0Rows.map Grid.ofRows
private theorem box27034_13_gram280_run0_eq : (box27034_13_gram279_left.bind (run row27034Orientation.signs 4 0x4231321021b0b260)) = box27034_13_gram280_run0 := by decide +kernel

private theorem box27034_13_gram280_run : box27034_13_gram279_left.bind (run row27034Orientation.signs 4 0x4231321021b0b260) = box27034_13_gram280_run0 :=
  box27034_13_gram280_run0_eq

private def box27034_13_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram280_run0 0 0 4 6 (-186300274118918) false).map Grid.toRows)
private def box27034_13_gram280_left : Option (Grid 12) := box27034_13_gram280_leftRows.map Grid.ofRows
private theorem box27034_13_gram280_left_eq : splitChild? row27034Orientation.signs box27034_13_gram280_run0 0 0 4 6 (-186300274118918) false = box27034_13_gram280_left := by decide +kernel

private def box27034_13_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram280_run0 0 0 4 6 (-186300274118918) true).map Grid.toRows)
private def box27034_13_gram280_right : Option (Grid 12) := box27034_13_gram280_rightRows.map Grid.ofRows
private theorem box27034_13_gram280_right_eq : splitChild? row27034Orientation.signs box27034_13_gram280_run0 0 0 4 6 (-186300274118918) true = box27034_13_gram280_right := by decide +kernel

private def box27034_13_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram280_left.bind (run row27034Orientation.signs 15 0x3194916292b0b9639063906221b0b14092b6b49663949364b96363406140))).map Grid.toRows)
private def box27034_13_gram281_run0 : Option (Grid 12) := box27034_13_gram281_run0Rows.map Grid.ofRows
private theorem box27034_13_gram281_run0_eq : (box27034_13_gram280_left.bind (run row27034Orientation.signs 15 0x3194916292b0b9639063906221b0b14092b6b49663949364b96363406140)) = box27034_13_gram281_run0 := by decide +kernel

private theorem box27034_13_gram281_run : box27034_13_gram280_left.bind (run row27034Orientation.signs 15 0x3194916292b0b9639063906221b0b14092b6b49663949364b96363406140) = box27034_13_gram281_run0 :=
  box27034_13_gram281_run0_eq

def box27034_13_gram281 : Tree 12 := .close 15 0x3194916292b0b9639063906221b0b14092b6b49663949364b96363406140
private theorem box27034_13_gram281_checked : box27034_13_gram281.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram280_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram281_run (by decide +kernel)

private def box27034_13_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram280_right.bind (run row27034Orientation.signs 7 0x62406420429692b3b96393644260))).map Grid.toRows)
private def box27034_13_gram282_run0 : Option (Grid 12) := box27034_13_gram282_run0Rows.map Grid.ofRows
private theorem box27034_13_gram282_run0_eq : (box27034_13_gram280_right.bind (run row27034Orientation.signs 7 0x62406420429692b3b96393644260)) = box27034_13_gram282_run0 := by decide +kernel

private theorem box27034_13_gram282_run : box27034_13_gram280_right.bind (run row27034Orientation.signs 7 0x62406420429692b3b96393644260) = box27034_13_gram282_run0 :=
  box27034_13_gram282_run0_eq

def box27034_13_gram282 : Tree 12 := .close 7 0x62406420429692b3b96393644260
private theorem box27034_13_gram282_checked : box27034_13_gram282.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram280_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram282_run (by decide +kernel)

def box27034_13_gram280 : Tree 12 := .split 4 0x4231321021b0b260 4 6 (-186300274118918) box27034_13_gram281 box27034_13_gram282
private theorem box27034_13_gram280_checked : box27034_13_gram280.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram279_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram280_run box27034_13_gram280_left_eq box27034_13_gram280_right_eq box27034_13_gram281_checked box27034_13_gram282_checked

private def box27034_13_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram279_right.bind (run row27034Orientation.signs 32 0x3194916261329241423132402140429692b4916232414231b49021409062429692b492b04296b9639063914392b09364b9639063906242316310321092b69364b96321b0b260634061406120))).map Grid.toRows)
private def box27034_13_gram283_run0 : Option (Grid 12) := box27034_13_gram283_run0Rows.map Grid.ofRows
private theorem box27034_13_gram283_run0_eq : (box27034_13_gram279_right.bind (run row27034Orientation.signs 32 0x3194916261329241423132402140429692b4916232414231b49021409062429692b492b04296b9639063914392b09364b9639063906242316310321092b69364b96321b0b260634061406120)) = box27034_13_gram283_run0 := by decide +kernel

private def box27034_13_gram283_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram283_run0.bind (run row27034Orientation.signs 6 0x319491626132924142313240))).map Grid.toRows)
private def box27034_13_gram283_run32 : Option (Grid 12) := box27034_13_gram283_run32Rows.map Grid.ofRows
private theorem box27034_13_gram283_run32_eq : (box27034_13_gram283_run0.bind (run row27034Orientation.signs 6 0x319491626132924142313240)) = box27034_13_gram283_run32 := by decide +kernel

private theorem box27034_13_gram283_run : box27034_13_gram279_right.bind (run row27034Orientation.signs 38 0x3194916261329241423132402140429692b4916232414231b49021409062429692b492b04296b9639063914392b09364b9639063906242316310321092b69364b96321b0b260634061406120) = box27034_13_gram283_run32 :=
  run_from_eq row27034Orientation.signs 32 6 0x3194916261329241423132402140429692b4916232414231b49021409062429692b492b04296b9639063914392b09364b9639063906242316310321092b69364b96321b0b260634061406120 box27034_13_gram283_run0_eq (box27034_13_gram283_run32_eq)

def box27034_13_gram283 : Tree 12 := .close 38 0x3194916261329241423132402140429692b4916232414231b49021409062429692b492b04296b9639063914392b09364b9639063906242316310321092b69364b96321b0b260634061406120
private theorem box27034_13_gram283_checked : box27034_13_gram283.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram279_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram283_run (by decide +kernel)

def box27034_13_gram279 : Tree 12 := .split 3 0xb310b140b410 0 6 (140980850685605) box27034_13_gram280 box27034_13_gram283
private theorem box27034_13_gram279_checked : box27034_13_gram279.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram278_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram279_run box27034_13_gram279_left_eq box27034_13_gram279_right_eq box27034_13_gram280_checked box27034_13_gram283_checked

private def box27034_13_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram278_right.bind (run row27034Orientation.signs 1 0xb140))).map Grid.toRows)
private def box27034_13_gram284_run0 : Option (Grid 12) := box27034_13_gram284_run0Rows.map Grid.ofRows
private theorem box27034_13_gram284_run0_eq : (box27034_13_gram278_right.bind (run row27034Orientation.signs 1 0xb140)) = box27034_13_gram284_run0 := by decide +kernel

private theorem box27034_13_gram284_run : box27034_13_gram278_right.bind (run row27034Orientation.signs 1 0xb140) = box27034_13_gram284_run0 :=
  box27034_13_gram284_run0_eq

private def box27034_13_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram284_run0 0 0 0 6 (140980850685605) false).map Grid.toRows)
private def box27034_13_gram284_left : Option (Grid 12) := box27034_13_gram284_leftRows.map Grid.ofRows
private theorem box27034_13_gram284_left_eq : splitChild? row27034Orientation.signs box27034_13_gram284_run0 0 0 0 6 (140980850685605) false = box27034_13_gram284_left := by decide +kernel

private def box27034_13_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram284_run0 0 0 0 6 (140980850685605) true).map Grid.toRows)
private def box27034_13_gram284_right : Option (Grid 12) := box27034_13_gram284_rightRows.map Grid.ofRows
private theorem box27034_13_gram284_right_eq : splitChild? row27034Orientation.signs box27034_13_gram284_run0 0 0 0 6 (140980850685605) true = box27034_13_gram284_right := by decide +kernel

private def box27034_13_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram284_left.bind (run row27034Orientation.signs 6 0x4231b310b120321021b0b260))).map Grid.toRows)
private def box27034_13_gram285_run0 : Option (Grid 12) := box27034_13_gram285_run0Rows.map Grid.ofRows
private theorem box27034_13_gram285_run0_eq : (box27034_13_gram284_left.bind (run row27034Orientation.signs 6 0x4231b310b120321021b0b260)) = box27034_13_gram285_run0 := by decide +kernel

private theorem box27034_13_gram285_run : box27034_13_gram284_left.bind (run row27034Orientation.signs 6 0x4231b310b120321021b0b260) = box27034_13_gram285_run0 :=
  box27034_13_gram285_run0_eq

private def box27034_13_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram285_run0 0 0 4 6 (-186300274118918) false).map Grid.toRows)
private def box27034_13_gram285_left : Option (Grid 12) := box27034_13_gram285_leftRows.map Grid.ofRows
private theorem box27034_13_gram285_left_eq : splitChild? row27034Orientation.signs box27034_13_gram285_run0 0 0 4 6 (-186300274118918) false = box27034_13_gram285_left := by decide +kernel

private def box27034_13_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram285_run0 0 0 4 6 (-186300274118918) true).map Grid.toRows)
private def box27034_13_gram285_right : Option (Grid 12) := box27034_13_gram285_rightRows.map Grid.ofRows
private theorem box27034_13_gram285_right_eq : splitChild? row27034Orientation.signs box27034_13_gram285_run0 0 0 4 6 (-186300274118918) true = box27034_13_gram285_right := by decide +kernel

private def box27034_13_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram285_left.bind (run row27034Orientation.signs 23 0x3194916292b02140429692b492b3b963b46390639062423121b0b14092b6b49642966394936492b3b96363406140))).map Grid.toRows)
private def box27034_13_gram286_run0 : Option (Grid 12) := box27034_13_gram286_run0Rows.map Grid.ofRows
private theorem box27034_13_gram286_run0_eq : (box27034_13_gram285_left.bind (run row27034Orientation.signs 23 0x3194916292b02140429692b492b3b963b46390639062423121b0b14092b6b49642966394936492b3b96363406140)) = box27034_13_gram286_run0 := by decide +kernel

private theorem box27034_13_gram286_run : box27034_13_gram285_left.bind (run row27034Orientation.signs 23 0x3194916292b02140429692b492b3b963b46390639062423121b0b14092b6b49642966394936492b3b96363406140) = box27034_13_gram286_run0 :=
  box27034_13_gram286_run0_eq

def box27034_13_gram286 : Tree 12 := .close 23 0x3194916292b02140429692b492b3b963b46390639062423121b0b14092b6b49642966394936492b3b96363406140
private theorem box27034_13_gram286_checked : box27034_13_gram286.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram285_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram286_run (by decide +kernel)

private def box27034_13_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram285_right.bind (run row27034Orientation.signs 7 0x6420429692b3b963936442606340))).map Grid.toRows)
private def box27034_13_gram287_run0 : Option (Grid 12) := box27034_13_gram287_run0Rows.map Grid.ofRows
private theorem box27034_13_gram287_run0_eq : (box27034_13_gram285_right.bind (run row27034Orientation.signs 7 0x6420429692b3b963936442606340)) = box27034_13_gram287_run0 := by decide +kernel

private theorem box27034_13_gram287_run : box27034_13_gram285_right.bind (run row27034Orientation.signs 7 0x6420429692b3b963936442606340) = box27034_13_gram287_run0 :=
  box27034_13_gram287_run0_eq

def box27034_13_gram287 : Tree 12 := .close 7 0x6420429692b3b963936442606340
private theorem box27034_13_gram287_checked : box27034_13_gram287.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram285_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram287_run (by decide +kernel)

def box27034_13_gram285 : Tree 12 := .split 6 0x4231b310b120321021b0b260 4 6 (-186300274118918) box27034_13_gram286 box27034_13_gram287
private theorem box27034_13_gram285_checked : box27034_13_gram285.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram284_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram285_run box27034_13_gram285_left_eq box27034_13_gram285_right_eq box27034_13_gram286_checked box27034_13_gram287_checked

private def box27034_13_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram284_right.bind (run row27034Orientation.signs 32 0x9143936291429241423163213240214042303210429692b49162324142312140429692b44231b4103210429692b3b963914321b0b120b3103210936421b0b260b160634061406120))).map Grid.toRows)
private def box27034_13_gram288_run0 : Option (Grid 12) := box27034_13_gram288_run0Rows.map Grid.ofRows
private theorem box27034_13_gram288_run0_eq : (box27034_13_gram284_right.bind (run row27034Orientation.signs 32 0x9143936291429241423163213240214042303210429692b49162324142312140429692b44231b4103210429692b3b963914321b0b120b3103210936421b0b260b160634061406120)) = box27034_13_gram288_run0 := by decide +kernel

private def box27034_13_gram288_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram288_run0.bind (run row27034Orientation.signs 4 0x9143936291429241))).map Grid.toRows)
private def box27034_13_gram288_run32 : Option (Grid 12) := box27034_13_gram288_run32Rows.map Grid.ofRows
private theorem box27034_13_gram288_run32_eq : (box27034_13_gram288_run0.bind (run row27034Orientation.signs 4 0x9143936291429241)) = box27034_13_gram288_run32 := by decide +kernel

private theorem box27034_13_gram288_run : box27034_13_gram284_right.bind (run row27034Orientation.signs 36 0x9143936291429241423163213240214042303210429692b49162324142312140429692b44231b4103210429692b3b963914321b0b120b3103210936421b0b260b160634061406120) = box27034_13_gram288_run32 :=
  run_from_eq row27034Orientation.signs 32 4 0x9143936291429241423163213240214042303210429692b49162324142312140429692b44231b4103210429692b3b963914321b0b120b3103210936421b0b260b160634061406120 box27034_13_gram288_run0_eq (box27034_13_gram288_run32_eq)

def box27034_13_gram288 : Tree 12 := .close 36 0x9143936291429241423163213240214042303210429692b49162324142312140429692b44231b4103210429692b3b963914321b0b120b3103210936421b0b260b160634061406120
private theorem box27034_13_gram288_checked : box27034_13_gram288.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram284_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram288_run (by decide +kernel)

def box27034_13_gram284 : Tree 12 := .split 1 0xb140 0 6 (140980850685605) box27034_13_gram285 box27034_13_gram288
private theorem box27034_13_gram284_checked : box27034_13_gram284.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram278_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram284_run box27034_13_gram284_left_eq box27034_13_gram284_right_eq box27034_13_gram285_checked box27034_13_gram288_checked

def box27034_13_gram278 : Tree 12 := .split 5 0x9364b496639442606340 0 11 (92535605998724) box27034_13_gram279 box27034_13_gram284
private theorem box27034_13_gram278_checked : box27034_13_gram278.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram277_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram278_run box27034_13_gram278_left_eq box27034_13_gram278_right_eq box27034_13_gram279_checked box27034_13_gram284_checked

private theorem box27034_13_gram289_run : box27034_13_gram277_right.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram277_right :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram277_right

private def box27034_13_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram277_right 0 0 0 11 (92535605998724) false).map Grid.toRows)
private def box27034_13_gram289_left : Option (Grid 12) := box27034_13_gram289_leftRows.map Grid.ofRows
private theorem box27034_13_gram289_left_eq : splitChild? row27034Orientation.signs box27034_13_gram277_right 0 0 0 11 (92535605998724) false = box27034_13_gram289_left := by decide +kernel

private def box27034_13_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram277_right 0 0 0 11 (92535605998724) true).map Grid.toRows)
private def box27034_13_gram289_right : Option (Grid 12) := box27034_13_gram289_rightRows.map Grid.ofRows
private theorem box27034_13_gram289_right_eq : splitChild? row27034Orientation.signs box27034_13_gram277_right 0 0 0 11 (92535605998724) true = box27034_13_gram289_right := by decide +kernel

private def box27034_13_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram289_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_13_gram290_run0 : Option (Grid 12) := box27034_13_gram290_run0Rows.map Grid.ofRows
private theorem box27034_13_gram290_run0_eq : (box27034_13_gram289_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_13_gram290_run0 := by decide +kernel

private theorem box27034_13_gram290_run : box27034_13_gram289_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_13_gram290_run0 :=
  box27034_13_gram290_run0_eq

private def box27034_13_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram290_run0 0 0 0 6 (140980850685605) false).map Grid.toRows)
private def box27034_13_gram290_left : Option (Grid 12) := box27034_13_gram290_leftRows.map Grid.ofRows
private theorem box27034_13_gram290_left_eq : splitChild? row27034Orientation.signs box27034_13_gram290_run0 0 0 0 6 (140980850685605) false = box27034_13_gram290_left := by decide +kernel

private def box27034_13_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram290_run0 0 0 0 6 (140980850685605) true).map Grid.toRows)
private def box27034_13_gram290_right : Option (Grid 12) := box27034_13_gram290_rightRows.map Grid.ofRows
private theorem box27034_13_gram290_right_eq : splitChild? row27034Orientation.signs box27034_13_gram290_run0 0 0 0 6 (140980850685605) true = box27034_13_gram290_right := by decide +kernel

private def box27034_13_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram290_left.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_13_gram291_run0 : Option (Grid 12) := box27034_13_gram291_run0Rows.map Grid.ofRows
private theorem box27034_13_gram291_run0_eq : (box27034_13_gram290_left.bind (run row27034Orientation.signs 1 0xb260)) = box27034_13_gram291_run0 := by decide +kernel

private theorem box27034_13_gram291_run : box27034_13_gram290_left.bind (run row27034Orientation.signs 1 0xb260) = box27034_13_gram291_run0 :=
  box27034_13_gram291_run0_eq

private def box27034_13_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram291_run0 0 0 4 6 (-140980850685607) false).map Grid.toRows)
private def box27034_13_gram291_left : Option (Grid 12) := box27034_13_gram291_leftRows.map Grid.ofRows
private theorem box27034_13_gram291_left_eq : splitChild? row27034Orientation.signs box27034_13_gram291_run0 0 0 4 6 (-140980850685607) false = box27034_13_gram291_left := by decide +kernel

private def box27034_13_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram291_run0 0 0 4 6 (-140980850685607) true).map Grid.toRows)
private def box27034_13_gram291_right : Option (Grid 12) := box27034_13_gram291_rightRows.map Grid.ofRows
private theorem box27034_13_gram291_right_eq : splitChild? row27034Orientation.signs box27034_13_gram291_run0 0 0 4 6 (-140980850685607) true = box27034_13_gram291_right := by decide +kernel

private def box27034_13_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram291_left.bind (run row27034Orientation.signs 16 0x209692b490b4b96492b3b963b3406340324090b6b4966394936442b0b4606340))).map Grid.toRows)
private def box27034_13_gram292_run0 : Option (Grid 12) := box27034_13_gram292_run0Rows.map Grid.ofRows
private theorem box27034_13_gram292_run0_eq : (box27034_13_gram291_left.bind (run row27034Orientation.signs 16 0x209692b490b4b96492b3b963b3406340324090b6b4966394936442b0b4606340)) = box27034_13_gram292_run0 := by decide +kernel

private theorem box27034_13_gram292_run : box27034_13_gram291_left.bind (run row27034Orientation.signs 16 0x209692b490b4b96492b3b963b3406340324090b6b4966394936442b0b4606340) = box27034_13_gram292_run0 :=
  box27034_13_gram292_run0_eq

def box27034_13_gram292 : Tree 12 := .close 16 0x209692b490b4b96492b3b963b3406340324090b6b4966394936442b0b4606340
private theorem box27034_13_gram292_checked : box27034_13_gram292.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram291_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram292_run (by decide +kernel)

private def box27034_13_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram291_right.bind (run row27034Orientation.signs 4 0x4296926442b0b460))).map Grid.toRows)
private def box27034_13_gram293_run0 : Option (Grid 12) := box27034_13_gram293_run0Rows.map Grid.ofRows
private theorem box27034_13_gram293_run0_eq : (box27034_13_gram291_right.bind (run row27034Orientation.signs 4 0x4296926442b0b460)) = box27034_13_gram293_run0 := by decide +kernel

private theorem box27034_13_gram293_run : box27034_13_gram291_right.bind (run row27034Orientation.signs 4 0x4296926442b0b460) = box27034_13_gram293_run0 :=
  box27034_13_gram293_run0_eq

def box27034_13_gram293 : Tree 12 := .close 4 0x4296926442b0b460
private theorem box27034_13_gram293_checked : box27034_13_gram293.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram291_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram293_run (by decide +kernel)

def box27034_13_gram291 : Tree 12 := .split 1 0xb260 4 6 (-140980850685607) box27034_13_gram292 box27034_13_gram293
private theorem box27034_13_gram291_checked : box27034_13_gram291.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram290_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram291_run box27034_13_gram291_left_eq box27034_13_gram291_right_eq box27034_13_gram292_checked box27034_13_gram293_checked

private def box27034_13_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram290_right.bind (run row27034Orientation.signs 4 0x42b021b0b2604260))).map Grid.toRows)
private def box27034_13_gram294_run0 : Option (Grid 12) := box27034_13_gram294_run0Rows.map Grid.ofRows
private theorem box27034_13_gram294_run0_eq : (box27034_13_gram290_right.bind (run row27034Orientation.signs 4 0x42b021b0b2604260)) = box27034_13_gram294_run0 := by decide +kernel

private theorem box27034_13_gram294_run : box27034_13_gram290_right.bind (run row27034Orientation.signs 4 0x42b021b0b2604260) = box27034_13_gram294_run0 :=
  box27034_13_gram294_run0_eq

private def box27034_13_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram294_run0 0 0 4 6 (-140980850685607) false).map Grid.toRows)
private def box27034_13_gram294_left : Option (Grid 12) := box27034_13_gram294_leftRows.map Grid.ofRows
private theorem box27034_13_gram294_left_eq : splitChild? row27034Orientation.signs box27034_13_gram294_run0 0 0 4 6 (-140980850685607) false = box27034_13_gram294_left := by decide +kernel

private def box27034_13_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram294_run0 0 0 4 6 (-140980850685607) true).map Grid.toRows)
private def box27034_13_gram294_right : Option (Grid 12) := box27034_13_gram294_rightRows.map Grid.ofRows
private theorem box27034_13_gram294_right_eq : splitChild? row27034Orientation.signs box27034_13_gram294_run0 0 0 4 6 (-140980850685607) true = box27034_13_gram294_right := by decide +kernel

private def box27034_13_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram294_left.bind (run row27034Orientation.signs 12 0x6420429692b3b9633210936421b06340b140b31063944260))).map Grid.toRows)
private def box27034_13_gram295_run0 : Option (Grid 12) := box27034_13_gram295_run0Rows.map Grid.ofRows
private theorem box27034_13_gram295_run0_eq : (box27034_13_gram294_left.bind (run row27034Orientation.signs 12 0x6420429692b3b9633210936421b06340b140b31063944260)) = box27034_13_gram295_run0 := by decide +kernel

private theorem box27034_13_gram295_run : box27034_13_gram294_left.bind (run row27034Orientation.signs 12 0x6420429692b3b9633210936421b06340b140b31063944260) = box27034_13_gram295_run0 :=
  box27034_13_gram295_run0_eq

def box27034_13_gram295 : Tree 12 := .close 12 0x6420429692b3b9633210936421b06340b140b31063944260
private theorem box27034_13_gram295_checked : box27034_13_gram295.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram294_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram295_run (by decide +kernel)

private def box27034_13_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram294_right.bind (run row27034Orientation.signs 8 0x429692b3b963b3103210936442606340))).map Grid.toRows)
private def box27034_13_gram296_run0 : Option (Grid 12) := box27034_13_gram296_run0Rows.map Grid.ofRows
private theorem box27034_13_gram296_run0_eq : (box27034_13_gram294_right.bind (run row27034Orientation.signs 8 0x429692b3b963b3103210936442606340)) = box27034_13_gram296_run0 := by decide +kernel

private theorem box27034_13_gram296_run : box27034_13_gram294_right.bind (run row27034Orientation.signs 8 0x429692b3b963b3103210936442606340) = box27034_13_gram296_run0 :=
  box27034_13_gram296_run0_eq

def box27034_13_gram296 : Tree 12 := .close 8 0x429692b3b963b3103210936442606340
private theorem box27034_13_gram296_checked : box27034_13_gram296.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram294_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram296_run (by decide +kernel)

def box27034_13_gram294 : Tree 12 := .split 4 0x42b021b0b2604260 4 6 (-140980850685607) box27034_13_gram295 box27034_13_gram296
private theorem box27034_13_gram294_checked : box27034_13_gram294.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram290_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram294_run box27034_13_gram294_left_eq box27034_13_gram294_right_eq box27034_13_gram295_checked box27034_13_gram296_checked

def box27034_13_gram290 : Tree 12 := .split 1 0xb410 0 6 (140980850685605) box27034_13_gram291 box27034_13_gram294
private theorem box27034_13_gram290_checked : box27034_13_gram290.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram289_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram290_run box27034_13_gram290_left_eq box27034_13_gram290_right_eq box27034_13_gram291_checked box27034_13_gram294_checked

private def box27034_13_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram289_right.bind (run row27034Orientation.signs 7 0x42314210321021b0b260b430b130))).map Grid.toRows)
private def box27034_13_gram297_run0 : Option (Grid 12) := box27034_13_gram297_run0Rows.map Grid.ofRows
private theorem box27034_13_gram297_run0_eq : (box27034_13_gram289_right.bind (run row27034Orientation.signs 7 0x42314210321021b0b260b430b130)) = box27034_13_gram297_run0 := by decide +kernel

private theorem box27034_13_gram297_run : box27034_13_gram289_right.bind (run row27034Orientation.signs 7 0x42314210321021b0b260b430b130) = box27034_13_gram297_run0 :=
  box27034_13_gram297_run0_eq

private def box27034_13_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram297_run0 0 0 0 6 (140980850685605) false).map Grid.toRows)
private def box27034_13_gram297_left : Option (Grid 12) := box27034_13_gram297_leftRows.map Grid.ofRows
private theorem box27034_13_gram297_left_eq : splitChild? row27034Orientation.signs box27034_13_gram297_run0 0 0 0 6 (140980850685605) false = box27034_13_gram297_left := by decide +kernel

private def box27034_13_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram297_run0 0 0 0 6 (140980850685605) true).map Grid.toRows)
private def box27034_13_gram297_right : Option (Grid 12) := box27034_13_gram297_rightRows.map Grid.ofRows
private theorem box27034_13_gram297_right_eq : splitChild? row27034Orientation.signs box27034_13_gram297_run0 0 0 0 6 (140980850685605) true = box27034_13_gram297_right := by decide +kernel

private def box27034_13_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram297_left.bind (run row27034Orientation.signs 2 0x9062b260))).map Grid.toRows)
private def box27034_13_gram298_run0 : Option (Grid 12) := box27034_13_gram298_run0Rows.map Grid.ofRows
private theorem box27034_13_gram298_run0_eq : (box27034_13_gram297_left.bind (run row27034Orientation.signs 2 0x9062b260)) = box27034_13_gram298_run0 := by decide +kernel

private theorem box27034_13_gram298_run : box27034_13_gram297_left.bind (run row27034Orientation.signs 2 0x9062b260) = box27034_13_gram298_run0 :=
  box27034_13_gram298_run0_eq

private def box27034_13_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram298_run0 0 0 4 6 (-140980850685607) false).map Grid.toRows)
private def box27034_13_gram298_left : Option (Grid 12) := box27034_13_gram298_leftRows.map Grid.ofRows
private theorem box27034_13_gram298_left_eq : splitChild? row27034Orientation.signs box27034_13_gram298_run0 0 0 4 6 (-140980850685607) false = box27034_13_gram298_left := by decide +kernel

private def box27034_13_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram298_run0 0 0 4 6 (-140980850685607) true).map Grid.toRows)
private def box27034_13_gram298_right : Option (Grid 12) := box27034_13_gram298_rightRows.map Grid.ofRows
private theorem box27034_13_gram298_right_eq : splitChild? row27034Orientation.signs box27034_13_gram298_run0 0 0 4 6 (-140980850685607) true = box27034_13_gram298_right := by decide +kernel

private def box27034_13_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram298_left.bind (run row27034Orientation.signs 14 0x209692b490b4b964906342b0b460b4106310b4969364b16063406140))).map Grid.toRows)
private def box27034_13_gram299_run0 : Option (Grid 12) := box27034_13_gram299_run0Rows.map Grid.ofRows
private theorem box27034_13_gram299_run0_eq : (box27034_13_gram298_left.bind (run row27034Orientation.signs 14 0x209692b490b4b964906342b0b460b4106310b4969364b16063406140)) = box27034_13_gram299_run0 := by decide +kernel

private theorem box27034_13_gram299_run : box27034_13_gram298_left.bind (run row27034Orientation.signs 14 0x209692b490b4b964906342b0b460b4106310b4969364b16063406140) = box27034_13_gram299_run0 :=
  box27034_13_gram299_run0_eq

def box27034_13_gram299 : Tree 12 := .close 14 0x209692b490b4b964906342b0b460b4106310b4969364b16063406140
private theorem box27034_13_gram299_checked : box27034_13_gram299.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram298_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram299_run (by decide +kernel)

private def box27034_13_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram298_right.bind (run row27034Orientation.signs 18 0x609490649053904390629541504154b0b46092b6b9649364b46350b1b321b16063406140))).map Grid.toRows)
private def box27034_13_gram300_run0 : Option (Grid 12) := box27034_13_gram300_run0Rows.map Grid.ofRows
private theorem box27034_13_gram300_run0_eq : (box27034_13_gram298_right.bind (run row27034Orientation.signs 18 0x609490649053904390629541504154b0b46092b6b9649364b46350b1b321b16063406140)) = box27034_13_gram300_run0 := by decide +kernel

private theorem box27034_13_gram300_run : box27034_13_gram298_right.bind (run row27034Orientation.signs 18 0x609490649053904390629541504154b0b46092b6b9649364b46350b1b321b16063406140) = box27034_13_gram300_run0 :=
  box27034_13_gram300_run0_eq

def box27034_13_gram300 : Tree 12 := .close 18 0x609490649053904390629541504154b0b46092b6b9649364b46350b1b321b16063406140
private theorem box27034_13_gram300_checked : box27034_13_gram300.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram298_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram300_run (by decide +kernel)

def box27034_13_gram298 : Tree 12 := .split 2 0x9062b260 4 6 (-140980850685607) box27034_13_gram299 box27034_13_gram300
private theorem box27034_13_gram298_checked : box27034_13_gram298.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram297_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram298_run box27034_13_gram298_left_eq box27034_13_gram298_right_eq box27034_13_gram299_checked box27034_13_gram300_checked

private def box27034_13_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram297_right.bind (run row27034Orientation.signs 4 0xb410b12090b6b260))).map Grid.toRows)
private def box27034_13_gram301_run0 : Option (Grid 12) := box27034_13_gram301_run0Rows.map Grid.ofRows
private theorem box27034_13_gram301_run0_eq : (box27034_13_gram297_right.bind (run row27034Orientation.signs 4 0xb410b12090b6b260)) = box27034_13_gram301_run0 := by decide +kernel

private theorem box27034_13_gram301_run : box27034_13_gram297_right.bind (run row27034Orientation.signs 4 0xb410b12090b6b260) = box27034_13_gram301_run0 :=
  box27034_13_gram301_run0_eq

private def box27034_13_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram301_run0 0 0 4 6 (-140980850685607) false).map Grid.toRows)
private def box27034_13_gram301_left : Option (Grid 12) := box27034_13_gram301_leftRows.map Grid.ofRows
private theorem box27034_13_gram301_left_eq : splitChild? row27034Orientation.signs box27034_13_gram301_run0 0 0 4 6 (-140980850685607) false = box27034_13_gram301_left := by decide +kernel

private def box27034_13_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram301_run0 0 0 4 6 (-140980850685607) true).map Grid.toRows)
private def box27034_13_gram301_right : Option (Grid 12) := box27034_13_gram301_rightRows.map Grid.ofRows
private theorem box27034_13_gram301_right_eq : splitChild? row27034Orientation.signs box27034_13_gram301_run0 0 0 4 6 (-140980850685607) true = box27034_13_gram301_right := by decide +kernel

private def box27034_13_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram301_left.bind (run row27034Orientation.signs 8 0x429692b3b96393646340b31063944260))).map Grid.toRows)
private def box27034_13_gram302_run0 : Option (Grid 12) := box27034_13_gram302_run0Rows.map Grid.ofRows
private theorem box27034_13_gram302_run0_eq : (box27034_13_gram301_left.bind (run row27034Orientation.signs 8 0x429692b3b96393646340b31063944260)) = box27034_13_gram302_run0 := by decide +kernel

private theorem box27034_13_gram302_run : box27034_13_gram301_left.bind (run row27034Orientation.signs 8 0x429692b3b96393646340b31063944260) = box27034_13_gram302_run0 :=
  box27034_13_gram302_run0_eq

def box27034_13_gram302 : Tree 12 := .close 8 0x429692b3b96393646340b31063944260
private theorem box27034_13_gram302_checked : box27034_13_gram302.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram301_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram302_run (by decide +kernel)

private def box27034_13_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram301_right.bind (run row27034Orientation.signs 5 0x906292b090b4b964b460))).map Grid.toRows)
private def box27034_13_gram303_run0 : Option (Grid 12) := box27034_13_gram303_run0Rows.map Grid.ofRows
private theorem box27034_13_gram303_run0_eq : (box27034_13_gram301_right.bind (run row27034Orientation.signs 5 0x906292b090b4b964b460)) = box27034_13_gram303_run0 := by decide +kernel

private theorem box27034_13_gram303_run : box27034_13_gram301_right.bind (run row27034Orientation.signs 5 0x906292b090b4b964b460) = box27034_13_gram303_run0 :=
  box27034_13_gram303_run0_eq

def box27034_13_gram303 : Tree 12 := .close 5 0x906292b090b4b964b460
private theorem box27034_13_gram303_checked : box27034_13_gram303.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram301_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram303_run (by decide +kernel)

def box27034_13_gram301 : Tree 12 := .split 4 0xb410b12090b6b260 4 6 (-140980850685607) box27034_13_gram302 box27034_13_gram303
private theorem box27034_13_gram301_checked : box27034_13_gram301.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram297_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram301_run box27034_13_gram301_left_eq box27034_13_gram301_right_eq box27034_13_gram302_checked box27034_13_gram303_checked

def box27034_13_gram297 : Tree 12 := .split 7 0x42314210321021b0b260b430b130 0 6 (140980850685605) box27034_13_gram298 box27034_13_gram301
private theorem box27034_13_gram297_checked : box27034_13_gram297.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram289_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram297_run box27034_13_gram297_left_eq box27034_13_gram297_right_eq box27034_13_gram298_checked box27034_13_gram301_checked

def box27034_13_gram289 : Tree 12 := .split 0 0x0 0 11 (92535605998724) box27034_13_gram290 box27034_13_gram297
private theorem box27034_13_gram289_checked : box27034_13_gram289.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram277_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram289_run box27034_13_gram289_left_eq box27034_13_gram289_right_eq box27034_13_gram290_checked box27034_13_gram297_checked

def box27034_13_gram277 : Tree 12 := .split 0 0x0 4 6 (-163640562402262) box27034_13_gram278 box27034_13_gram289
private theorem box27034_13_gram277_checked : box27034_13_gram277.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram276_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram277_run box27034_13_gram277_left_eq box27034_13_gram277_right_eq box27034_13_gram278_checked box27034_13_gram289_checked

private def box27034_13_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram276_right.bind (run row27034Orientation.signs 3 0x426161406120))).map Grid.toRows)
private def box27034_13_gram304_run0 : Option (Grid 12) := box27034_13_gram304_run0Rows.map Grid.ofRows
private theorem box27034_13_gram304_run0_eq : (box27034_13_gram276_right.bind (run row27034Orientation.signs 3 0x426161406120)) = box27034_13_gram304_run0 := by decide +kernel

private theorem box27034_13_gram304_run : box27034_13_gram276_right.bind (run row27034Orientation.signs 3 0x426161406120) = box27034_13_gram304_run0 :=
  box27034_13_gram304_run0_eq

private def box27034_13_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram304_run0 0 0 4 6 (-163640562402262) false).map Grid.toRows)
private def box27034_13_gram304_left : Option (Grid 12) := box27034_13_gram304_leftRows.map Grid.ofRows
private theorem box27034_13_gram304_left_eq : splitChild? row27034Orientation.signs box27034_13_gram304_run0 0 0 4 6 (-163640562402262) false = box27034_13_gram304_left := by decide +kernel

private def box27034_13_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram304_run0 0 0 4 6 (-163640562402262) true).map Grid.toRows)
private def box27034_13_gram304_right : Option (Grid 12) := box27034_13_gram304_rightRows.map Grid.ofRows
private theorem box27034_13_gram304_right_eq : splitChild? row27034Orientation.signs box27034_13_gram304_run0 0 0 4 6 (-163640562402262) true = box27034_13_gram304_right := by decide +kernel

private def box27034_13_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram304_left.bind (run row27034Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27034_13_gram305_run0 : Option (Grid 12) := box27034_13_gram305_run0Rows.map Grid.ofRows
private theorem box27034_13_gram305_run0_eq : (box27034_13_gram304_left.bind (run row27034Orientation.signs 1 0x6041)) = box27034_13_gram305_run0 := by decide +kernel

private theorem box27034_13_gram305_run : box27034_13_gram304_left.bind (run row27034Orientation.signs 1 0x6041) = box27034_13_gram305_run0 :=
  box27034_13_gram305_run0_eq

def box27034_13_gram305 : Tree 12 := .close 1 0x6041
private theorem box27034_13_gram305_checked : box27034_13_gram305.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram304_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram305_run (by decide +kernel)

private theorem box27034_13_gram306_run : box27034_13_gram304_right.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram304_right :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram304_right

private def box27034_13_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram304_right 0 0 0 11 (92535605998724) false).map Grid.toRows)
private def box27034_13_gram306_left : Option (Grid 12) := box27034_13_gram306_leftRows.map Grid.ofRows
private theorem box27034_13_gram306_left_eq : splitChild? row27034Orientation.signs box27034_13_gram304_right 0 0 0 11 (92535605998724) false = box27034_13_gram306_left := by decide +kernel

private def box27034_13_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram304_right 0 0 0 11 (92535605998724) true).map Grid.toRows)
private def box27034_13_gram306_right : Option (Grid 12) := box27034_13_gram306_rightRows.map Grid.ofRows
private theorem box27034_13_gram306_right_eq : splitChild? row27034Orientation.signs box27034_13_gram304_right 0 0 0 11 (92535605998724) true = box27034_13_gram306_right := by decide +kernel

private def box27034_13_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram306_left.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_13_gram307_run0 : Option (Grid 12) := box27034_13_gram307_run0Rows.map Grid.ofRows
private theorem box27034_13_gram307_run0_eq : (box27034_13_gram306_left.bind (run row27034Orientation.signs 1 0xb310)) = box27034_13_gram307_run0 := by decide +kernel

private theorem box27034_13_gram307_run : box27034_13_gram306_left.bind (run row27034Orientation.signs 1 0xb310) = box27034_13_gram307_run0 :=
  box27034_13_gram307_run0_eq

private def box27034_13_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram307_run0 0 0 0 6 (186300274118917) false).map Grid.toRows)
private def box27034_13_gram307_left : Option (Grid 12) := box27034_13_gram307_leftRows.map Grid.ofRows
private theorem box27034_13_gram307_left_eq : splitChild? row27034Orientation.signs box27034_13_gram307_run0 0 0 0 6 (186300274118917) false = box27034_13_gram307_left := by decide +kernel

private def box27034_13_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram307_run0 0 0 0 6 (186300274118917) true).map Grid.toRows)
private def box27034_13_gram307_right : Option (Grid 12) := box27034_13_gram307_rightRows.map Grid.ofRows
private theorem box27034_13_gram307_right_eq : splitChild? row27034Orientation.signs box27034_13_gram307_run0 0 0 0 6 (186300274118917) true = box27034_13_gram307_right := by decide +kernel

private def box27034_13_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram307_left.bind (run row27034Orientation.signs 5 0x4231321021b0b140b260))).map Grid.toRows)
private def box27034_13_gram308_run0 : Option (Grid 12) := box27034_13_gram308_run0Rows.map Grid.ofRows
private theorem box27034_13_gram308_run0_eq : (box27034_13_gram307_left.bind (run row27034Orientation.signs 5 0x4231321021b0b140b260)) = box27034_13_gram308_run0 := by decide +kernel

private theorem box27034_13_gram308_run : box27034_13_gram307_left.bind (run row27034Orientation.signs 5 0x4231321021b0b140b260) = box27034_13_gram308_run0 :=
  box27034_13_gram308_run0_eq

private def box27034_13_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram308_run0 0 0 4 6 (-140980850685607) false).map Grid.toRows)
private def box27034_13_gram308_left : Option (Grid 12) := box27034_13_gram308_leftRows.map Grid.ofRows
private theorem box27034_13_gram308_left_eq : splitChild? row27034Orientation.signs box27034_13_gram308_run0 0 0 4 6 (-140980850685607) false = box27034_13_gram308_left := by decide +kernel

private def box27034_13_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram308_run0 0 0 4 6 (-140980850685607) true).map Grid.toRows)
private def box27034_13_gram308_right : Option (Grid 12) := box27034_13_gram308_rightRows.map Grid.ofRows
private theorem box27034_13_gram308_right_eq : splitChild? row27034Orientation.signs box27034_13_gram308_run0 0 0 4 6 (-140980850685607) true = box27034_13_gram308_right := by decide +kernel

private def box27034_13_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram308_left.bind (run row27034Orientation.signs 11 0x429692b3b96342313210936421b0b1406394b4606340))).map Grid.toRows)
private def box27034_13_gram309_run0 : Option (Grid 12) := box27034_13_gram309_run0Rows.map Grid.ofRows
private theorem box27034_13_gram309_run0_eq : (box27034_13_gram308_left.bind (run row27034Orientation.signs 11 0x429692b3b96342313210936421b0b1406394b4606340)) = box27034_13_gram309_run0 := by decide +kernel

private theorem box27034_13_gram309_run : box27034_13_gram308_left.bind (run row27034Orientation.signs 11 0x429692b3b96342313210936421b0b1406394b4606340) = box27034_13_gram309_run0 :=
  box27034_13_gram309_run0_eq

def box27034_13_gram309 : Tree 12 := .close 11 0x429692b3b96342313210936421b0b1406394b4606340
private theorem box27034_13_gram309_checked : box27034_13_gram309.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram308_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram309_run (by decide +kernel)

private def box27034_13_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram308_right.bind (run row27034Orientation.signs 7 0x6420429692b3b963936442606340))).map Grid.toRows)
private def box27034_13_gram310_run0 : Option (Grid 12) := box27034_13_gram310_run0Rows.map Grid.ofRows
private theorem box27034_13_gram310_run0_eq : (box27034_13_gram308_right.bind (run row27034Orientation.signs 7 0x6420429692b3b963936442606340)) = box27034_13_gram310_run0 := by decide +kernel

private theorem box27034_13_gram310_run : box27034_13_gram308_right.bind (run row27034Orientation.signs 7 0x6420429692b3b963936442606340) = box27034_13_gram310_run0 :=
  box27034_13_gram310_run0_eq

def box27034_13_gram310 : Tree 12 := .close 7 0x6420429692b3b963936442606340
private theorem box27034_13_gram310_checked : box27034_13_gram310.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram308_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram310_run (by decide +kernel)

def box27034_13_gram308 : Tree 12 := .split 5 0x4231321021b0b140b260 4 6 (-140980850685607) box27034_13_gram309 box27034_13_gram310
private theorem box27034_13_gram308_checked : box27034_13_gram308.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram307_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram308_run box27034_13_gram308_left_eq box27034_13_gram308_right_eq box27034_13_gram309_checked box27034_13_gram310_checked

private def box27034_13_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram307_right.bind (run row27034Orientation.signs 32 0x429692b4b964b2614231b1402140b420b41032104296b1629231423121b0b140b42032104296936491646431923121b0b2606140631032109364916460b2643121b0b260b1406140631060b2b460b26061406120))).map Grid.toRows)
private def box27034_13_gram311_run0 : Option (Grid 12) := box27034_13_gram311_run0Rows.map Grid.ofRows
private theorem box27034_13_gram311_run0_eq : (box27034_13_gram307_right.bind (run row27034Orientation.signs 32 0x429692b4b964b2614231b1402140b420b41032104296b1629231423121b0b140b42032104296936491646431923121b0b2606140631032109364916460b2643121b0b260b1406140631060b2b460b26061406120)) = box27034_13_gram311_run0 := by decide +kernel

private def box27034_13_gram311_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram311_run0.bind (run row27034Orientation.signs 10 0x429692b4b964b2614231b1402140b420b4103210))).map Grid.toRows)
private def box27034_13_gram311_run32 : Option (Grid 12) := box27034_13_gram311_run32Rows.map Grid.ofRows
private theorem box27034_13_gram311_run32_eq : (box27034_13_gram311_run0.bind (run row27034Orientation.signs 10 0x429692b4b964b2614231b1402140b420b4103210)) = box27034_13_gram311_run32 := by decide +kernel

private theorem box27034_13_gram311_run : box27034_13_gram307_right.bind (run row27034Orientation.signs 42 0x429692b4b964b2614231b1402140b420b41032104296b1629231423121b0b140b42032104296936491646431923121b0b2606140631032109364916460b2643121b0b260b1406140631060b2b460b26061406120) = box27034_13_gram311_run32 :=
  run_from_eq row27034Orientation.signs 32 10 0x429692b4b964b2614231b1402140b420b41032104296b1629231423121b0b140b42032104296936491646431923121b0b2606140631032109364916460b2643121b0b260b1406140631060b2b460b26061406120 box27034_13_gram311_run0_eq (box27034_13_gram311_run32_eq)

def box27034_13_gram311 : Tree 12 := .close 42 0x429692b4b964b2614231b1402140b420b41032104296b1629231423121b0b140b42032104296936491646431923121b0b2606140631032109364916460b2643121b0b260b1406140631060b2b460b26061406120
private theorem box27034_13_gram311_checked : box27034_13_gram311.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram307_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram311_run (by decide +kernel)

def box27034_13_gram307 : Tree 12 := .split 1 0xb310 0 6 (186300274118917) box27034_13_gram308 box27034_13_gram311
private theorem box27034_13_gram307_checked : box27034_13_gram307.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram306_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram307_run box27034_13_gram307_left_eq box27034_13_gram307_right_eq box27034_13_gram308_checked box27034_13_gram311_checked

private theorem box27034_13_gram312_run : box27034_13_gram306_right.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram306_right :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram306_right

private def box27034_13_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram306_right 0 0 0 6 (186300274118917) false).map Grid.toRows)
private def box27034_13_gram312_left : Option (Grid 12) := box27034_13_gram312_leftRows.map Grid.ofRows
private theorem box27034_13_gram312_left_eq : splitChild? row27034Orientation.signs box27034_13_gram306_right 0 0 0 6 (186300274118917) false = box27034_13_gram312_left := by decide +kernel

private def box27034_13_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram306_right 0 0 0 6 (186300274118917) true).map Grid.toRows)
private def box27034_13_gram312_right : Option (Grid 12) := box27034_13_gram312_rightRows.map Grid.ofRows
private theorem box27034_13_gram312_right_eq : splitChild? row27034Orientation.signs box27034_13_gram306_right 0 0 0 6 (186300274118917) true = box27034_13_gram312_right := by decide +kernel

private def box27034_13_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram312_left.bind (run row27034Orientation.signs 6 0x4231b3103210b120b2602160))).map Grid.toRows)
private def box27034_13_gram313_run0 : Option (Grid 12) := box27034_13_gram313_run0Rows.map Grid.ofRows
private theorem box27034_13_gram313_run0_eq : (box27034_13_gram312_left.bind (run row27034Orientation.signs 6 0x4231b3103210b120b2602160)) = box27034_13_gram313_run0 := by decide +kernel

private theorem box27034_13_gram313_run : box27034_13_gram312_left.bind (run row27034Orientation.signs 6 0x4231b3103210b120b2602160) = box27034_13_gram313_run0 :=
  box27034_13_gram313_run0_eq

private def box27034_13_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram313_run0 0 0 4 6 (-140980850685607) false).map Grid.toRows)
private def box27034_13_gram313_left : Option (Grid 12) := box27034_13_gram313_leftRows.map Grid.ofRows
private theorem box27034_13_gram313_left_eq : splitChild? row27034Orientation.signs box27034_13_gram313_run0 0 0 4 6 (-140980850685607) false = box27034_13_gram313_left := by decide +kernel

private def box27034_13_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram313_run0 0 0 4 6 (-140980850685607) true).map Grid.toRows)
private def box27034_13_gram313_right : Option (Grid 12) := box27034_13_gram313_rightRows.map Grid.ofRows
private theorem box27034_13_gram313_right_eq : splitChild? row27034Orientation.signs box27034_13_gram313_run0 0 0 4 6 (-140980850685607) true = box27034_13_gram313_right := by decide +kernel

private def box27034_13_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram313_left.bind (run row27034Orientation.signs 16 0x429692b34231214032104296936492b3b963423121b0b140b496639493646340))).map Grid.toRows)
private def box27034_13_gram314_run0 : Option (Grid 12) := box27034_13_gram314_run0Rows.map Grid.ofRows
private theorem box27034_13_gram314_run0_eq : (box27034_13_gram313_left.bind (run row27034Orientation.signs 16 0x429692b34231214032104296936492b3b963423121b0b140b496639493646340)) = box27034_13_gram314_run0 := by decide +kernel

private theorem box27034_13_gram314_run : box27034_13_gram313_left.bind (run row27034Orientation.signs 16 0x429692b34231214032104296936492b3b963423121b0b140b496639493646340) = box27034_13_gram314_run0 :=
  box27034_13_gram314_run0_eq

def box27034_13_gram314 : Tree 12 := .close 16 0x429692b34231214032104296936492b3b963423121b0b140b496639493646340
private theorem box27034_13_gram314_checked : box27034_13_gram314.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram313_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram314_run (by decide +kernel)

private def box27034_13_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram313_right.bind (run row27034Orientation.signs 6 0x429692b3b963936442606340))).map Grid.toRows)
private def box27034_13_gram315_run0 : Option (Grid 12) := box27034_13_gram315_run0Rows.map Grid.ofRows
private theorem box27034_13_gram315_run0_eq : (box27034_13_gram313_right.bind (run row27034Orientation.signs 6 0x429692b3b963936442606340)) = box27034_13_gram315_run0 := by decide +kernel

private theorem box27034_13_gram315_run : box27034_13_gram313_right.bind (run row27034Orientation.signs 6 0x429692b3b963936442606340) = box27034_13_gram315_run0 :=
  box27034_13_gram315_run0_eq

def box27034_13_gram315 : Tree 12 := .close 6 0x429692b3b963936442606340
private theorem box27034_13_gram315_checked : box27034_13_gram315.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram313_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram315_run (by decide +kernel)

def box27034_13_gram313 : Tree 12 := .split 6 0x4231b3103210b120b2602160 4 6 (-140980850685607) box27034_13_gram314 box27034_13_gram315
private theorem box27034_13_gram313_checked : box27034_13_gram313.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram312_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram313_run box27034_13_gram313_left_eq box27034_13_gram313_right_eq box27034_13_gram314_checked box27034_13_gram315_checked

private def box27034_13_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram312_right.bind (run row27034Orientation.signs 25 0x32403210429692b4324142312140b420429692b3b9634231b410b31032109364643121b0b140b1206310b460b26061406120))).map Grid.toRows)
private def box27034_13_gram316_run0 : Option (Grid 12) := box27034_13_gram316_run0Rows.map Grid.ofRows
private theorem box27034_13_gram316_run0_eq : (box27034_13_gram312_right.bind (run row27034Orientation.signs 25 0x32403210429692b4324142312140b420429692b3b9634231b410b31032109364643121b0b140b1206310b460b26061406120)) = box27034_13_gram316_run0 := by decide +kernel

private theorem box27034_13_gram316_run : box27034_13_gram312_right.bind (run row27034Orientation.signs 25 0x32403210429692b4324142312140b420429692b3b9634231b410b31032109364643121b0b140b1206310b460b26061406120) = box27034_13_gram316_run0 :=
  box27034_13_gram316_run0_eq

def box27034_13_gram316 : Tree 12 := .close 25 0x32403210429692b4324142312140b420429692b3b9634231b410b31032109364643121b0b140b1206310b460b26061406120
private theorem box27034_13_gram316_checked : box27034_13_gram316.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram312_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram316_run (by decide +kernel)

def box27034_13_gram312 : Tree 12 := .split 0 0x0 0 6 (186300274118917) box27034_13_gram313 box27034_13_gram316
private theorem box27034_13_gram312_checked : box27034_13_gram312.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram306_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram312_run box27034_13_gram312_left_eq box27034_13_gram312_right_eq box27034_13_gram313_checked box27034_13_gram316_checked

def box27034_13_gram306 : Tree 12 := .split 0 0x0 0 11 (92535605998724) box27034_13_gram307 box27034_13_gram312
private theorem box27034_13_gram306_checked : box27034_13_gram306.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram304_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram306_run box27034_13_gram306_left_eq box27034_13_gram306_right_eq box27034_13_gram307_checked box27034_13_gram312_checked

def box27034_13_gram304 : Tree 12 := .split 3 0x426161406120 4 6 (-163640562402262) box27034_13_gram305 box27034_13_gram306
private theorem box27034_13_gram304_checked : box27034_13_gram304.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram276_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram304_run box27034_13_gram304_left_eq box27034_13_gram304_right_eq box27034_13_gram305_checked box27034_13_gram306_checked

def box27034_13_gram276 : Tree 12 := .split 0 0x0 0 6 (163640562402261) box27034_13_gram277 box27034_13_gram304
private theorem box27034_13_gram276_checked : box27034_13_gram276.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram244_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram276_run box27034_13_gram276_left_eq box27034_13_gram276_right_eq box27034_13_gram277_checked box27034_13_gram304_checked

def box27034_13_gram244 : Tree 12 := .split 2 0xb4966394 0 11 (69250730031354) box27034_13_gram245 box27034_13_gram276
theorem box27034_13_gram244_checked : box27034_13_gram244.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram243_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram244_run box27034_13_gram244_left_eq box27034_13_gram244_right_eq box27034_13_gram245_checked box27034_13_gram276_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
