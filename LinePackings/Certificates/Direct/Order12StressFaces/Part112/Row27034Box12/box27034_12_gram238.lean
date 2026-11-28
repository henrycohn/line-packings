module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box12.Bounds

/-! # Gram checks for row 27034 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_12_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram237_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_12_gram238_run0 : Option (Grid 12) := box27034_12_gram238_run0Rows.map Grid.ofRows
private theorem box27034_12_gram238_run0_eq : (box27034_12_gram237_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_12_gram238_run0 := by decide +kernel

private theorem box27034_12_gram238_run : box27034_12_gram237_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_12_gram238_run0 :=
  box27034_12_gram238_run0_eq

private def box27034_12_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram238_run0 0 0 0 11 (68557402938539) false).map Grid.toRows)
private def box27034_12_gram238_left : Option (Grid 12) := box27034_12_gram238_leftRows.map Grid.ofRows
private theorem box27034_12_gram238_left_eq : splitChild? row27034Orientation.signs box27034_12_gram238_run0 0 0 0 11 (68557402938539) false = box27034_12_gram238_left := by decide +kernel

private def box27034_12_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram238_run0 0 0 0 11 (68557402938539) true).map Grid.toRows)
private def box27034_12_gram238_right : Option (Grid 12) := box27034_12_gram238_rightRows.map Grid.ofRows
private theorem box27034_12_gram238_right_eq : splitChild? row27034Orientation.signs box27034_12_gram238_run0 0 0 0 11 (68557402938539) true = box27034_12_gram238_right := by decide +kernel

private theorem box27034_12_gram239_run : box27034_12_gram238_left.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram238_left :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram238_left

private def box27034_12_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram238_left 0 0 0 6 (163089952817594) false).map Grid.toRows)
private def box27034_12_gram239_left : Option (Grid 12) := box27034_12_gram239_leftRows.map Grid.ofRows
private theorem box27034_12_gram239_left_eq : splitChild? row27034Orientation.signs box27034_12_gram238_left 0 0 0 6 (163089952817594) false = box27034_12_gram239_left := by decide +kernel

private def box27034_12_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram238_left 0 0 0 6 (163089952817594) true).map Grid.toRows)
private def box27034_12_gram239_right : Option (Grid 12) := box27034_12_gram239_rightRows.map Grid.ofRows
private theorem box27034_12_gram239_right_eq : splitChild? row27034Orientation.signs box27034_12_gram238_left 0 0 0 6 (163089952817594) true = box27034_12_gram239_right := by decide +kernel

private def box27034_12_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram239_left.bind (run row27034Orientation.signs 1 0x9062))).map Grid.toRows)
private def box27034_12_gram240_run0 : Option (Grid 12) := box27034_12_gram240_run0Rows.map Grid.ofRows
private theorem box27034_12_gram240_run0_eq : (box27034_12_gram239_left.bind (run row27034Orientation.signs 1 0x9062)) = box27034_12_gram240_run0 := by decide +kernel

private theorem box27034_12_gram240_run : box27034_12_gram239_left.bind (run row27034Orientation.signs 1 0x9062) = box27034_12_gram240_run0 :=
  box27034_12_gram240_run0_eq

private def box27034_12_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram240_run0 0 0 4 6 (-163089952817595) false).map Grid.toRows)
private def box27034_12_gram240_left : Option (Grid 12) := box27034_12_gram240_leftRows.map Grid.ofRows
private theorem box27034_12_gram240_left_eq : splitChild? row27034Orientation.signs box27034_12_gram240_run0 0 0 4 6 (-163089952817595) false = box27034_12_gram240_left := by decide +kernel

private def box27034_12_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram240_run0 0 0 4 6 (-163089952817595) true).map Grid.toRows)
private def box27034_12_gram240_right : Option (Grid 12) := box27034_12_gram240_rightRows.map Grid.ofRows
private theorem box27034_12_gram240_right_eq : splitChild? row27034Orientation.signs box27034_12_gram240_run0 0 0 4 6 (-163089952817595) true = box27034_12_gram240_right := by decide +kernel

private def box27034_12_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram240_left.bind (run row27034Orientation.signs 5 0x936442b6b49663946340))).map Grid.toRows)
private def box27034_12_gram241_run0 : Option (Grid 12) := box27034_12_gram241_run0Rows.map Grid.ofRows
private theorem box27034_12_gram241_run0_eq : (box27034_12_gram240_left.bind (run row27034Orientation.signs 5 0x936442b6b49663946340)) = box27034_12_gram241_run0 := by decide +kernel

private theorem box27034_12_gram241_run : box27034_12_gram240_left.bind (run row27034Orientation.signs 5 0x936442b6b49663946340) = box27034_12_gram241_run0 :=
  box27034_12_gram241_run0_eq

private def box27034_12_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram241_run0 0 0 0 11 (45218545106856) false).map Grid.toRows)
private def box27034_12_gram241_left : Option (Grid 12) := box27034_12_gram241_leftRows.map Grid.ofRows
private theorem box27034_12_gram241_left_eq : splitChild? row27034Orientation.signs box27034_12_gram241_run0 0 0 0 11 (45218545106856) false = box27034_12_gram241_left := by decide +kernel

private def box27034_12_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram241_run0 0 0 0 11 (45218545106856) true).map Grid.toRows)
private def box27034_12_gram241_right : Option (Grid 12) := box27034_12_gram241_rightRows.map Grid.ofRows
private theorem box27034_12_gram241_right_eq : splitChild? row27034Orientation.signs box27034_12_gram241_run0 0 0 0 11 (45218545106856) true = box27034_12_gram241_right := by decide +kernel

private def box27034_12_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram241_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_12_gram242_run0 : Option (Grid 12) := box27034_12_gram242_run0Rows.map Grid.ofRows
private theorem box27034_12_gram242_run0_eq : (box27034_12_gram241_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_12_gram242_run0 := by decide +kernel

private theorem box27034_12_gram242_run : box27034_12_gram241_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_12_gram242_run0 :=
  box27034_12_gram242_run0_eq

private def box27034_12_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram242_run0 0 0 0 6 (140339654262071) false).map Grid.toRows)
private def box27034_12_gram242_left : Option (Grid 12) := box27034_12_gram242_leftRows.map Grid.ofRows
private theorem box27034_12_gram242_left_eq : splitChild? row27034Orientation.signs box27034_12_gram242_run0 0 0 0 6 (140339654262071) false = box27034_12_gram242_left := by decide +kernel

private def box27034_12_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram242_run0 0 0 0 6 (140339654262071) true).map Grid.toRows)
private def box27034_12_gram242_right : Option (Grid 12) := box27034_12_gram242_rightRows.map Grid.ofRows
private theorem box27034_12_gram242_right_eq : splitChild? row27034Orientation.signs box27034_12_gram242_run0 0 0 0 6 (140339654262071) true = box27034_12_gram242_right := by decide +kernel

private def box27034_12_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram242_left.bind (run row27034Orientation.signs 2 0x42b0b260))).map Grid.toRows)
private def box27034_12_gram243_run0 : Option (Grid 12) := box27034_12_gram243_run0Rows.map Grid.ofRows
private theorem box27034_12_gram243_run0_eq : (box27034_12_gram242_left.bind (run row27034Orientation.signs 2 0x42b0b260)) = box27034_12_gram243_run0 := by decide +kernel

private theorem box27034_12_gram243_run : box27034_12_gram242_left.bind (run row27034Orientation.signs 2 0x42b0b260) = box27034_12_gram243_run0 :=
  box27034_12_gram243_run0_eq

private def box27034_12_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram243_run0 0 0 4 6 (-185840251373118) false).map Grid.toRows)
private def box27034_12_gram243_left : Option (Grid 12) := box27034_12_gram243_leftRows.map Grid.ofRows
private theorem box27034_12_gram243_left_eq : splitChild? row27034Orientation.signs box27034_12_gram243_run0 0 0 4 6 (-185840251373118) false = box27034_12_gram243_left := by decide +kernel

private def box27034_12_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram243_run0 0 0 4 6 (-185840251373118) true).map Grid.toRows)
private def box27034_12_gram243_right : Option (Grid 12) := box27034_12_gram243_rightRows.map Grid.ofRows
private theorem box27034_12_gram243_right_eq : splitChild? row27034Orientation.signs box27034_12_gram243_run0 0 0 4 6 (-185840251373118) true = box27034_12_gram243_right := by decide +kernel

private def box27034_12_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram243_left.bind (run row27034Orientation.signs 5 0xb094906292b6b964b460))).map Grid.toRows)
private def box27034_12_gram244_run0 : Option (Grid 12) := box27034_12_gram244_run0Rows.map Grid.ofRows
private theorem box27034_12_gram244_run0_eq : (box27034_12_gram243_left.bind (run row27034Orientation.signs 5 0xb094906292b6b964b460)) = box27034_12_gram244_run0 := by decide +kernel

private theorem box27034_12_gram244_run : box27034_12_gram243_left.bind (run row27034Orientation.signs 5 0xb094906292b6b964b460) = box27034_12_gram244_run0 :=
  box27034_12_gram244_run0_eq

def box27034_12_gram244 : Tree 12 := .close 5 0xb094906292b6b964b460
private theorem box27034_12_gram244_checked : box27034_12_gram244.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram243_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram244_run (by decide +kernel)

private def box27034_12_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram243_right.bind (run row27034Orientation.signs 4 0x6240429692b6b964))).map Grid.toRows)
private def box27034_12_gram245_run0 : Option (Grid 12) := box27034_12_gram245_run0Rows.map Grid.ofRows
private theorem box27034_12_gram245_run0_eq : (box27034_12_gram243_right.bind (run row27034Orientation.signs 4 0x6240429692b6b964)) = box27034_12_gram245_run0 := by decide +kernel

private theorem box27034_12_gram245_run : box27034_12_gram243_right.bind (run row27034Orientation.signs 4 0x6240429692b6b964) = box27034_12_gram245_run0 :=
  box27034_12_gram245_run0_eq

def box27034_12_gram245 : Tree 12 := .close 4 0x6240429692b6b964
private theorem box27034_12_gram245_checked : box27034_12_gram245.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram243_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram245_run (by decide +kernel)

def box27034_12_gram243 : Tree 12 := .split 2 0x42b0b260 4 6 (-185840251373118) box27034_12_gram244 box27034_12_gram245
private theorem box27034_12_gram243_checked : box27034_12_gram243.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram242_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram243_run box27034_12_gram243_left_eq box27034_12_gram243_right_eq box27034_12_gram244_checked box27034_12_gram245_checked

private def box27034_12_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram242_right.bind (run row27034Orientation.signs 10 0xb940906292b0906292b690b4b9649063b460b260))).map Grid.toRows)
private def box27034_12_gram246_run0 : Option (Grid 12) := box27034_12_gram246_run0Rows.map Grid.ofRows
private theorem box27034_12_gram246_run0_eq : (box27034_12_gram242_right.bind (run row27034Orientation.signs 10 0xb940906292b0906292b690b4b9649063b460b260)) = box27034_12_gram246_run0 := by decide +kernel

private theorem box27034_12_gram246_run : box27034_12_gram242_right.bind (run row27034Orientation.signs 10 0xb940906292b0906292b690b4b9649063b460b260) = box27034_12_gram246_run0 :=
  box27034_12_gram246_run0_eq

def box27034_12_gram246 : Tree 12 := .close 10 0xb940906292b0906292b690b4b9649063b460b260
private theorem box27034_12_gram246_checked : box27034_12_gram246.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram242_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram246_run (by decide +kernel)

def box27034_12_gram242 : Tree 12 := .split 1 0xb410 0 6 (140339654262071) box27034_12_gram243 box27034_12_gram246
private theorem box27034_12_gram242_checked : box27034_12_gram242.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram241_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram242_run box27034_12_gram242_left_eq box27034_12_gram242_right_eq box27034_12_gram243_checked box27034_12_gram246_checked

private def box27034_12_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram241_right.bind (run row27034Orientation.signs 3 0xb310b140b410))).map Grid.toRows)
private def box27034_12_gram247_run0 : Option (Grid 12) := box27034_12_gram247_run0Rows.map Grid.ofRows
private theorem box27034_12_gram247_run0_eq : (box27034_12_gram241_right.bind (run row27034Orientation.signs 3 0xb310b140b410)) = box27034_12_gram247_run0 := by decide +kernel

private theorem box27034_12_gram247_run : box27034_12_gram241_right.bind (run row27034Orientation.signs 3 0xb310b140b410) = box27034_12_gram247_run0 :=
  box27034_12_gram247_run0_eq

private def box27034_12_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram247_run0 0 0 0 6 (140339654262071) false).map Grid.toRows)
private def box27034_12_gram247_left : Option (Grid 12) := box27034_12_gram247_leftRows.map Grid.ofRows
private theorem box27034_12_gram247_left_eq : splitChild? row27034Orientation.signs box27034_12_gram247_run0 0 0 0 6 (140339654262071) false = box27034_12_gram247_left := by decide +kernel

private def box27034_12_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram247_run0 0 0 0 6 (140339654262071) true).map Grid.toRows)
private def box27034_12_gram247_right : Option (Grid 12) := box27034_12_gram247_rightRows.map Grid.ofRows
private theorem box27034_12_gram247_right_eq : splitChild? row27034Orientation.signs box27034_12_gram247_run0 0 0 0 6 (140339654262071) true = box27034_12_gram247_right := by decide +kernel

private def box27034_12_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram247_left.bind (run row27034Orientation.signs 3 0x90b6b963b260))).map Grid.toRows)
private def box27034_12_gram248_run0 : Option (Grid 12) := box27034_12_gram248_run0Rows.map Grid.ofRows
private theorem box27034_12_gram248_run0_eq : (box27034_12_gram247_left.bind (run row27034Orientation.signs 3 0x90b6b963b260)) = box27034_12_gram248_run0 := by decide +kernel

private theorem box27034_12_gram248_run : box27034_12_gram247_left.bind (run row27034Orientation.signs 3 0x90b6b963b260) = box27034_12_gram248_run0 :=
  box27034_12_gram248_run0_eq

private def box27034_12_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram248_run0 0 0 4 6 (-185840251373118) false).map Grid.toRows)
private def box27034_12_gram248_left : Option (Grid 12) := box27034_12_gram248_leftRows.map Grid.ofRows
private theorem box27034_12_gram248_left_eq : splitChild? row27034Orientation.signs box27034_12_gram248_run0 0 0 4 6 (-185840251373118) false = box27034_12_gram248_left := by decide +kernel

private def box27034_12_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram248_run0 0 0 4 6 (-185840251373118) true).map Grid.toRows)
private def box27034_12_gram248_right : Option (Grid 12) := box27034_12_gram248_rightRows.map Grid.ofRows
private theorem box27034_12_gram248_right_eq : splitChild? row27034Orientation.signs box27034_12_gram248_run0 0 0 4 6 (-185840251373118) true = box27034_12_gram248_right := by decide +kernel

private def box27034_12_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram248_left.bind (run row27034Orientation.signs 13 0x3194916292b090b4b9639063906221b0b140b496639463406140))).map Grid.toRows)
private def box27034_12_gram249_run0 : Option (Grid 12) := box27034_12_gram249_run0Rows.map Grid.ofRows
private theorem box27034_12_gram249_run0_eq : (box27034_12_gram248_left.bind (run row27034Orientation.signs 13 0x3194916292b090b4b9639063906221b0b140b496639463406140)) = box27034_12_gram249_run0 := by decide +kernel

private theorem box27034_12_gram249_run : box27034_12_gram248_left.bind (run row27034Orientation.signs 13 0x3194916292b090b4b9639063906221b0b140b496639463406140) = box27034_12_gram249_run0 :=
  box27034_12_gram249_run0_eq

def box27034_12_gram249 : Tree 12 := .close 13 0x3194916292b090b4b9639063906221b0b140b496639463406140
private theorem box27034_12_gram249_checked : box27034_12_gram249.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram248_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram249_run (by decide +kernel)

private def box27034_12_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram248_right.bind (run row27034Orientation.signs 7 0x9064906292b0b96090b4b964b460))).map Grid.toRows)
private def box27034_12_gram250_run0 : Option (Grid 12) := box27034_12_gram250_run0Rows.map Grid.ofRows
private theorem box27034_12_gram250_run0_eq : (box27034_12_gram248_right.bind (run row27034Orientation.signs 7 0x9064906292b0b96090b4b964b460)) = box27034_12_gram250_run0 := by decide +kernel

private theorem box27034_12_gram250_run : box27034_12_gram248_right.bind (run row27034Orientation.signs 7 0x9064906292b0b96090b4b964b460) = box27034_12_gram250_run0 :=
  box27034_12_gram250_run0_eq

def box27034_12_gram250 : Tree 12 := .close 7 0x9064906292b0b96090b4b964b460
private theorem box27034_12_gram250_checked : box27034_12_gram250.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram248_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram250_run (by decide +kernel)

def box27034_12_gram248 : Tree 12 := .split 3 0x90b6b963b260 4 6 (-185840251373118) box27034_12_gram249 box27034_12_gram250
private theorem box27034_12_gram248_checked : box27034_12_gram248.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram247_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram248_run box27034_12_gram248_left_eq box27034_12_gram248_right_eq box27034_12_gram249_checked box27034_12_gram250_checked

private def box27034_12_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram247_right.bind (run row27034Orientation.signs 18 0x319491b0b940b140b4204296906292b090b4b9639063906292b69364b963b460b2606340))).map Grid.toRows)
private def box27034_12_gram251_run0 : Option (Grid 12) := box27034_12_gram251_run0Rows.map Grid.ofRows
private theorem box27034_12_gram251_run0_eq : (box27034_12_gram247_right.bind (run row27034Orientation.signs 18 0x319491b0b940b140b4204296906292b090b4b9639063906292b69364b963b460b2606340)) = box27034_12_gram251_run0 := by decide +kernel

private theorem box27034_12_gram251_run : box27034_12_gram247_right.bind (run row27034Orientation.signs 18 0x319491b0b940b140b4204296906292b090b4b9639063906292b69364b963b460b2606340) = box27034_12_gram251_run0 :=
  box27034_12_gram251_run0_eq

def box27034_12_gram251 : Tree 12 := .close 18 0x319491b0b940b140b4204296906292b090b4b9639063906292b69364b963b460b2606340
private theorem box27034_12_gram251_checked : box27034_12_gram251.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram247_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram251_run (by decide +kernel)

def box27034_12_gram247 : Tree 12 := .split 3 0xb310b140b410 0 6 (140339654262071) box27034_12_gram248 box27034_12_gram251
private theorem box27034_12_gram247_checked : box27034_12_gram247.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram241_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram247_run box27034_12_gram247_left_eq box27034_12_gram247_right_eq box27034_12_gram248_checked box27034_12_gram251_checked

def box27034_12_gram241 : Tree 12 := .split 5 0x936442b6b49663946340 0 11 (45218545106856) box27034_12_gram242 box27034_12_gram247
private theorem box27034_12_gram241_checked : box27034_12_gram241.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram240_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram241_run box27034_12_gram241_left_eq box27034_12_gram241_right_eq box27034_12_gram242_checked box27034_12_gram247_checked

private theorem box27034_12_gram252_run : box27034_12_gram240_right.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram240_right :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram240_right

private def box27034_12_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram240_right 0 0 0 11 (45218545106856) false).map Grid.toRows)
private def box27034_12_gram252_left : Option (Grid 12) := box27034_12_gram252_leftRows.map Grid.ofRows
private theorem box27034_12_gram252_left_eq : splitChild? row27034Orientation.signs box27034_12_gram240_right 0 0 0 11 (45218545106856) false = box27034_12_gram252_left := by decide +kernel

private def box27034_12_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram240_right 0 0 0 11 (45218545106856) true).map Grid.toRows)
private def box27034_12_gram252_right : Option (Grid 12) := box27034_12_gram252_rightRows.map Grid.ofRows
private theorem box27034_12_gram252_right_eq : splitChild? row27034Orientation.signs box27034_12_gram240_right 0 0 0 11 (45218545106856) true = box27034_12_gram252_right := by decide +kernel

private def box27034_12_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram252_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_12_gram253_run0 : Option (Grid 12) := box27034_12_gram253_run0Rows.map Grid.ofRows
private theorem box27034_12_gram253_run0_eq : (box27034_12_gram252_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_12_gram253_run0 := by decide +kernel

private theorem box27034_12_gram253_run : box27034_12_gram252_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_12_gram253_run0 :=
  box27034_12_gram253_run0_eq

private def box27034_12_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram253_run0 0 0 4 6 (-140339654262072) false).map Grid.toRows)
private def box27034_12_gram253_left : Option (Grid 12) := box27034_12_gram253_leftRows.map Grid.ofRows
private theorem box27034_12_gram253_left_eq : splitChild? row27034Orientation.signs box27034_12_gram253_run0 0 0 4 6 (-140339654262072) false = box27034_12_gram253_left := by decide +kernel

private def box27034_12_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram253_run0 0 0 4 6 (-140339654262072) true).map Grid.toRows)
private def box27034_12_gram253_right : Option (Grid 12) := box27034_12_gram253_rightRows.map Grid.ofRows
private theorem box27034_12_gram253_right_eq : splitChild? row27034Orientation.signs box27034_12_gram253_run0 0 0 4 6 (-140339654262072) true = box27034_12_gram253_right := by decide +kernel

private def box27034_12_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram253_left.bind (run row27034Orientation.signs 4 0x9043936463946340))).map Grid.toRows)
private def box27034_12_gram254_run0 : Option (Grid 12) := box27034_12_gram254_run0Rows.map Grid.ofRows
private theorem box27034_12_gram254_run0_eq : (box27034_12_gram253_left.bind (run row27034Orientation.signs 4 0x9043936463946340)) = box27034_12_gram254_run0 := by decide +kernel

private theorem box27034_12_gram254_run : box27034_12_gram253_left.bind (run row27034Orientation.signs 4 0x9043936463946340) = box27034_12_gram254_run0 :=
  box27034_12_gram254_run0_eq

private def box27034_12_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram254_run0 0 0 0 6 (140339654262071) false).map Grid.toRows)
private def box27034_12_gram254_left : Option (Grid 12) := box27034_12_gram254_leftRows.map Grid.ofRows
private theorem box27034_12_gram254_left_eq : splitChild? row27034Orientation.signs box27034_12_gram254_run0 0 0 0 6 (140339654262071) false = box27034_12_gram254_left := by decide +kernel

private def box27034_12_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram254_run0 0 0 0 6 (140339654262071) true).map Grid.toRows)
private def box27034_12_gram254_right : Option (Grid 12) := box27034_12_gram254_rightRows.map Grid.ofRows
private theorem box27034_12_gram254_right_eq : splitChild? row27034Orientation.signs box27034_12_gram254_run0 0 0 0 6 (140339654262071) true = box27034_12_gram254_right := by decide +kernel

private def box27034_12_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram254_left.bind (run row27034Orientation.signs 8 0x9064906292b090b4b9649062b460b260))).map Grid.toRows)
private def box27034_12_gram255_run0 : Option (Grid 12) := box27034_12_gram255_run0Rows.map Grid.ofRows
private theorem box27034_12_gram255_run0_eq : (box27034_12_gram254_left.bind (run row27034Orientation.signs 8 0x9064906292b090b4b9649062b460b260)) = box27034_12_gram255_run0 := by decide +kernel

private theorem box27034_12_gram255_run : box27034_12_gram254_left.bind (run row27034Orientation.signs 8 0x9064906292b090b4b9649062b460b260) = box27034_12_gram255_run0 :=
  box27034_12_gram255_run0_eq

def box27034_12_gram255 : Tree 12 := .close 8 0x9064906292b090b4b9649062b460b260
private theorem box27034_12_gram255_checked : box27034_12_gram255.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram254_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram255_run (by decide +kernel)

private def box27034_12_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram254_right.bind (run row27034Orientation.signs 9 0xb0949064906292b092b690b4b964b460b260))).map Grid.toRows)
private def box27034_12_gram256_run0 : Option (Grid 12) := box27034_12_gram256_run0Rows.map Grid.ofRows
private theorem box27034_12_gram256_run0_eq : (box27034_12_gram254_right.bind (run row27034Orientation.signs 9 0xb0949064906292b092b690b4b964b460b260)) = box27034_12_gram256_run0 := by decide +kernel

private theorem box27034_12_gram256_run : box27034_12_gram254_right.bind (run row27034Orientation.signs 9 0xb0949064906292b092b690b4b964b460b260) = box27034_12_gram256_run0 :=
  box27034_12_gram256_run0_eq

def box27034_12_gram256 : Tree 12 := .close 9 0xb0949064906292b092b690b4b964b460b260
private theorem box27034_12_gram256_checked : box27034_12_gram256.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram254_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram256_run (by decide +kernel)

def box27034_12_gram254 : Tree 12 := .split 4 0x9043936463946340 0 6 (140339654262071) box27034_12_gram255 box27034_12_gram256
private theorem box27034_12_gram254_checked : box27034_12_gram254.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram253_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram254_run box27034_12_gram254_left_eq box27034_12_gram254_right_eq box27034_12_gram255_checked box27034_12_gram256_checked

private def box27034_12_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram253_right.bind (run row27034Orientation.signs 2 0x93646340))).map Grid.toRows)
private def box27034_12_gram257_run0 : Option (Grid 12) := box27034_12_gram257_run0Rows.map Grid.ofRows
private theorem box27034_12_gram257_run0_eq : (box27034_12_gram253_right.bind (run row27034Orientation.signs 2 0x93646340)) = box27034_12_gram257_run0 := by decide +kernel

private theorem box27034_12_gram257_run : box27034_12_gram253_right.bind (run row27034Orientation.signs 2 0x93646340) = box27034_12_gram257_run0 :=
  box27034_12_gram257_run0_eq

private def box27034_12_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram257_run0 0 0 0 6 (140339654262071) false).map Grid.toRows)
private def box27034_12_gram257_left : Option (Grid 12) := box27034_12_gram257_leftRows.map Grid.ofRows
private theorem box27034_12_gram257_left_eq : splitChild? row27034Orientation.signs box27034_12_gram257_run0 0 0 0 6 (140339654262071) false = box27034_12_gram257_left := by decide +kernel

private def box27034_12_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram257_run0 0 0 0 6 (140339654262071) true).map Grid.toRows)
private def box27034_12_gram257_right : Option (Grid 12) := box27034_12_gram257_rightRows.map Grid.ofRows
private theorem box27034_12_gram257_right_eq : splitChild? row27034Orientation.signs box27034_12_gram257_run0 0 0 0 6 (140339654262071) true = box27034_12_gram257_right := by decide +kernel

private def box27034_12_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram257_left.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260))).map Grid.toRows)
private def box27034_12_gram258_run0 : Option (Grid 12) := box27034_12_gram258_run0Rows.map Grid.ofRows
private theorem box27034_12_gram258_run0_eq : (box27034_12_gram257_left.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260)) = box27034_12_gram258_run0 := by decide +kernel

private theorem box27034_12_gram258_run : box27034_12_gram257_left.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260) = box27034_12_gram258_run0 :=
  box27034_12_gram258_run0_eq

def box27034_12_gram258 : Tree 12 := .close 5 0x4296926442b0b460b260
private theorem box27034_12_gram258_checked : box27034_12_gram258.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram257_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram258_run (by decide +kernel)

private def box27034_12_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram257_right.bind (run row27034Orientation.signs 9 0x9064906292b690b4b9649063b460b2606340))).map Grid.toRows)
private def box27034_12_gram259_run0 : Option (Grid 12) := box27034_12_gram259_run0Rows.map Grid.ofRows
private theorem box27034_12_gram259_run0_eq : (box27034_12_gram257_right.bind (run row27034Orientation.signs 9 0x9064906292b690b4b9649063b460b2606340)) = box27034_12_gram259_run0 := by decide +kernel

private theorem box27034_12_gram259_run : box27034_12_gram257_right.bind (run row27034Orientation.signs 9 0x9064906292b690b4b9649063b460b2606340) = box27034_12_gram259_run0 :=
  box27034_12_gram259_run0_eq

def box27034_12_gram259 : Tree 12 := .close 9 0x9064906292b690b4b9649063b460b2606340
private theorem box27034_12_gram259_checked : box27034_12_gram259.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram257_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram259_run (by decide +kernel)

def box27034_12_gram257 : Tree 12 := .split 2 0x93646340 0 6 (140339654262071) box27034_12_gram258 box27034_12_gram259
private theorem box27034_12_gram257_checked : box27034_12_gram257.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram253_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram257_run box27034_12_gram257_left_eq box27034_12_gram257_right_eq box27034_12_gram258_checked box27034_12_gram259_checked

def box27034_12_gram253 : Tree 12 := .split 1 0xb410 4 6 (-140339654262072) box27034_12_gram254 box27034_12_gram257
private theorem box27034_12_gram253_checked : box27034_12_gram253.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram252_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram253_run box27034_12_gram253_left_eq box27034_12_gram253_right_eq box27034_12_gram254_checked box27034_12_gram257_checked

private def box27034_12_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram252_right.bind (run row27034Orientation.signs 2 0xb260b410))).map Grid.toRows)
private def box27034_12_gram260_run0 : Option (Grid 12) := box27034_12_gram260_run0Rows.map Grid.ofRows
private theorem box27034_12_gram260_run0_eq : (box27034_12_gram252_right.bind (run row27034Orientation.signs 2 0xb260b410)) = box27034_12_gram260_run0 := by decide +kernel

private theorem box27034_12_gram260_run : box27034_12_gram252_right.bind (run row27034Orientation.signs 2 0xb260b410) = box27034_12_gram260_run0 :=
  box27034_12_gram260_run0_eq

private def box27034_12_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram260_run0 0 0 4 6 (-140339654262072) false).map Grid.toRows)
private def box27034_12_gram260_left : Option (Grid 12) := box27034_12_gram260_leftRows.map Grid.ofRows
private theorem box27034_12_gram260_left_eq : splitChild? row27034Orientation.signs box27034_12_gram260_run0 0 0 4 6 (-140339654262072) false = box27034_12_gram260_left := by decide +kernel

private def box27034_12_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram260_run0 0 0 4 6 (-140339654262072) true).map Grid.toRows)
private def box27034_12_gram260_right : Option (Grid 12) := box27034_12_gram260_rightRows.map Grid.ofRows
private theorem box27034_12_gram260_right_eq : splitChild? row27034Orientation.signs box27034_12_gram260_run0 0 0 4 6 (-140339654262072) true = box27034_12_gram260_right := by decide +kernel

private def box27034_12_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram260_left.bind (run row27034Orientation.signs 11 0x903191439043b3103210936421b0b140b49663946340))).map Grid.toRows)
private def box27034_12_gram261_run0 : Option (Grid 12) := box27034_12_gram261_run0Rows.map Grid.ofRows
private theorem box27034_12_gram261_run0_eq : (box27034_12_gram260_left.bind (run row27034Orientation.signs 11 0x903191439043b3103210936421b0b140b49663946340)) = box27034_12_gram261_run0 := by decide +kernel

private theorem box27034_12_gram261_run : box27034_12_gram260_left.bind (run row27034Orientation.signs 11 0x903191439043b3103210936421b0b140b49663946340) = box27034_12_gram261_run0 :=
  box27034_12_gram261_run0_eq

private def box27034_12_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram261_run0 0 0 0 6 (140339654262071) false).map Grid.toRows)
private def box27034_12_gram261_left : Option (Grid 12) := box27034_12_gram261_leftRows.map Grid.ofRows
private theorem box27034_12_gram261_left_eq : splitChild? row27034Orientation.signs box27034_12_gram261_run0 0 0 0 6 (140339654262071) false = box27034_12_gram261_left := by decide +kernel

private def box27034_12_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram261_run0 0 0 0 6 (140339654262071) true).map Grid.toRows)
private def box27034_12_gram261_right : Option (Grid 12) := box27034_12_gram261_rightRows.map Grid.ofRows
private theorem box27034_12_gram261_right_eq : splitChild? row27034Orientation.signs box27034_12_gram261_run0 0 0 0 6 (140339654262071) true = box27034_12_gram261_right := by decide +kernel

private def box27034_12_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram261_left.bind (run row27034Orientation.signs 8 0x6240429692b3b96342b0b460b2606340))).map Grid.toRows)
private def box27034_12_gram262_run0 : Option (Grid 12) := box27034_12_gram262_run0Rows.map Grid.ofRows
private theorem box27034_12_gram262_run0_eq : (box27034_12_gram261_left.bind (run row27034Orientation.signs 8 0x6240429692b3b96342b0b460b2606340)) = box27034_12_gram262_run0 := by decide +kernel

private theorem box27034_12_gram262_run : box27034_12_gram261_left.bind (run row27034Orientation.signs 8 0x6240429692b3b96342b0b460b2606340) = box27034_12_gram262_run0 :=
  box27034_12_gram262_run0_eq

def box27034_12_gram262 : Tree 12 := .close 8 0x6240429692b3b96342b0b460b2606340
private theorem box27034_12_gram262_checked : box27034_12_gram262.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram261_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram262_run (by decide +kernel)

private def box27034_12_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram261_right.bind (run row27034Orientation.signs 11 0xb0949064906292b0b9639062923121b0b460b2606340))).map Grid.toRows)
private def box27034_12_gram263_run0 : Option (Grid 12) := box27034_12_gram263_run0Rows.map Grid.ofRows
private theorem box27034_12_gram263_run0_eq : (box27034_12_gram261_right.bind (run row27034Orientation.signs 11 0xb0949064906292b0b9639062923121b0b460b2606340)) = box27034_12_gram263_run0 := by decide +kernel

private theorem box27034_12_gram263_run : box27034_12_gram261_right.bind (run row27034Orientation.signs 11 0xb0949064906292b0b9639062923121b0b460b2606340) = box27034_12_gram263_run0 :=
  box27034_12_gram263_run0_eq

def box27034_12_gram263 : Tree 12 := .close 11 0xb0949064906292b0b9639062923121b0b460b2606340
private theorem box27034_12_gram263_checked : box27034_12_gram263.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram261_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram263_run (by decide +kernel)

def box27034_12_gram261 : Tree 12 := .split 11 0x903191439043b3103210936421b0b140b49663946340 0 6 (140339654262071) box27034_12_gram262 box27034_12_gram263
private theorem box27034_12_gram261_checked : box27034_12_gram261.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram260_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram261_run box27034_12_gram261_left_eq box27034_12_gram261_right_eq box27034_12_gram262_checked box27034_12_gram263_checked

private theorem box27034_12_gram264_run : box27034_12_gram260_right.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram260_right :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram260_right

private def box27034_12_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram260_right 0 0 0 6 (140339654262071) false).map Grid.toRows)
private def box27034_12_gram264_left : Option (Grid 12) := box27034_12_gram264_leftRows.map Grid.ofRows
private theorem box27034_12_gram264_left_eq : splitChild? row27034Orientation.signs box27034_12_gram260_right 0 0 0 6 (140339654262071) false = box27034_12_gram264_left := by decide +kernel

private def box27034_12_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram260_right 0 0 0 6 (140339654262071) true).map Grid.toRows)
private def box27034_12_gram264_right : Option (Grid 12) := box27034_12_gram264_rightRows.map Grid.ofRows
private theorem box27034_12_gram264_right_eq : splitChild? row27034Orientation.signs box27034_12_gram260_right 0 0 0 6 (140339654262071) true = box27034_12_gram264_right := by decide +kernel

private def box27034_12_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram264_left.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260))).map Grid.toRows)
private def box27034_12_gram265_run0 : Option (Grid 12) := box27034_12_gram265_run0Rows.map Grid.ofRows
private theorem box27034_12_gram265_run0_eq : (box27034_12_gram264_left.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260)) = box27034_12_gram265_run0 := by decide +kernel

private theorem box27034_12_gram265_run : box27034_12_gram264_left.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260) = box27034_12_gram265_run0 :=
  box27034_12_gram265_run0_eq

def box27034_12_gram265 : Tree 12 := .close 5 0x4296926442b0b460b260
private theorem box27034_12_gram265_checked : box27034_12_gram265.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram264_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram265_run (by decide +kernel)

private def box27034_12_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram264_right.bind (run row27034Orientation.signs 8 0xb0949064906292b690b6b964b460b260))).map Grid.toRows)
private def box27034_12_gram266_run0 : Option (Grid 12) := box27034_12_gram266_run0Rows.map Grid.ofRows
private theorem box27034_12_gram266_run0_eq : (box27034_12_gram264_right.bind (run row27034Orientation.signs 8 0xb0949064906292b690b6b964b460b260)) = box27034_12_gram266_run0 := by decide +kernel

private theorem box27034_12_gram266_run : box27034_12_gram264_right.bind (run row27034Orientation.signs 8 0xb0949064906292b690b6b964b460b260) = box27034_12_gram266_run0 :=
  box27034_12_gram266_run0_eq

def box27034_12_gram266 : Tree 12 := .close 8 0xb0949064906292b690b6b964b460b260
private theorem box27034_12_gram266_checked : box27034_12_gram266.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram264_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram266_run (by decide +kernel)

def box27034_12_gram264 : Tree 12 := .split 0 0x0 0 6 (140339654262071) box27034_12_gram265 box27034_12_gram266
private theorem box27034_12_gram264_checked : box27034_12_gram264.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram260_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram264_run box27034_12_gram264_left_eq box27034_12_gram264_right_eq box27034_12_gram265_checked box27034_12_gram266_checked

def box27034_12_gram260 : Tree 12 := .split 2 0xb260b410 4 6 (-140339654262072) box27034_12_gram261 box27034_12_gram264
private theorem box27034_12_gram260_checked : box27034_12_gram260.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram252_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram260_run box27034_12_gram260_left_eq box27034_12_gram260_right_eq box27034_12_gram261_checked box27034_12_gram264_checked

def box27034_12_gram252 : Tree 12 := .split 0 0x0 0 11 (45218545106856) box27034_12_gram253 box27034_12_gram260
private theorem box27034_12_gram252_checked : box27034_12_gram252.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram240_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram252_run box27034_12_gram252_left_eq box27034_12_gram252_right_eq box27034_12_gram253_checked box27034_12_gram260_checked

def box27034_12_gram240 : Tree 12 := .split 1 0x9062 4 6 (-163089952817595) box27034_12_gram241 box27034_12_gram252
private theorem box27034_12_gram240_checked : box27034_12_gram240.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram239_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram240_run box27034_12_gram240_left_eq box27034_12_gram240_right_eq box27034_12_gram241_checked box27034_12_gram252_checked

private def box27034_12_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram239_right.bind (run row27034Orientation.signs 4 0x4261216061406120))).map Grid.toRows)
private def box27034_12_gram267_run0 : Option (Grid 12) := box27034_12_gram267_run0Rows.map Grid.ofRows
private theorem box27034_12_gram267_run0_eq : (box27034_12_gram239_right.bind (run row27034Orientation.signs 4 0x4261216061406120)) = box27034_12_gram267_run0 := by decide +kernel

private theorem box27034_12_gram267_run : box27034_12_gram239_right.bind (run row27034Orientation.signs 4 0x4261216061406120) = box27034_12_gram267_run0 :=
  box27034_12_gram267_run0_eq

private def box27034_12_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram267_run0 0 0 4 6 (-163089952817595) false).map Grid.toRows)
private def box27034_12_gram267_left : Option (Grid 12) := box27034_12_gram267_leftRows.map Grid.ofRows
private theorem box27034_12_gram267_left_eq : splitChild? row27034Orientation.signs box27034_12_gram267_run0 0 0 4 6 (-163089952817595) false = box27034_12_gram267_left := by decide +kernel

private def box27034_12_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram267_run0 0 0 4 6 (-163089952817595) true).map Grid.toRows)
private def box27034_12_gram267_right : Option (Grid 12) := box27034_12_gram267_rightRows.map Grid.ofRows
private theorem box27034_12_gram267_right_eq : splitChild? row27034Orientation.signs box27034_12_gram267_run0 0 0 4 6 (-163089952817595) true = box27034_12_gram267_right := by decide +kernel

private def box27034_12_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram267_left.bind (run row27034Orientation.signs 1 0x1064))).map Grid.toRows)
private def box27034_12_gram268_run0 : Option (Grid 12) := box27034_12_gram268_run0Rows.map Grid.ofRows
private theorem box27034_12_gram268_run0_eq : (box27034_12_gram267_left.bind (run row27034Orientation.signs 1 0x1064)) = box27034_12_gram268_run0 := by decide +kernel

private theorem box27034_12_gram268_run : box27034_12_gram267_left.bind (run row27034Orientation.signs 1 0x1064) = box27034_12_gram268_run0 :=
  box27034_12_gram268_run0_eq

def box27034_12_gram268 : Tree 12 := .close 1 0x1064
private theorem box27034_12_gram268_checked : box27034_12_gram268.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram267_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram268_run (by decide +kernel)

private theorem box27034_12_gram269_run : box27034_12_gram267_right.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram267_right :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram267_right

private def box27034_12_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram267_right 0 0 0 6 (185840251373117) false).map Grid.toRows)
private def box27034_12_gram269_left : Option (Grid 12) := box27034_12_gram269_leftRows.map Grid.ofRows
private theorem box27034_12_gram269_left_eq : splitChild? row27034Orientation.signs box27034_12_gram267_right 0 0 0 6 (185840251373117) false = box27034_12_gram269_left := by decide +kernel

private def box27034_12_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram267_right 0 0 0 6 (185840251373117) true).map Grid.toRows)
private def box27034_12_gram269_right : Option (Grid 12) := box27034_12_gram269_rightRows.map Grid.ofRows
private theorem box27034_12_gram269_right_eq : splitChild? row27034Orientation.signs box27034_12_gram267_right 0 0 0 6 (185840251373117) true = box27034_12_gram269_right := by decide +kernel

private def box27034_12_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram269_left.bind (run row27034Orientation.signs 5 0x42b0b260b410b062b260))).map Grid.toRows)
private def box27034_12_gram270_run0 : Option (Grid 12) := box27034_12_gram270_run0Rows.map Grid.ofRows
private theorem box27034_12_gram270_run0_eq : (box27034_12_gram269_left.bind (run row27034Orientation.signs 5 0x42b0b260b410b062b260)) = box27034_12_gram270_run0 := by decide +kernel

private theorem box27034_12_gram270_run : box27034_12_gram269_left.bind (run row27034Orientation.signs 5 0x42b0b260b410b062b260) = box27034_12_gram270_run0 :=
  box27034_12_gram270_run0_eq

private def box27034_12_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram270_run0 0 0 4 6 (-140339654262072) false).map Grid.toRows)
private def box27034_12_gram270_left : Option (Grid 12) := box27034_12_gram270_leftRows.map Grid.ofRows
private theorem box27034_12_gram270_left_eq : splitChild? row27034Orientation.signs box27034_12_gram270_run0 0 0 4 6 (-140339654262072) false = box27034_12_gram270_left := by decide +kernel

private def box27034_12_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram270_run0 0 0 4 6 (-140339654262072) true).map Grid.toRows)
private def box27034_12_gram270_right : Option (Grid 12) := box27034_12_gram270_rightRows.map Grid.ofRows
private theorem box27034_12_gram270_right_eq : splitChild? row27034Orientation.signs box27034_12_gram270_run0 0 0 4 6 (-140339654262072) true = box27034_12_gram270_right := by decide +kernel

private def box27034_12_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram270_left.bind (run row27034Orientation.signs 18 0x423032104296329692b4b261b1402140b4204296936492b66394b964b460216063406140))).map Grid.toRows)
private def box27034_12_gram271_run0 : Option (Grid 12) := box27034_12_gram271_run0Rows.map Grid.ofRows
private theorem box27034_12_gram271_run0_eq : (box27034_12_gram270_left.bind (run row27034Orientation.signs 18 0x423032104296329692b4b261b1402140b4204296936492b66394b964b460216063406140)) = box27034_12_gram271_run0 := by decide +kernel

private theorem box27034_12_gram271_run : box27034_12_gram270_left.bind (run row27034Orientation.signs 18 0x423032104296329692b4b261b1402140b4204296936492b66394b964b460216063406140) = box27034_12_gram271_run0 :=
  box27034_12_gram271_run0_eq

def box27034_12_gram271 : Tree 12 := .close 18 0x423032104296329692b4b261b1402140b4204296936492b66394b964b460216063406140
private theorem box27034_12_gram271_checked : box27034_12_gram271.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram270_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram271_run (by decide +kernel)

private def box27034_12_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram270_right.bind (run row27034Orientation.signs 10 0x6420429692319143321093644260216063406140))).map Grid.toRows)
private def box27034_12_gram272_run0 : Option (Grid 12) := box27034_12_gram272_run0Rows.map Grid.ofRows
private theorem box27034_12_gram272_run0_eq : (box27034_12_gram270_right.bind (run row27034Orientation.signs 10 0x6420429692319143321093644260216063406140)) = box27034_12_gram272_run0 := by decide +kernel

private theorem box27034_12_gram272_run : box27034_12_gram270_right.bind (run row27034Orientation.signs 10 0x6420429692319143321093644260216063406140) = box27034_12_gram272_run0 :=
  box27034_12_gram272_run0_eq

def box27034_12_gram272 : Tree 12 := .close 10 0x6420429692319143321093644260216063406140
private theorem box27034_12_gram272_checked : box27034_12_gram272.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram270_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram272_run (by decide +kernel)

def box27034_12_gram270 : Tree 12 := .split 5 0x42b0b260b410b062b260 4 6 (-140339654262072) box27034_12_gram271 box27034_12_gram272
private theorem box27034_12_gram270_checked : box27034_12_gram270.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram269_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram270_run box27034_12_gram270_left_eq box27034_12_gram270_right_eq box27034_12_gram271_checked box27034_12_gram272_checked

private def box27034_12_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram269_right.bind (run row27034Orientation.signs 27 0x904393629062326192316310321090b6b9649364916460b221b0b260b1406140b4106410631060b2b062b261b460b160216061406120))).map Grid.toRows)
private def box27034_12_gram273_run0 : Option (Grid 12) := box27034_12_gram273_run0Rows.map Grid.ofRows
private theorem box27034_12_gram273_run0_eq : (box27034_12_gram269_right.bind (run row27034Orientation.signs 27 0x904393629062326192316310321090b6b9649364916460b221b0b260b1406140b4106410631060b2b062b261b460b160216061406120)) = box27034_12_gram273_run0 := by decide +kernel

private theorem box27034_12_gram273_run : box27034_12_gram269_right.bind (run row27034Orientation.signs 27 0x904393629062326192316310321090b6b9649364916460b221b0b260b1406140b4106410631060b2b062b261b460b160216061406120) = box27034_12_gram273_run0 :=
  box27034_12_gram273_run0_eq

def box27034_12_gram273 : Tree 12 := .close 27 0x904393629062326192316310321090b6b9649364916460b221b0b260b1406140b4106410631060b2b062b261b460b160216061406120
private theorem box27034_12_gram273_checked : box27034_12_gram273.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram269_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram273_run (by decide +kernel)

def box27034_12_gram269 : Tree 12 := .split 0 0x0 0 6 (185840251373117) box27034_12_gram270 box27034_12_gram273
private theorem box27034_12_gram269_checked : box27034_12_gram269.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram267_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram269_run box27034_12_gram269_left_eq box27034_12_gram269_right_eq box27034_12_gram270_checked box27034_12_gram273_checked

def box27034_12_gram267 : Tree 12 := .split 4 0x4261216061406120 4 6 (-163089952817595) box27034_12_gram268 box27034_12_gram269
private theorem box27034_12_gram267_checked : box27034_12_gram267.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram239_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram267_run box27034_12_gram267_left_eq box27034_12_gram267_right_eq box27034_12_gram268_checked box27034_12_gram269_checked

def box27034_12_gram239 : Tree 12 := .split 0 0x0 0 6 (163089952817594) box27034_12_gram240 box27034_12_gram267
private theorem box27034_12_gram239_checked : box27034_12_gram239.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram238_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram239_run box27034_12_gram239_left_eq box27034_12_gram239_right_eq box27034_12_gram240_checked box27034_12_gram267_checked

private theorem box27034_12_gram274_run : box27034_12_gram238_right.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram238_right :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram238_right

private def box27034_12_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram238_right 0 0 0 6 (163089952817594) false).map Grid.toRows)
private def box27034_12_gram274_left : Option (Grid 12) := box27034_12_gram274_leftRows.map Grid.ofRows
private theorem box27034_12_gram274_left_eq : splitChild? row27034Orientation.signs box27034_12_gram238_right 0 0 0 6 (163089952817594) false = box27034_12_gram274_left := by decide +kernel

private def box27034_12_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram238_right 0 0 0 6 (163089952817594) true).map Grid.toRows)
private def box27034_12_gram274_right : Option (Grid 12) := box27034_12_gram274_rightRows.map Grid.ofRows
private theorem box27034_12_gram274_right_eq : splitChild? row27034Orientation.signs box27034_12_gram238_right 0 0 0 6 (163089952817594) true = box27034_12_gram274_right := by decide +kernel

private theorem box27034_12_gram275_run : box27034_12_gram274_left.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram274_left :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram274_left

private def box27034_12_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram274_left 0 0 4 6 (-163089952817595) false).map Grid.toRows)
private def box27034_12_gram275_left : Option (Grid 12) := box27034_12_gram275_leftRows.map Grid.ofRows
private theorem box27034_12_gram275_left_eq : splitChild? row27034Orientation.signs box27034_12_gram274_left 0 0 4 6 (-163089952817595) false = box27034_12_gram275_left := by decide +kernel

private def box27034_12_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram274_left 0 0 4 6 (-163089952817595) true).map Grid.toRows)
private def box27034_12_gram275_right : Option (Grid 12) := box27034_12_gram275_rightRows.map Grid.ofRows
private theorem box27034_12_gram275_right_eq : splitChild? row27034Orientation.signs box27034_12_gram274_left 0 0 4 6 (-163089952817595) true = box27034_12_gram275_right := by decide +kernel

private def box27034_12_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram275_left.bind (run row27034Orientation.signs 3 0xb49663944260))).map Grid.toRows)
private def box27034_12_gram276_run0 : Option (Grid 12) := box27034_12_gram276_run0Rows.map Grid.ofRows
private theorem box27034_12_gram276_run0_eq : (box27034_12_gram275_left.bind (run row27034Orientation.signs 3 0xb49663944260)) = box27034_12_gram276_run0 := by decide +kernel

private theorem box27034_12_gram276_run : box27034_12_gram275_left.bind (run row27034Orientation.signs 3 0xb49663944260) = box27034_12_gram276_run0 :=
  box27034_12_gram276_run0_eq

private def box27034_12_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram276_run0 0 0 0 11 (91896260770222) false).map Grid.toRows)
private def box27034_12_gram276_left : Option (Grid 12) := box27034_12_gram276_leftRows.map Grid.ofRows
private theorem box27034_12_gram276_left_eq : splitChild? row27034Orientation.signs box27034_12_gram276_run0 0 0 0 11 (91896260770222) false = box27034_12_gram276_left := by decide +kernel

private def box27034_12_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram276_run0 0 0 0 11 (91896260770222) true).map Grid.toRows)
private def box27034_12_gram276_right : Option (Grid 12) := box27034_12_gram276_rightRows.map Grid.ofRows
private theorem box27034_12_gram276_right_eq : splitChild? row27034Orientation.signs box27034_12_gram276_run0 0 0 0 11 (91896260770222) true = box27034_12_gram276_right := by decide +kernel

private def box27034_12_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram276_left.bind (run row27034Orientation.signs 3 0xb140b410b310))).map Grid.toRows)
private def box27034_12_gram277_run0 : Option (Grid 12) := box27034_12_gram277_run0Rows.map Grid.ofRows
private theorem box27034_12_gram277_run0_eq : (box27034_12_gram276_left.bind (run row27034Orientation.signs 3 0xb140b410b310)) = box27034_12_gram277_run0 := by decide +kernel

private theorem box27034_12_gram277_run : box27034_12_gram276_left.bind (run row27034Orientation.signs 3 0xb140b410b310) = box27034_12_gram277_run0 :=
  box27034_12_gram277_run0_eq

private def box27034_12_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram277_run0 0 0 0 6 (140339654262071) false).map Grid.toRows)
private def box27034_12_gram277_left : Option (Grid 12) := box27034_12_gram277_leftRows.map Grid.ofRows
private theorem box27034_12_gram277_left_eq : splitChild? row27034Orientation.signs box27034_12_gram277_run0 0 0 0 6 (140339654262071) false = box27034_12_gram277_left := by decide +kernel

private def box27034_12_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram277_run0 0 0 0 6 (140339654262071) true).map Grid.toRows)
private def box27034_12_gram277_right : Option (Grid 12) := box27034_12_gram277_rightRows.map Grid.ofRows
private theorem box27034_12_gram277_right_eq : splitChild? row27034Orientation.signs box27034_12_gram277_run0 0 0 0 6 (140339654262071) true = box27034_12_gram277_right := by decide +kernel

private def box27034_12_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram277_left.bind (run row27034Orientation.signs 6 0x42313210936421b0b2606340))).map Grid.toRows)
private def box27034_12_gram278_run0 : Option (Grid 12) := box27034_12_gram278_run0Rows.map Grid.ofRows
private theorem box27034_12_gram278_run0_eq : (box27034_12_gram277_left.bind (run row27034Orientation.signs 6 0x42313210936421b0b2606340)) = box27034_12_gram278_run0 := by decide +kernel

private theorem box27034_12_gram278_run : box27034_12_gram277_left.bind (run row27034Orientation.signs 6 0x42313210936421b0b2606340) = box27034_12_gram278_run0 :=
  box27034_12_gram278_run0_eq

private def box27034_12_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram278_run0 0 0 4 6 (-185840251373118) false).map Grid.toRows)
private def box27034_12_gram278_left : Option (Grid 12) := box27034_12_gram278_leftRows.map Grid.ofRows
private theorem box27034_12_gram278_left_eq : splitChild? row27034Orientation.signs box27034_12_gram278_run0 0 0 4 6 (-185840251373118) false = box27034_12_gram278_left := by decide +kernel

private def box27034_12_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram278_run0 0 0 4 6 (-185840251373118) true).map Grid.toRows)
private def box27034_12_gram278_right : Option (Grid 12) := box27034_12_gram278_rightRows.map Grid.ofRows
private theorem box27034_12_gram278_right_eq : splitChild? row27034Orientation.signs box27034_12_gram278_run0 0 0 4 6 (-185840251373118) true = box27034_12_gram278_right := by decide +kernel

private def box27034_12_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram278_left.bind (run row27034Orientation.signs 17 0x9140913090639143906292b09364b96390639062b34092b6b49663949364b9636340))).map Grid.toRows)
private def box27034_12_gram279_run0 : Option (Grid 12) := box27034_12_gram279_run0Rows.map Grid.ofRows
private theorem box27034_12_gram279_run0_eq : (box27034_12_gram278_left.bind (run row27034Orientation.signs 17 0x9140913090639143906292b09364b96390639062b34092b6b49663949364b9636340)) = box27034_12_gram279_run0 := by decide +kernel

private theorem box27034_12_gram279_run : box27034_12_gram278_left.bind (run row27034Orientation.signs 17 0x9140913090639143906292b09364b96390639062b34092b6b49663949364b9636340) = box27034_12_gram279_run0 :=
  box27034_12_gram279_run0_eq

def box27034_12_gram279 : Tree 12 := .close 17 0x9140913090639143906292b09364b96390639062b34092b6b49663949364b9636340
private theorem box27034_12_gram279_checked : box27034_12_gram279.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram278_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram279_run (by decide +kernel)

private def box27034_12_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram278_right.bind (run row27034Orientation.signs 7 0x6420429692b3b963936442606340))).map Grid.toRows)
private def box27034_12_gram280_run0 : Option (Grid 12) := box27034_12_gram280_run0Rows.map Grid.ofRows
private theorem box27034_12_gram280_run0_eq : (box27034_12_gram278_right.bind (run row27034Orientation.signs 7 0x6420429692b3b963936442606340)) = box27034_12_gram280_run0 := by decide +kernel

private theorem box27034_12_gram280_run : box27034_12_gram278_right.bind (run row27034Orientation.signs 7 0x6420429692b3b963936442606340) = box27034_12_gram280_run0 :=
  box27034_12_gram280_run0_eq

def box27034_12_gram280 : Tree 12 := .close 7 0x6420429692b3b963936442606340
private theorem box27034_12_gram280_checked : box27034_12_gram280.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram278_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram280_run (by decide +kernel)

def box27034_12_gram278 : Tree 12 := .split 6 0x42313210936421b0b2606340 4 6 (-185840251373118) box27034_12_gram279 box27034_12_gram280
private theorem box27034_12_gram278_checked : box27034_12_gram278.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram277_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram278_run box27034_12_gram278_left_eq box27034_12_gram278_right_eq box27034_12_gram279_checked box27034_12_gram280_checked

private def box27034_12_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram277_right.bind (run row27034Orientation.signs 11 0x92b090b6906292b6b96342313210936421b0b2606340))).map Grid.toRows)
private def box27034_12_gram281_run0 : Option (Grid 12) := box27034_12_gram281_run0Rows.map Grid.ofRows
private theorem box27034_12_gram281_run0_eq : (box27034_12_gram277_right.bind (run row27034Orientation.signs 11 0x92b090b6906292b6b96342313210936421b0b2606340)) = box27034_12_gram281_run0 := by decide +kernel

private theorem box27034_12_gram281_run : box27034_12_gram277_right.bind (run row27034Orientation.signs 11 0x92b090b6906292b6b96342313210936421b0b2606340) = box27034_12_gram281_run0 :=
  box27034_12_gram281_run0_eq

private def box27034_12_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram281_run0 0 0 4 6 (-185840251373118) false).map Grid.toRows)
private def box27034_12_gram281_left : Option (Grid 12) := box27034_12_gram281_leftRows.map Grid.ofRows
private theorem box27034_12_gram281_left_eq : splitChild? row27034Orientation.signs box27034_12_gram281_run0 0 0 4 6 (-185840251373118) false = box27034_12_gram281_left := by decide +kernel

private def box27034_12_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram281_run0 0 0 4 6 (-185840251373118) true).map Grid.toRows)
private def box27034_12_gram281_right : Option (Grid 12) := box27034_12_gram281_rightRows.map Grid.ofRows
private theorem box27034_12_gram281_right_eq : splitChild? row27034Orientation.signs box27034_12_gram281_run0 0 0 4 6 (-185840251373118) true = box27034_12_gram281_right := by decide +kernel

private def box27034_12_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram281_left.bind (run row27034Orientation.signs 2 0x61306394))).map Grid.toRows)
private def box27034_12_gram282_run0 : Option (Grid 12) := box27034_12_gram282_run0Rows.map Grid.ofRows
private theorem box27034_12_gram282_run0_eq : (box27034_12_gram281_left.bind (run row27034Orientation.signs 2 0x61306394)) = box27034_12_gram282_run0 := by decide +kernel

private theorem box27034_12_gram282_run : box27034_12_gram281_left.bind (run row27034Orientation.signs 2 0x61306394) = box27034_12_gram282_run0 :=
  box27034_12_gram282_run0_eq

def box27034_12_gram282 : Tree 12 := .close 2 0x61306394
private theorem box27034_12_gram282_checked : box27034_12_gram282.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram281_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram282_run (by decide +kernel)

private def box27034_12_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram281_right.bind (run row27034Orientation.signs 7 0x4296926492b34231214042969364))).map Grid.toRows)
private def box27034_12_gram283_run0 : Option (Grid 12) := box27034_12_gram283_run0Rows.map Grid.ofRows
private theorem box27034_12_gram283_run0_eq : (box27034_12_gram281_right.bind (run row27034Orientation.signs 7 0x4296926492b34231214042969364)) = box27034_12_gram283_run0 := by decide +kernel

private theorem box27034_12_gram283_run : box27034_12_gram281_right.bind (run row27034Orientation.signs 7 0x4296926492b34231214042969364) = box27034_12_gram283_run0 :=
  box27034_12_gram283_run0_eq

def box27034_12_gram283 : Tree 12 := .close 7 0x4296926492b34231214042969364
private theorem box27034_12_gram283_checked : box27034_12_gram283.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram281_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram283_run (by decide +kernel)

def box27034_12_gram281 : Tree 12 := .split 11 0x92b090b6906292b6b96342313210936421b0b2606340 4 6 (-185840251373118) box27034_12_gram282 box27034_12_gram283
private theorem box27034_12_gram281_checked : box27034_12_gram281.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram277_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram281_run box27034_12_gram281_left_eq box27034_12_gram281_right_eq box27034_12_gram282_checked box27034_12_gram283_checked

def box27034_12_gram277 : Tree 12 := .split 3 0xb140b410b310 0 6 (140339654262071) box27034_12_gram278 box27034_12_gram281
private theorem box27034_12_gram277_checked : box27034_12_gram277.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram276_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram277_run box27034_12_gram277_left_eq box27034_12_gram277_right_eq box27034_12_gram278_checked box27034_12_gram281_checked

private def box27034_12_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram276_right.bind (run row27034Orientation.signs 1 0xb140))).map Grid.toRows)
private def box27034_12_gram284_run0 : Option (Grid 12) := box27034_12_gram284_run0Rows.map Grid.ofRows
private theorem box27034_12_gram284_run0_eq : (box27034_12_gram276_right.bind (run row27034Orientation.signs 1 0xb140)) = box27034_12_gram284_run0 := by decide +kernel

private theorem box27034_12_gram284_run : box27034_12_gram276_right.bind (run row27034Orientation.signs 1 0xb140) = box27034_12_gram284_run0 :=
  box27034_12_gram284_run0_eq

private def box27034_12_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram284_run0 0 0 0 6 (140339654262071) false).map Grid.toRows)
private def box27034_12_gram284_left : Option (Grid 12) := box27034_12_gram284_leftRows.map Grid.ofRows
private theorem box27034_12_gram284_left_eq : splitChild? row27034Orientation.signs box27034_12_gram284_run0 0 0 0 6 (140339654262071) false = box27034_12_gram284_left := by decide +kernel

private def box27034_12_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram284_run0 0 0 0 6 (140339654262071) true).map Grid.toRows)
private def box27034_12_gram284_right : Option (Grid 12) := box27034_12_gram284_rightRows.map Grid.ofRows
private theorem box27034_12_gram284_right_eq : splitChild? row27034Orientation.signs box27034_12_gram284_run0 0 0 0 6 (140339654262071) true = box27034_12_gram284_right := by decide +kernel

private def box27034_12_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram284_left.bind (run row27034Orientation.signs 8 0xb3104231b1203210936421b0b2606340))).map Grid.toRows)
private def box27034_12_gram285_run0 : Option (Grid 12) := box27034_12_gram285_run0Rows.map Grid.ofRows
private theorem box27034_12_gram285_run0_eq : (box27034_12_gram284_left.bind (run row27034Orientation.signs 8 0xb3104231b1203210936421b0b2606340)) = box27034_12_gram285_run0 := by decide +kernel

private theorem box27034_12_gram285_run : box27034_12_gram284_left.bind (run row27034Orientation.signs 8 0xb3104231b1203210936421b0b2606340) = box27034_12_gram285_run0 :=
  box27034_12_gram285_run0_eq

private def box27034_12_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram285_run0 0 0 4 6 (-185840251373118) false).map Grid.toRows)
private def box27034_12_gram285_left : Option (Grid 12) := box27034_12_gram285_leftRows.map Grid.ofRows
private theorem box27034_12_gram285_left_eq : splitChild? row27034Orientation.signs box27034_12_gram285_run0 0 0 4 6 (-185840251373118) false = box27034_12_gram285_left := by decide +kernel

private def box27034_12_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram285_run0 0 0 4 6 (-185840251373118) true).map Grid.toRows)
private def box27034_12_gram285_right : Option (Grid 12) := box27034_12_gram285_rightRows.map Grid.ofRows
private theorem box27034_12_gram285_right_eq : splitChild? row27034Orientation.signs box27034_12_gram285_run0 0 0 4 6 (-185840251373118) true = box27034_12_gram285_right := by decide +kernel

private def box27034_12_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram285_left.bind (run row27034Orientation.signs 19 0x319491622140429692b492b3b963b463423121b0b140b49642966394936492b3b96363406140))).map Grid.toRows)
private def box27034_12_gram286_run0 : Option (Grid 12) := box27034_12_gram286_run0Rows.map Grid.ofRows
private theorem box27034_12_gram286_run0_eq : (box27034_12_gram285_left.bind (run row27034Orientation.signs 19 0x319491622140429692b492b3b963b463423121b0b140b49642966394936492b3b96363406140)) = box27034_12_gram286_run0 := by decide +kernel

private theorem box27034_12_gram286_run : box27034_12_gram285_left.bind (run row27034Orientation.signs 19 0x319491622140429692b492b3b963b463423121b0b140b49642966394936492b3b96363406140) = box27034_12_gram286_run0 :=
  box27034_12_gram286_run0_eq

def box27034_12_gram286 : Tree 12 := .close 19 0x319491622140429692b492b3b963b463423121b0b140b49642966394936492b3b96363406140
private theorem box27034_12_gram286_checked : box27034_12_gram286.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram285_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram286_run (by decide +kernel)

private def box27034_12_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram285_right.bind (run row27034Orientation.signs 6 0x429692b3b963936442606340))).map Grid.toRows)
private def box27034_12_gram287_run0 : Option (Grid 12) := box27034_12_gram287_run0Rows.map Grid.ofRows
private theorem box27034_12_gram287_run0_eq : (box27034_12_gram285_right.bind (run row27034Orientation.signs 6 0x429692b3b963936442606340)) = box27034_12_gram287_run0 := by decide +kernel

private theorem box27034_12_gram287_run : box27034_12_gram285_right.bind (run row27034Orientation.signs 6 0x429692b3b963936442606340) = box27034_12_gram287_run0 :=
  box27034_12_gram287_run0_eq

def box27034_12_gram287 : Tree 12 := .close 6 0x429692b3b963936442606340
private theorem box27034_12_gram287_checked : box27034_12_gram287.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram285_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram287_run (by decide +kernel)

def box27034_12_gram285 : Tree 12 := .split 8 0xb3104231b1203210936421b0b2606340 4 6 (-185840251373118) box27034_12_gram286 box27034_12_gram287
private theorem box27034_12_gram285_checked : box27034_12_gram285.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram284_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram285_run box27034_12_gram285_left_eq box27034_12_gram285_right_eq box27034_12_gram286_checked box27034_12_gram287_checked

private def box27034_12_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram284_right.bind (run row27034Orientation.signs 28 0x403242313240214042303210429692b432412140429692b4b9634231b410b3103210429692b3b96321b0b120b3103210936421b0b2606340))).map Grid.toRows)
private def box27034_12_gram288_run0 : Option (Grid 12) := box27034_12_gram288_run0Rows.map Grid.ofRows
private theorem box27034_12_gram288_run0_eq : (box27034_12_gram284_right.bind (run row27034Orientation.signs 28 0x403242313240214042303210429692b432412140429692b4b9634231b410b3103210429692b3b96321b0b120b3103210936421b0b2606340)) = box27034_12_gram288_run0 := by decide +kernel

private theorem box27034_12_gram288_run : box27034_12_gram284_right.bind (run row27034Orientation.signs 28 0x403242313240214042303210429692b432412140429692b4b9634231b410b3103210429692b3b96321b0b120b3103210936421b0b2606340) = box27034_12_gram288_run0 :=
  box27034_12_gram288_run0_eq

def box27034_12_gram288 : Tree 12 := .close 28 0x403242313240214042303210429692b432412140429692b4b9634231b410b3103210429692b3b96321b0b120b3103210936421b0b2606340
private theorem box27034_12_gram288_checked : box27034_12_gram288.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram284_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram288_run (by decide +kernel)

def box27034_12_gram284 : Tree 12 := .split 1 0xb140 0 6 (140339654262071) box27034_12_gram285 box27034_12_gram288
private theorem box27034_12_gram284_checked : box27034_12_gram284.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram276_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram284_run box27034_12_gram284_left_eq box27034_12_gram284_right_eq box27034_12_gram285_checked box27034_12_gram288_checked

def box27034_12_gram276 : Tree 12 := .split 3 0xb49663944260 0 11 (91896260770222) box27034_12_gram277 box27034_12_gram284
private theorem box27034_12_gram276_checked : box27034_12_gram276.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram275_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram276_run box27034_12_gram276_left_eq box27034_12_gram276_right_eq box27034_12_gram277_checked box27034_12_gram284_checked

private theorem box27034_12_gram289_run : box27034_12_gram275_right.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram275_right :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram275_right

private def box27034_12_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram275_right 0 0 0 11 (91896260770222) false).map Grid.toRows)
private def box27034_12_gram289_left : Option (Grid 12) := box27034_12_gram289_leftRows.map Grid.ofRows
private theorem box27034_12_gram289_left_eq : splitChild? row27034Orientation.signs box27034_12_gram275_right 0 0 0 11 (91896260770222) false = box27034_12_gram289_left := by decide +kernel

private def box27034_12_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram275_right 0 0 0 11 (91896260770222) true).map Grid.toRows)
private def box27034_12_gram289_right : Option (Grid 12) := box27034_12_gram289_rightRows.map Grid.ofRows
private theorem box27034_12_gram289_right_eq : splitChild? row27034Orientation.signs box27034_12_gram275_right 0 0 0 11 (91896260770222) true = box27034_12_gram289_right := by decide +kernel

private def box27034_12_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram289_left.bind (run row27034Orientation.signs 6 0x321021b0b260b140b410b310))).map Grid.toRows)
private def box27034_12_gram290_run0 : Option (Grid 12) := box27034_12_gram290_run0Rows.map Grid.ofRows
private theorem box27034_12_gram290_run0_eq : (box27034_12_gram289_left.bind (run row27034Orientation.signs 6 0x321021b0b260b140b410b310)) = box27034_12_gram290_run0 := by decide +kernel

private theorem box27034_12_gram290_run : box27034_12_gram289_left.bind (run row27034Orientation.signs 6 0x321021b0b260b140b410b310) = box27034_12_gram290_run0 :=
  box27034_12_gram290_run0_eq

private def box27034_12_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram290_run0 0 0 4 6 (-140339654262072) false).map Grid.toRows)
private def box27034_12_gram290_left : Option (Grid 12) := box27034_12_gram290_leftRows.map Grid.ofRows
private theorem box27034_12_gram290_left_eq : splitChild? row27034Orientation.signs box27034_12_gram290_run0 0 0 4 6 (-140339654262072) false = box27034_12_gram290_left := by decide +kernel

private def box27034_12_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram290_run0 0 0 4 6 (-140339654262072) true).map Grid.toRows)
private def box27034_12_gram290_right : Option (Grid 12) := box27034_12_gram290_rightRows.map Grid.ofRows
private theorem box27034_12_gram290_right_eq : splitChild? row27034Orientation.signs box27034_12_gram290_run0 0 0 4 6 (-140339654262072) true = box27034_12_gram290_right := by decide +kernel

private def box27034_12_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram290_left.bind (run row27034Orientation.signs 15 0x906292319031b9639143904342313210936421b0b140b496429663946340))).map Grid.toRows)
private def box27034_12_gram291_run0 : Option (Grid 12) := box27034_12_gram291_run0Rows.map Grid.ofRows
private theorem box27034_12_gram291_run0_eq : (box27034_12_gram290_left.bind (run row27034Orientation.signs 15 0x906292319031b9639143904342313210936421b0b140b496429663946340)) = box27034_12_gram291_run0 := by decide +kernel

private theorem box27034_12_gram291_run : box27034_12_gram290_left.bind (run row27034Orientation.signs 15 0x906292319031b9639143904342313210936421b0b140b496429663946340) = box27034_12_gram291_run0 :=
  box27034_12_gram291_run0_eq

private def box27034_12_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram291_run0 0 0 0 6 (140339654262071) false).map Grid.toRows)
private def box27034_12_gram291_left : Option (Grid 12) := box27034_12_gram291_leftRows.map Grid.ofRows
private theorem box27034_12_gram291_left_eq : splitChild? row27034Orientation.signs box27034_12_gram291_run0 0 0 0 6 (140339654262071) false = box27034_12_gram291_left := by decide +kernel

private def box27034_12_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram291_run0 0 0 0 6 (140339654262071) true).map Grid.toRows)
private def box27034_12_gram291_right : Option (Grid 12) := box27034_12_gram291_rightRows.map Grid.ofRows
private theorem box27034_12_gram291_right_eq : splitChild? row27034Orientation.signs box27034_12_gram291_run0 0 0 0 6 (140339654262071) true = box27034_12_gram291_right := by decide +kernel

private def box27034_12_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram291_left.bind (run row27034Orientation.signs 5 0x60949064906292b0b260))).map Grid.toRows)
private def box27034_12_gram292_run0 : Option (Grid 12) := box27034_12_gram292_run0Rows.map Grid.ofRows
private theorem box27034_12_gram292_run0_eq : (box27034_12_gram291_left.bind (run row27034Orientation.signs 5 0x60949064906292b0b260)) = box27034_12_gram292_run0 := by decide +kernel

private theorem box27034_12_gram292_run : box27034_12_gram291_left.bind (run row27034Orientation.signs 5 0x60949064906292b0b260) = box27034_12_gram292_run0 :=
  box27034_12_gram292_run0_eq

def box27034_12_gram292 : Tree 12 := .close 5 0x60949064906292b0b260
private theorem box27034_12_gram292_checked : box27034_12_gram292.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram291_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram292_run (by decide +kernel)

private def box27034_12_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram291_right.bind (run row27034Orientation.signs 5 0x6240429692b0b2604260))).map Grid.toRows)
private def box27034_12_gram293_run0 : Option (Grid 12) := box27034_12_gram293_run0Rows.map Grid.ofRows
private theorem box27034_12_gram293_run0_eq : (box27034_12_gram291_right.bind (run row27034Orientation.signs 5 0x6240429692b0b2604260)) = box27034_12_gram293_run0 := by decide +kernel

private theorem box27034_12_gram293_run : box27034_12_gram291_right.bind (run row27034Orientation.signs 5 0x6240429692b0b2604260) = box27034_12_gram293_run0 :=
  box27034_12_gram293_run0_eq

def box27034_12_gram293 : Tree 12 := .close 5 0x6240429692b0b2604260
private theorem box27034_12_gram293_checked : box27034_12_gram293.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram291_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram293_run (by decide +kernel)

def box27034_12_gram291 : Tree 12 := .split 15 0x906292319031b9639143904342313210936421b0b140b496429663946340 0 6 (140339654262071) box27034_12_gram292 box27034_12_gram293
private theorem box27034_12_gram291_checked : box27034_12_gram291.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram290_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram291_run box27034_12_gram291_left_eq box27034_12_gram291_right_eq box27034_12_gram292_checked box27034_12_gram293_checked

private def box27034_12_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram290_right.bind (run row27034Orientation.signs 2 0x93646340))).map Grid.toRows)
private def box27034_12_gram294_run0 : Option (Grid 12) := box27034_12_gram294_run0Rows.map Grid.ofRows
private theorem box27034_12_gram294_run0_eq : (box27034_12_gram290_right.bind (run row27034Orientation.signs 2 0x93646340)) = box27034_12_gram294_run0 := by decide +kernel

private theorem box27034_12_gram294_run : box27034_12_gram290_right.bind (run row27034Orientation.signs 2 0x93646340) = box27034_12_gram294_run0 :=
  box27034_12_gram294_run0_eq

private def box27034_12_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram294_run0 0 0 0 6 (140339654262071) false).map Grid.toRows)
private def box27034_12_gram294_left : Option (Grid 12) := box27034_12_gram294_leftRows.map Grid.ofRows
private theorem box27034_12_gram294_left_eq : splitChild? row27034Orientation.signs box27034_12_gram294_run0 0 0 0 6 (140339654262071) false = box27034_12_gram294_left := by decide +kernel

private def box27034_12_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram294_run0 0 0 0 6 (140339654262071) true).map Grid.toRows)
private def box27034_12_gram294_right : Option (Grid 12) := box27034_12_gram294_rightRows.map Grid.ofRows
private theorem box27034_12_gram294_right_eq : splitChild? row27034Orientation.signs box27034_12_gram294_run0 0 0 0 6 (140339654262071) true = box27034_12_gram294_right := by decide +kernel

private def box27034_12_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram294_left.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260))).map Grid.toRows)
private def box27034_12_gram295_run0 : Option (Grid 12) := box27034_12_gram295_run0Rows.map Grid.ofRows
private theorem box27034_12_gram295_run0_eq : (box27034_12_gram294_left.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260)) = box27034_12_gram295_run0 := by decide +kernel

private theorem box27034_12_gram295_run : box27034_12_gram294_left.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260) = box27034_12_gram295_run0 :=
  box27034_12_gram295_run0_eq

def box27034_12_gram295 : Tree 12 := .close 5 0x4296926442b0b460b260
private theorem box27034_12_gram295_checked : box27034_12_gram295.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram294_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram295_run (by decide +kernel)

private def box27034_12_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram294_right.bind (run row27034Orientation.signs 16 0x926492b3b96342b0b460b410b3104296936492b3b963b260b160634061406120))).map Grid.toRows)
private def box27034_12_gram296_run0 : Option (Grid 12) := box27034_12_gram296_run0Rows.map Grid.ofRows
private theorem box27034_12_gram296_run0_eq : (box27034_12_gram294_right.bind (run row27034Orientation.signs 16 0x926492b3b96342b0b460b410b3104296936492b3b963b260b160634061406120)) = box27034_12_gram296_run0 := by decide +kernel

private theorem box27034_12_gram296_run : box27034_12_gram294_right.bind (run row27034Orientation.signs 16 0x926492b3b96342b0b460b410b3104296936492b3b963b260b160634061406120) = box27034_12_gram296_run0 :=
  box27034_12_gram296_run0_eq

def box27034_12_gram296 : Tree 12 := .close 16 0x926492b3b96342b0b460b410b3104296936492b3b963b260b160634061406120
private theorem box27034_12_gram296_checked : box27034_12_gram296.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram294_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram296_run (by decide +kernel)

def box27034_12_gram294 : Tree 12 := .split 2 0x93646340 0 6 (140339654262071) box27034_12_gram295 box27034_12_gram296
private theorem box27034_12_gram294_checked : box27034_12_gram294.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram290_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram294_run box27034_12_gram294_left_eq box27034_12_gram294_right_eq box27034_12_gram295_checked box27034_12_gram296_checked

def box27034_12_gram290 : Tree 12 := .split 6 0x321021b0b260b140b410b310 4 6 (-140339654262072) box27034_12_gram291 box27034_12_gram294
private theorem box27034_12_gram290_checked : box27034_12_gram290.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram289_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram290_run box27034_12_gram290_left_eq box27034_12_gram290_right_eq box27034_12_gram291_checked box27034_12_gram294_checked

private def box27034_12_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram289_right.bind (run row27034Orientation.signs 6 0x42314210321021b0b260b310))).map Grid.toRows)
private def box27034_12_gram297_run0 : Option (Grid 12) := box27034_12_gram297_run0Rows.map Grid.ofRows
private theorem box27034_12_gram297_run0_eq : (box27034_12_gram289_right.bind (run row27034Orientation.signs 6 0x42314210321021b0b260b310)) = box27034_12_gram297_run0 := by decide +kernel

private theorem box27034_12_gram297_run : box27034_12_gram289_right.bind (run row27034Orientation.signs 6 0x42314210321021b0b260b310) = box27034_12_gram297_run0 :=
  box27034_12_gram297_run0_eq

private def box27034_12_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram297_run0 0 0 4 6 (-140339654262072) false).map Grid.toRows)
private def box27034_12_gram297_left : Option (Grid 12) := box27034_12_gram297_leftRows.map Grid.ofRows
private theorem box27034_12_gram297_left_eq : splitChild? row27034Orientation.signs box27034_12_gram297_run0 0 0 4 6 (-140339654262072) false = box27034_12_gram297_left := by decide +kernel

private def box27034_12_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram297_run0 0 0 4 6 (-140339654262072) true).map Grid.toRows)
private def box27034_12_gram297_right : Option (Grid 12) := box27034_12_gram297_rightRows.map Grid.ofRows
private theorem box27034_12_gram297_right_eq : splitChild? row27034Orientation.signs box27034_12_gram297_run0 0 0 4 6 (-140339654262072) true = box27034_12_gram297_right := by decide +kernel

private def box27034_12_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram297_left.bind (run row27034Orientation.signs 31 0x42303210429632419231214032104296423192b021403210429690629231423190312140429692b3b9639143904342313210936421b0b140b49663946340))).map Grid.toRows)
private def box27034_12_gram298_run0 : Option (Grid 12) := box27034_12_gram298_run0Rows.map Grid.ofRows
private theorem box27034_12_gram298_run0_eq : (box27034_12_gram297_left.bind (run row27034Orientation.signs 31 0x42303210429632419231214032104296423192b021403210429690629231423190312140429692b3b9639143904342313210936421b0b140b49663946340)) = box27034_12_gram298_run0 := by decide +kernel

private theorem box27034_12_gram298_run : box27034_12_gram297_left.bind (run row27034Orientation.signs 31 0x42303210429632419231214032104296423192b021403210429690629231423190312140429692b3b9639143904342313210936421b0b140b49663946340) = box27034_12_gram298_run0 :=
  box27034_12_gram298_run0_eq

def box27034_12_gram298 : Tree 12 := .close 31 0x42303210429632419231214032104296423192b021403210429690629231423190312140429692b3b9639143904342313210936421b0b140b49663946340
private theorem box27034_12_gram298_checked : box27034_12_gram298.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram297_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram298_run (by decide +kernel)

private def box27034_12_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram297_right.bind (run row27034Orientation.signs 2 0x93646340))).map Grid.toRows)
private def box27034_12_gram299_run0 : Option (Grid 12) := box27034_12_gram299_run0Rows.map Grid.ofRows
private theorem box27034_12_gram299_run0_eq : (box27034_12_gram297_right.bind (run row27034Orientation.signs 2 0x93646340)) = box27034_12_gram299_run0 := by decide +kernel

private theorem box27034_12_gram299_run : box27034_12_gram297_right.bind (run row27034Orientation.signs 2 0x93646340) = box27034_12_gram299_run0 :=
  box27034_12_gram299_run0_eq

private def box27034_12_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram299_run0 0 0 0 6 (140339654262071) false).map Grid.toRows)
private def box27034_12_gram299_left : Option (Grid 12) := box27034_12_gram299_leftRows.map Grid.ofRows
private theorem box27034_12_gram299_left_eq : splitChild? row27034Orientation.signs box27034_12_gram299_run0 0 0 0 6 (140339654262071) false = box27034_12_gram299_left := by decide +kernel

private def box27034_12_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram299_run0 0 0 0 6 (140339654262071) true).map Grid.toRows)
private def box27034_12_gram299_right : Option (Grid 12) := box27034_12_gram299_rightRows.map Grid.ofRows
private theorem box27034_12_gram299_right_eq : splitChild? row27034Orientation.signs box27034_12_gram299_run0 0 0 0 6 (140339654262071) true = box27034_12_gram299_right := by decide +kernel

private def box27034_12_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram299_left.bind (run row27034Orientation.signs 10 0x429692b3b963b321b2604260b160216063406140))).map Grid.toRows)
private def box27034_12_gram300_run0 : Option (Grid 12) := box27034_12_gram300_run0Rows.map Grid.ofRows
private theorem box27034_12_gram300_run0_eq : (box27034_12_gram299_left.bind (run row27034Orientation.signs 10 0x429692b3b963b321b2604260b160216063406140)) = box27034_12_gram300_run0 := by decide +kernel

private theorem box27034_12_gram300_run : box27034_12_gram299_left.bind (run row27034Orientation.signs 10 0x429692b3b963b321b2604260b160216063406140) = box27034_12_gram300_run0 :=
  box27034_12_gram300_run0_eq

def box27034_12_gram300 : Tree 12 := .close 10 0x429692b3b963b321b2604260b160216063406140
private theorem box27034_12_gram300_checked : box27034_12_gram300.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram299_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram300_run (by decide +kernel)

private def box27034_12_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram299_right.bind (run row27034Orientation.signs 7 0x6420429692b3b963b26042606340))).map Grid.toRows)
private def box27034_12_gram301_run0 : Option (Grid 12) := box27034_12_gram301_run0Rows.map Grid.ofRows
private theorem box27034_12_gram301_run0_eq : (box27034_12_gram299_right.bind (run row27034Orientation.signs 7 0x6420429692b3b963b26042606340)) = box27034_12_gram301_run0 := by decide +kernel

private theorem box27034_12_gram301_run : box27034_12_gram299_right.bind (run row27034Orientation.signs 7 0x6420429692b3b963b26042606340) = box27034_12_gram301_run0 :=
  box27034_12_gram301_run0_eq

def box27034_12_gram301 : Tree 12 := .close 7 0x6420429692b3b963b26042606340
private theorem box27034_12_gram301_checked : box27034_12_gram301.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram299_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram301_run (by decide +kernel)

def box27034_12_gram299 : Tree 12 := .split 2 0x93646340 0 6 (140339654262071) box27034_12_gram300 box27034_12_gram301
private theorem box27034_12_gram299_checked : box27034_12_gram299.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram297_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram299_run box27034_12_gram299_left_eq box27034_12_gram299_right_eq box27034_12_gram300_checked box27034_12_gram301_checked

def box27034_12_gram297 : Tree 12 := .split 6 0x42314210321021b0b260b310 4 6 (-140339654262072) box27034_12_gram298 box27034_12_gram299
private theorem box27034_12_gram297_checked : box27034_12_gram297.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram289_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram297_run box27034_12_gram297_left_eq box27034_12_gram297_right_eq box27034_12_gram298_checked box27034_12_gram299_checked

def box27034_12_gram289 : Tree 12 := .split 0 0x0 0 11 (91896260770222) box27034_12_gram290 box27034_12_gram297
private theorem box27034_12_gram289_checked : box27034_12_gram289.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram275_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram289_run box27034_12_gram289_left_eq box27034_12_gram289_right_eq box27034_12_gram290_checked box27034_12_gram297_checked

def box27034_12_gram275 : Tree 12 := .split 0 0x0 4 6 (-163089952817595) box27034_12_gram276 box27034_12_gram289
private theorem box27034_12_gram275_checked : box27034_12_gram275.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram274_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram275_run box27034_12_gram275_left_eq box27034_12_gram275_right_eq box27034_12_gram276_checked box27034_12_gram289_checked

private def box27034_12_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram274_right.bind (run row27034Orientation.signs 3 0x426161406120))).map Grid.toRows)
private def box27034_12_gram302_run0 : Option (Grid 12) := box27034_12_gram302_run0Rows.map Grid.ofRows
private theorem box27034_12_gram302_run0_eq : (box27034_12_gram274_right.bind (run row27034Orientation.signs 3 0x426161406120)) = box27034_12_gram302_run0 := by decide +kernel

private theorem box27034_12_gram302_run : box27034_12_gram274_right.bind (run row27034Orientation.signs 3 0x426161406120) = box27034_12_gram302_run0 :=
  box27034_12_gram302_run0_eq

private def box27034_12_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram302_run0 0 0 4 6 (-163089952817595) false).map Grid.toRows)
private def box27034_12_gram302_left : Option (Grid 12) := box27034_12_gram302_leftRows.map Grid.ofRows
private theorem box27034_12_gram302_left_eq : splitChild? row27034Orientation.signs box27034_12_gram302_run0 0 0 4 6 (-163089952817595) false = box27034_12_gram302_left := by decide +kernel

private def box27034_12_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram302_run0 0 0 4 6 (-163089952817595) true).map Grid.toRows)
private def box27034_12_gram302_right : Option (Grid 12) := box27034_12_gram302_rightRows.map Grid.ofRows
private theorem box27034_12_gram302_right_eq : splitChild? row27034Orientation.signs box27034_12_gram302_run0 0 0 4 6 (-163089952817595) true = box27034_12_gram302_right := by decide +kernel

private def box27034_12_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram302_left.bind (run row27034Orientation.signs 1 0x1064))).map Grid.toRows)
private def box27034_12_gram303_run0 : Option (Grid 12) := box27034_12_gram303_run0Rows.map Grid.ofRows
private theorem box27034_12_gram303_run0_eq : (box27034_12_gram302_left.bind (run row27034Orientation.signs 1 0x1064)) = box27034_12_gram303_run0 := by decide +kernel

private theorem box27034_12_gram303_run : box27034_12_gram302_left.bind (run row27034Orientation.signs 1 0x1064) = box27034_12_gram303_run0 :=
  box27034_12_gram303_run0_eq

def box27034_12_gram303 : Tree 12 := .close 1 0x1064
private theorem box27034_12_gram303_checked : box27034_12_gram303.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram302_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram303_run (by decide +kernel)

private theorem box27034_12_gram304_run : box27034_12_gram302_right.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram302_right :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram302_right

private def box27034_12_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram302_right 0 0 0 11 (91896260770222) false).map Grid.toRows)
private def box27034_12_gram304_left : Option (Grid 12) := box27034_12_gram304_leftRows.map Grid.ofRows
private theorem box27034_12_gram304_left_eq : splitChild? row27034Orientation.signs box27034_12_gram302_right 0 0 0 11 (91896260770222) false = box27034_12_gram304_left := by decide +kernel

private def box27034_12_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram302_right 0 0 0 11 (91896260770222) true).map Grid.toRows)
private def box27034_12_gram304_right : Option (Grid 12) := box27034_12_gram304_rightRows.map Grid.ofRows
private theorem box27034_12_gram304_right_eq : splitChild? row27034Orientation.signs box27034_12_gram302_right 0 0 0 11 (91896260770222) true = box27034_12_gram304_right := by decide +kernel

private def box27034_12_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram304_left.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_12_gram305_run0 : Option (Grid 12) := box27034_12_gram305_run0Rows.map Grid.ofRows
private theorem box27034_12_gram305_run0_eq : (box27034_12_gram304_left.bind (run row27034Orientation.signs 1 0xb310)) = box27034_12_gram305_run0 := by decide +kernel

private theorem box27034_12_gram305_run : box27034_12_gram304_left.bind (run row27034Orientation.signs 1 0xb310) = box27034_12_gram305_run0 :=
  box27034_12_gram305_run0_eq

private def box27034_12_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram305_run0 0 0 0 6 (185840251373117) false).map Grid.toRows)
private def box27034_12_gram305_left : Option (Grid 12) := box27034_12_gram305_leftRows.map Grid.ofRows
private theorem box27034_12_gram305_left_eq : splitChild? row27034Orientation.signs box27034_12_gram305_run0 0 0 0 6 (185840251373117) false = box27034_12_gram305_left := by decide +kernel

private def box27034_12_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram305_run0 0 0 0 6 (185840251373117) true).map Grid.toRows)
private def box27034_12_gram305_right : Option (Grid 12) := box27034_12_gram305_rightRows.map Grid.ofRows
private theorem box27034_12_gram305_right_eq : splitChild? row27034Orientation.signs box27034_12_gram305_run0 0 0 0 6 (185840251373117) true = box27034_12_gram305_right := by decide +kernel

private def box27034_12_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram305_left.bind (run row27034Orientation.signs 4 0x42313210b2602160))).map Grid.toRows)
private def box27034_12_gram306_run0 : Option (Grid 12) := box27034_12_gram306_run0Rows.map Grid.ofRows
private theorem box27034_12_gram306_run0_eq : (box27034_12_gram305_left.bind (run row27034Orientation.signs 4 0x42313210b2602160)) = box27034_12_gram306_run0 := by decide +kernel

private theorem box27034_12_gram306_run : box27034_12_gram305_left.bind (run row27034Orientation.signs 4 0x42313210b2602160) = box27034_12_gram306_run0 :=
  box27034_12_gram306_run0_eq

private def box27034_12_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram306_run0 0 0 4 6 (-140339654262072) false).map Grid.toRows)
private def box27034_12_gram306_left : Option (Grid 12) := box27034_12_gram306_leftRows.map Grid.ofRows
private theorem box27034_12_gram306_left_eq : splitChild? row27034Orientation.signs box27034_12_gram306_run0 0 0 4 6 (-140339654262072) false = box27034_12_gram306_left := by decide +kernel

private def box27034_12_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram306_run0 0 0 4 6 (-140339654262072) true).map Grid.toRows)
private def box27034_12_gram306_right : Option (Grid 12) := box27034_12_gram306_rightRows.map Grid.ofRows
private theorem box27034_12_gram306_right_eq : splitChild? row27034Orientation.signs box27034_12_gram306_run0 0 0 4 6 (-140339654262072) true = box27034_12_gram306_right := by decide +kernel

private def box27034_12_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram306_left.bind (run row27034Orientation.signs 11 0x429692b3b96342313210936421b0b1406394b4606340))).map Grid.toRows)
private def box27034_12_gram307_run0 : Option (Grid 12) := box27034_12_gram307_run0Rows.map Grid.ofRows
private theorem box27034_12_gram307_run0_eq : (box27034_12_gram306_left.bind (run row27034Orientation.signs 11 0x429692b3b96342313210936421b0b1406394b4606340)) = box27034_12_gram307_run0 := by decide +kernel

private theorem box27034_12_gram307_run : box27034_12_gram306_left.bind (run row27034Orientation.signs 11 0x429692b3b96342313210936421b0b1406394b4606340) = box27034_12_gram307_run0 :=
  box27034_12_gram307_run0_eq

def box27034_12_gram307 : Tree 12 := .close 11 0x429692b3b96342313210936421b0b1406394b4606340
private theorem box27034_12_gram307_checked : box27034_12_gram307.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram306_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram307_run (by decide +kernel)

private def box27034_12_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram306_right.bind (run row27034Orientation.signs 7 0x6420429692b3b963936442606340))).map Grid.toRows)
private def box27034_12_gram308_run0 : Option (Grid 12) := box27034_12_gram308_run0Rows.map Grid.ofRows
private theorem box27034_12_gram308_run0_eq : (box27034_12_gram306_right.bind (run row27034Orientation.signs 7 0x6420429692b3b963936442606340)) = box27034_12_gram308_run0 := by decide +kernel

private theorem box27034_12_gram308_run : box27034_12_gram306_right.bind (run row27034Orientation.signs 7 0x6420429692b3b963936442606340) = box27034_12_gram308_run0 :=
  box27034_12_gram308_run0_eq

def box27034_12_gram308 : Tree 12 := .close 7 0x6420429692b3b963936442606340
private theorem box27034_12_gram308_checked : box27034_12_gram308.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram306_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram308_run (by decide +kernel)

def box27034_12_gram306 : Tree 12 := .split 4 0x42313210b2602160 4 6 (-140339654262072) box27034_12_gram307 box27034_12_gram308
private theorem box27034_12_gram306_checked : box27034_12_gram306.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram305_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram306_run box27034_12_gram306_left_eq box27034_12_gram306_right_eq box27034_12_gram307_checked box27034_12_gram308_checked

private def box27034_12_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram305_right.bind (run row27034Orientation.signs 10 0x21b0b260b140321060b2b460b260216061406120))).map Grid.toRows)
private def box27034_12_gram309_run0 : Option (Grid 12) := box27034_12_gram309_run0Rows.map Grid.ofRows
private theorem box27034_12_gram309_run0_eq : (box27034_12_gram305_right.bind (run row27034Orientation.signs 10 0x21b0b260b140321060b2b460b260216061406120)) = box27034_12_gram309_run0 := by decide +kernel

private theorem box27034_12_gram309_run : box27034_12_gram305_right.bind (run row27034Orientation.signs 10 0x21b0b260b140321060b2b460b260216061406120) = box27034_12_gram309_run0 :=
  box27034_12_gram309_run0_eq

private def box27034_12_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram309_run0 0 0 4 6 (-139948185125617) false).map Grid.toRows)
private def box27034_12_gram309_left : Option (Grid 12) := box27034_12_gram309_leftRows.map Grid.ofRows
private theorem box27034_12_gram309_left_eq : splitChild? row27034Orientation.signs box27034_12_gram309_run0 0 0 4 6 (-139948185125617) false = box27034_12_gram309_left := by decide +kernel

private def box27034_12_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram309_run0 0 0 4 6 (-139948185125617) true).map Grid.toRows)
private def box27034_12_gram309_right : Option (Grid 12) := box27034_12_gram309_rightRows.map Grid.ofRows
private theorem box27034_12_gram309_right_eq : splitChild? row27034Orientation.signs box27034_12_gram309_run0 0 0 4 6 (-139948185125617) true = box27034_12_gram309_right := by decide +kernel

private def box27034_12_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram309_left.bind (run row27034Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27034_12_gram310_run0 : Option (Grid 12) := box27034_12_gram310_run0Rows.map Grid.ofRows
private theorem box27034_12_gram310_run0_eq : (box27034_12_gram309_left.bind (run row27034Orientation.signs 1 0x6041)) = box27034_12_gram310_run0 := by decide +kernel

private theorem box27034_12_gram310_run : box27034_12_gram309_left.bind (run row27034Orientation.signs 1 0x6041) = box27034_12_gram310_run0 :=
  box27034_12_gram310_run0_eq

def box27034_12_gram310 : Tree 12 := .close 1 0x6041
private theorem box27034_12_gram310_checked : box27034_12_gram310.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram309_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram310_run (by decide +kernel)

private def box27034_12_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram309_right.bind (run row27034Orientation.signs 6 0x429692314231936491646340))).map Grid.toRows)
private def box27034_12_gram311_run0 : Option (Grid 12) := box27034_12_gram311_run0Rows.map Grid.ofRows
private theorem box27034_12_gram311_run0_eq : (box27034_12_gram309_right.bind (run row27034Orientation.signs 6 0x429692314231936491646340)) = box27034_12_gram311_run0 := by decide +kernel

private theorem box27034_12_gram311_run : box27034_12_gram309_right.bind (run row27034Orientation.signs 6 0x429692314231936491646340) = box27034_12_gram311_run0 :=
  box27034_12_gram311_run0_eq

def box27034_12_gram311 : Tree 12 := .close 6 0x429692314231936491646340
private theorem box27034_12_gram311_checked : box27034_12_gram311.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram309_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram311_run (by decide +kernel)

def box27034_12_gram309 : Tree 12 := .split 10 0x21b0b260b140321060b2b460b260216061406120 4 6 (-139948185125617) box27034_12_gram310 box27034_12_gram311
private theorem box27034_12_gram309_checked : box27034_12_gram309.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram305_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram309_run box27034_12_gram309_left_eq box27034_12_gram309_right_eq box27034_12_gram310_checked box27034_12_gram311_checked

def box27034_12_gram305 : Tree 12 := .split 1 0xb310 0 6 (185840251373117) box27034_12_gram306 box27034_12_gram309
private theorem box27034_12_gram305_checked : box27034_12_gram305.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram304_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram305_run box27034_12_gram305_left_eq box27034_12_gram305_right_eq box27034_12_gram306_checked box27034_12_gram309_checked

private theorem box27034_12_gram312_run : box27034_12_gram304_right.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram304_right :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram304_right

private def box27034_12_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram304_right 0 0 0 6 (185840251373117) false).map Grid.toRows)
private def box27034_12_gram312_left : Option (Grid 12) := box27034_12_gram312_leftRows.map Grid.ofRows
private theorem box27034_12_gram312_left_eq : splitChild? row27034Orientation.signs box27034_12_gram304_right 0 0 0 6 (185840251373117) false = box27034_12_gram312_left := by decide +kernel

private def box27034_12_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram304_right 0 0 0 6 (185840251373117) true).map Grid.toRows)
private def box27034_12_gram312_right : Option (Grid 12) := box27034_12_gram312_rightRows.map Grid.ofRows
private theorem box27034_12_gram312_right_eq : splitChild? row27034Orientation.signs box27034_12_gram304_right 0 0 0 6 (185840251373117) true = box27034_12_gram312_right := by decide +kernel

private def box27034_12_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram312_left.bind (run row27034Orientation.signs 6 0x4231b3103210b120b2602160))).map Grid.toRows)
private def box27034_12_gram313_run0 : Option (Grid 12) := box27034_12_gram313_run0Rows.map Grid.ofRows
private theorem box27034_12_gram313_run0_eq : (box27034_12_gram312_left.bind (run row27034Orientation.signs 6 0x4231b3103210b120b2602160)) = box27034_12_gram313_run0 := by decide +kernel

private theorem box27034_12_gram313_run : box27034_12_gram312_left.bind (run row27034Orientation.signs 6 0x4231b3103210b120b2602160) = box27034_12_gram313_run0 :=
  box27034_12_gram313_run0_eq

private def box27034_12_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram313_run0 0 0 4 6 (-140339654262072) false).map Grid.toRows)
private def box27034_12_gram313_left : Option (Grid 12) := box27034_12_gram313_leftRows.map Grid.ofRows
private theorem box27034_12_gram313_left_eq : splitChild? row27034Orientation.signs box27034_12_gram313_run0 0 0 4 6 (-140339654262072) false = box27034_12_gram313_left := by decide +kernel

private def box27034_12_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram313_run0 0 0 4 6 (-140339654262072) true).map Grid.toRows)
private def box27034_12_gram313_right : Option (Grid 12) := box27034_12_gram313_rightRows.map Grid.ofRows
private theorem box27034_12_gram313_right_eq : splitChild? row27034Orientation.signs box27034_12_gram313_run0 0 0 4 6 (-140339654262072) true = box27034_12_gram313_right := by decide +kernel

private def box27034_12_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram313_left.bind (run row27034Orientation.signs 16 0x429692b34231214032104296936492b3b963423121b0b140b496639493646340))).map Grid.toRows)
private def box27034_12_gram314_run0 : Option (Grid 12) := box27034_12_gram314_run0Rows.map Grid.ofRows
private theorem box27034_12_gram314_run0_eq : (box27034_12_gram313_left.bind (run row27034Orientation.signs 16 0x429692b34231214032104296936492b3b963423121b0b140b496639493646340)) = box27034_12_gram314_run0 := by decide +kernel

private theorem box27034_12_gram314_run : box27034_12_gram313_left.bind (run row27034Orientation.signs 16 0x429692b34231214032104296936492b3b963423121b0b140b496639493646340) = box27034_12_gram314_run0 :=
  box27034_12_gram314_run0_eq

def box27034_12_gram314 : Tree 12 := .close 16 0x429692b34231214032104296936492b3b963423121b0b140b496639493646340
private theorem box27034_12_gram314_checked : box27034_12_gram314.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram313_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram314_run (by decide +kernel)

private def box27034_12_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram313_right.bind (run row27034Orientation.signs 6 0x429692b3b963936442606340))).map Grid.toRows)
private def box27034_12_gram315_run0 : Option (Grid 12) := box27034_12_gram315_run0Rows.map Grid.ofRows
private theorem box27034_12_gram315_run0_eq : (box27034_12_gram313_right.bind (run row27034Orientation.signs 6 0x429692b3b963936442606340)) = box27034_12_gram315_run0 := by decide +kernel

private theorem box27034_12_gram315_run : box27034_12_gram313_right.bind (run row27034Orientation.signs 6 0x429692b3b963936442606340) = box27034_12_gram315_run0 :=
  box27034_12_gram315_run0_eq

def box27034_12_gram315 : Tree 12 := .close 6 0x429692b3b963936442606340
private theorem box27034_12_gram315_checked : box27034_12_gram315.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram313_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram315_run (by decide +kernel)

def box27034_12_gram313 : Tree 12 := .split 6 0x4231b3103210b120b2602160 4 6 (-140339654262072) box27034_12_gram314 box27034_12_gram315
private theorem box27034_12_gram313_checked : box27034_12_gram313.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram312_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram313_run box27034_12_gram313_left_eq box27034_12_gram313_right_eq box27034_12_gram314_checked box27034_12_gram315_checked

private def box27034_12_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram312_right.bind (run row27034Orientation.signs 13 0x92b3b9634231b3103210936421b0b140b1206310b460b2606120))).map Grid.toRows)
private def box27034_12_gram316_run0 : Option (Grid 12) := box27034_12_gram316_run0Rows.map Grid.ofRows
private theorem box27034_12_gram316_run0_eq : (box27034_12_gram312_right.bind (run row27034Orientation.signs 13 0x92b3b9634231b3103210936421b0b140b1206310b460b2606120)) = box27034_12_gram316_run0 := by decide +kernel

private theorem box27034_12_gram316_run : box27034_12_gram312_right.bind (run row27034Orientation.signs 13 0x92b3b9634231b3103210936421b0b140b1206310b460b2606120) = box27034_12_gram316_run0 :=
  box27034_12_gram316_run0_eq

private def box27034_12_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram316_run0 0 0 4 6 (-140246616969444) false).map Grid.toRows)
private def box27034_12_gram316_left : Option (Grid 12) := box27034_12_gram316_leftRows.map Grid.ofRows
private theorem box27034_12_gram316_left_eq : splitChild? row27034Orientation.signs box27034_12_gram316_run0 0 0 4 6 (-140246616969444) false = box27034_12_gram316_left := by decide +kernel

private def box27034_12_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram316_run0 0 0 4 6 (-140246616969444) true).map Grid.toRows)
private def box27034_12_gram316_right : Option (Grid 12) := box27034_12_gram316_rightRows.map Grid.ofRows
private theorem box27034_12_gram316_right_eq : splitChild? row27034Orientation.signs box27034_12_gram316_run0 0 0 4 6 (-140246616969444) true = box27034_12_gram316_right := by decide +kernel

private def box27034_12_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram316_left.bind (run row27034Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27034_12_gram317_run0 : Option (Grid 12) := box27034_12_gram317_run0Rows.map Grid.ofRows
private theorem box27034_12_gram317_run0_eq : (box27034_12_gram316_left.bind (run row27034Orientation.signs 1 0x6041)) = box27034_12_gram317_run0 := by decide +kernel

private theorem box27034_12_gram317_run : box27034_12_gram316_left.bind (run row27034Orientation.signs 1 0x6041) = box27034_12_gram317_run0 :=
  box27034_12_gram317_run0_eq

def box27034_12_gram317 : Tree 12 := .close 1 0x6041
private theorem box27034_12_gram317_checked : box27034_12_gram317.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram316_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram317_run (by decide +kernel)

private def box27034_12_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram316_right.bind (run row27034Orientation.signs 7 0x4296923142312140429693649164))).map Grid.toRows)
private def box27034_12_gram318_run0 : Option (Grid 12) := box27034_12_gram318_run0Rows.map Grid.ofRows
private theorem box27034_12_gram318_run0_eq : (box27034_12_gram316_right.bind (run row27034Orientation.signs 7 0x4296923142312140429693649164)) = box27034_12_gram318_run0 := by decide +kernel

private theorem box27034_12_gram318_run : box27034_12_gram316_right.bind (run row27034Orientation.signs 7 0x4296923142312140429693649164) = box27034_12_gram318_run0 :=
  box27034_12_gram318_run0_eq

def box27034_12_gram318 : Tree 12 := .close 7 0x4296923142312140429693649164
private theorem box27034_12_gram318_checked : box27034_12_gram318.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram316_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram318_run (by decide +kernel)

def box27034_12_gram316 : Tree 12 := .split 13 0x92b3b9634231b3103210936421b0b140b1206310b460b2606120 4 6 (-140246616969444) box27034_12_gram317 box27034_12_gram318
private theorem box27034_12_gram316_checked : box27034_12_gram316.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram312_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram316_run box27034_12_gram316_left_eq box27034_12_gram316_right_eq box27034_12_gram317_checked box27034_12_gram318_checked

def box27034_12_gram312 : Tree 12 := .split 0 0x0 0 6 (185840251373117) box27034_12_gram313 box27034_12_gram316
private theorem box27034_12_gram312_checked : box27034_12_gram312.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram304_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram312_run box27034_12_gram312_left_eq box27034_12_gram312_right_eq box27034_12_gram313_checked box27034_12_gram316_checked

def box27034_12_gram304 : Tree 12 := .split 0 0x0 0 11 (91896260770222) box27034_12_gram305 box27034_12_gram312
private theorem box27034_12_gram304_checked : box27034_12_gram304.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram302_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram304_run box27034_12_gram304_left_eq box27034_12_gram304_right_eq box27034_12_gram305_checked box27034_12_gram312_checked

def box27034_12_gram302 : Tree 12 := .split 3 0x426161406120 4 6 (-163089952817595) box27034_12_gram303 box27034_12_gram304
private theorem box27034_12_gram302_checked : box27034_12_gram302.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram274_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram302_run box27034_12_gram302_left_eq box27034_12_gram302_right_eq box27034_12_gram303_checked box27034_12_gram304_checked

def box27034_12_gram274 : Tree 12 := .split 0 0x0 0 6 (163089952817594) box27034_12_gram275 box27034_12_gram302
private theorem box27034_12_gram274_checked : box27034_12_gram274.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram238_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram274_run box27034_12_gram274_left_eq box27034_12_gram274_right_eq box27034_12_gram275_checked box27034_12_gram302_checked

def box27034_12_gram238 : Tree 12 := .split 2 0xb4966394 0 11 (68557402938539) box27034_12_gram239 box27034_12_gram274
theorem box27034_12_gram238_checked : box27034_12_gram238.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram237_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram238_run box27034_12_gram238_left_eq box27034_12_gram238_right_eq box27034_12_gram239_checked box27034_12_gram274_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
