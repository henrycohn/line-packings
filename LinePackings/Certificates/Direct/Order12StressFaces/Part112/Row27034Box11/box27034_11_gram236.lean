module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box11.Bounds

/-! # Gram checks for row 27034 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_11_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram235_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_11_gram236_run0 : Option (Grid 12) := box27034_11_gram236_run0Rows.map Grid.ofRows
private theorem box27034_11_gram236_run0_eq : (box27034_11_gram235_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_11_gram236_run0 := by decide +kernel

private theorem box27034_11_gram236_run : box27034_11_gram235_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_11_gram236_run0 :=
  box27034_11_gram236_run0_eq

private def box27034_11_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram236_run0 0 0 0 11 (67867550951036) false).map Grid.toRows)
private def box27034_11_gram236_left : Option (Grid 12) := box27034_11_gram236_leftRows.map Grid.ofRows
private theorem box27034_11_gram236_left_eq : splitChild? row27034Orientation.signs box27034_11_gram236_run0 0 0 0 11 (67867550951036) false = box27034_11_gram236_left := by decide +kernel

private def box27034_11_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram236_run0 0 0 0 11 (67867550951036) true).map Grid.toRows)
private def box27034_11_gram236_right : Option (Grid 12) := box27034_11_gram236_rightRows.map Grid.ofRows
private theorem box27034_11_gram236_right_eq : splitChild? row27034Orientation.signs box27034_11_gram236_run0 0 0 0 11 (67867550951036) true = box27034_11_gram236_right := by decide +kernel

private theorem box27034_11_gram237_run : box27034_11_gram236_left.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram236_left :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram236_left

private def box27034_11_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram236_left 0 0 0 6 (162539828117554) false).map Grid.toRows)
private def box27034_11_gram237_left : Option (Grid 12) := box27034_11_gram237_leftRows.map Grid.ofRows
private theorem box27034_11_gram237_left_eq : splitChild? row27034Orientation.signs box27034_11_gram236_left 0 0 0 6 (162539828117554) false = box27034_11_gram237_left := by decide +kernel

private def box27034_11_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram236_left 0 0 0 6 (162539828117554) true).map Grid.toRows)
private def box27034_11_gram237_right : Option (Grid 12) := box27034_11_gram237_rightRows.map Grid.ofRows
private theorem box27034_11_gram237_right_eq : splitChild? row27034Orientation.signs box27034_11_gram236_left 0 0 0 6 (162539828117554) true = box27034_11_gram237_right := by decide +kernel

private def box27034_11_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram237_left.bind (run row27034Orientation.signs 1 0x9062))).map Grid.toRows)
private def box27034_11_gram238_run0 : Option (Grid 12) := box27034_11_gram238_run0Rows.map Grid.ofRows
private theorem box27034_11_gram238_run0_eq : (box27034_11_gram237_left.bind (run row27034Orientation.signs 1 0x9062)) = box27034_11_gram238_run0 := by decide +kernel

private theorem box27034_11_gram238_run : box27034_11_gram237_left.bind (run row27034Orientation.signs 1 0x9062) = box27034_11_gram238_run0 :=
  box27034_11_gram238_run0_eq

private def box27034_11_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram238_run0 0 0 4 6 (-162539828117555) false).map Grid.toRows)
private def box27034_11_gram238_left : Option (Grid 12) := box27034_11_gram238_leftRows.map Grid.ofRows
private theorem box27034_11_gram238_left_eq : splitChild? row27034Orientation.signs box27034_11_gram238_run0 0 0 4 6 (-162539828117555) false = box27034_11_gram238_left := by decide +kernel

private def box27034_11_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram238_run0 0 0 4 6 (-162539828117555) true).map Grid.toRows)
private def box27034_11_gram238_right : Option (Grid 12) := box27034_11_gram238_rightRows.map Grid.ofRows
private theorem box27034_11_gram238_right_eq : splitChild? row27034Orientation.signs box27034_11_gram238_run0 0 0 4 6 (-162539828117555) true = box27034_11_gram238_right := by decide +kernel

private def box27034_11_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram238_left.bind (run row27034Orientation.signs 4 0x9364b49663946340))).map Grid.toRows)
private def box27034_11_gram239_run0 : Option (Grid 12) := box27034_11_gram239_run0Rows.map Grid.ofRows
private theorem box27034_11_gram239_run0_eq : (box27034_11_gram238_left.bind (run row27034Orientation.signs 4 0x9364b49663946340)) = box27034_11_gram239_run0 := by decide +kernel

private theorem box27034_11_gram239_run : box27034_11_gram238_left.bind (run row27034Orientation.signs 4 0x9364b49663946340) = box27034_11_gram239_run0 :=
  box27034_11_gram239_run0_eq

private def box27034_11_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram239_run0 0 0 0 11 (44475290439257) false).map Grid.toRows)
private def box27034_11_gram239_left : Option (Grid 12) := box27034_11_gram239_leftRows.map Grid.ofRows
private theorem box27034_11_gram239_left_eq : splitChild? row27034Orientation.signs box27034_11_gram239_run0 0 0 0 11 (44475290439257) false = box27034_11_gram239_left := by decide +kernel

private def box27034_11_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram239_run0 0 0 0 11 (44475290439257) true).map Grid.toRows)
private def box27034_11_gram239_right : Option (Grid 12) := box27034_11_gram239_rightRows.map Grid.ofRows
private theorem box27034_11_gram239_right_eq : splitChild? row27034Orientation.signs box27034_11_gram239_run0 0 0 0 11 (44475290439257) true = box27034_11_gram239_right := by decide +kernel

private def box27034_11_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram239_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_11_gram240_run0 : Option (Grid 12) := box27034_11_gram240_run0Rows.map Grid.ofRows
private theorem box27034_11_gram240_run0_eq : (box27034_11_gram239_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_11_gram240_run0 := by decide +kernel

private theorem box27034_11_gram240_run : box27034_11_gram239_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_11_gram240_run0 :=
  box27034_11_gram240_run0_eq

private def box27034_11_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram240_run0 0 0 0 6 (139699185165478) false).map Grid.toRows)
private def box27034_11_gram240_left : Option (Grid 12) := box27034_11_gram240_leftRows.map Grid.ofRows
private theorem box27034_11_gram240_left_eq : splitChild? row27034Orientation.signs box27034_11_gram240_run0 0 0 0 6 (139699185165478) false = box27034_11_gram240_left := by decide +kernel

private def box27034_11_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram240_run0 0 0 0 6 (139699185165478) true).map Grid.toRows)
private def box27034_11_gram240_right : Option (Grid 12) := box27034_11_gram240_rightRows.map Grid.ofRows
private theorem box27034_11_gram240_right_eq : splitChild? row27034Orientation.signs box27034_11_gram240_run0 0 0 0 6 (139699185165478) true = box27034_11_gram240_right := by decide +kernel

private def box27034_11_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram240_left.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_11_gram241_run0 : Option (Grid 12) := box27034_11_gram241_run0Rows.map Grid.ofRows
private theorem box27034_11_gram241_run0_eq : (box27034_11_gram240_left.bind (run row27034Orientation.signs 1 0xb260)) = box27034_11_gram241_run0 := by decide +kernel

private theorem box27034_11_gram241_run : box27034_11_gram240_left.bind (run row27034Orientation.signs 1 0xb260) = box27034_11_gram241_run0 :=
  box27034_11_gram241_run0_eq

private def box27034_11_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram241_run0 0 0 4 6 (-185380471069631) false).map Grid.toRows)
private def box27034_11_gram241_left : Option (Grid 12) := box27034_11_gram241_leftRows.map Grid.ofRows
private theorem box27034_11_gram241_left_eq : splitChild? row27034Orientation.signs box27034_11_gram241_run0 0 0 4 6 (-185380471069631) false = box27034_11_gram241_left := by decide +kernel

private def box27034_11_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram241_run0 0 0 4 6 (-185380471069631) true).map Grid.toRows)
private def box27034_11_gram241_right : Option (Grid 12) := box27034_11_gram241_rightRows.map Grid.ofRows
private theorem box27034_11_gram241_right_eq : splitChild? row27034Orientation.signs box27034_11_gram241_run0 0 0 4 6 (-185380471069631) true = box27034_11_gram241_right := by decide +kernel

private def box27034_11_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram241_left.bind (run row27034Orientation.signs 5 0xb094906292b6b964b460))).map Grid.toRows)
private def box27034_11_gram242_run0 : Option (Grid 12) := box27034_11_gram242_run0Rows.map Grid.ofRows
private theorem box27034_11_gram242_run0_eq : (box27034_11_gram241_left.bind (run row27034Orientation.signs 5 0xb094906292b6b964b460)) = box27034_11_gram242_run0 := by decide +kernel

private theorem box27034_11_gram242_run : box27034_11_gram241_left.bind (run row27034Orientation.signs 5 0xb094906292b6b964b460) = box27034_11_gram242_run0 :=
  box27034_11_gram242_run0_eq

def box27034_11_gram242 : Tree 12 := .close 5 0xb094906292b6b964b460
private theorem box27034_11_gram242_checked : box27034_11_gram242.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram241_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram242_run (by decide +kernel)

private def box27034_11_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram241_right.bind (run row27034Orientation.signs 6 0x6240429692b6b96442b0b460))).map Grid.toRows)
private def box27034_11_gram243_run0 : Option (Grid 12) := box27034_11_gram243_run0Rows.map Grid.ofRows
private theorem box27034_11_gram243_run0_eq : (box27034_11_gram241_right.bind (run row27034Orientation.signs 6 0x6240429692b6b96442b0b460)) = box27034_11_gram243_run0 := by decide +kernel

private theorem box27034_11_gram243_run : box27034_11_gram241_right.bind (run row27034Orientation.signs 6 0x6240429692b6b96442b0b460) = box27034_11_gram243_run0 :=
  box27034_11_gram243_run0_eq

def box27034_11_gram243 : Tree 12 := .close 6 0x6240429692b6b96442b0b460
private theorem box27034_11_gram243_checked : box27034_11_gram243.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram241_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram243_run (by decide +kernel)

def box27034_11_gram241 : Tree 12 := .split 1 0xb260 4 6 (-185380471069631) box27034_11_gram242 box27034_11_gram243
private theorem box27034_11_gram241_checked : box27034_11_gram241.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram240_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram241_run box27034_11_gram241_left_eq box27034_11_gram241_right_eq box27034_11_gram242_checked box27034_11_gram243_checked

private def box27034_11_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram240_right.bind (run row27034Orientation.signs 10 0xb940906292b0906292b690b4b9649063b460b260))).map Grid.toRows)
private def box27034_11_gram244_run0 : Option (Grid 12) := box27034_11_gram244_run0Rows.map Grid.ofRows
private theorem box27034_11_gram244_run0_eq : (box27034_11_gram240_right.bind (run row27034Orientation.signs 10 0xb940906292b0906292b690b4b9649063b460b260)) = box27034_11_gram244_run0 := by decide +kernel

private theorem box27034_11_gram244_run : box27034_11_gram240_right.bind (run row27034Orientation.signs 10 0xb940906292b0906292b690b4b9649063b460b260) = box27034_11_gram244_run0 :=
  box27034_11_gram244_run0_eq

def box27034_11_gram244 : Tree 12 := .close 10 0xb940906292b0906292b690b4b9649063b460b260
private theorem box27034_11_gram244_checked : box27034_11_gram244.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram240_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram244_run (by decide +kernel)

def box27034_11_gram240 : Tree 12 := .split 1 0xb410 0 6 (139699185165478) box27034_11_gram241 box27034_11_gram244
private theorem box27034_11_gram240_checked : box27034_11_gram240.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram239_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram240_run box27034_11_gram240_left_eq box27034_11_gram240_right_eq box27034_11_gram241_checked box27034_11_gram244_checked

private def box27034_11_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram239_right.bind (run row27034Orientation.signs 3 0xb310b140b410))).map Grid.toRows)
private def box27034_11_gram245_run0 : Option (Grid 12) := box27034_11_gram245_run0Rows.map Grid.ofRows
private theorem box27034_11_gram245_run0_eq : (box27034_11_gram239_right.bind (run row27034Orientation.signs 3 0xb310b140b410)) = box27034_11_gram245_run0 := by decide +kernel

private theorem box27034_11_gram245_run : box27034_11_gram239_right.bind (run row27034Orientation.signs 3 0xb310b140b410) = box27034_11_gram245_run0 :=
  box27034_11_gram245_run0_eq

private def box27034_11_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram245_run0 0 0 0 6 (139699185165478) false).map Grid.toRows)
private def box27034_11_gram245_left : Option (Grid 12) := box27034_11_gram245_leftRows.map Grid.ofRows
private theorem box27034_11_gram245_left_eq : splitChild? row27034Orientation.signs box27034_11_gram245_run0 0 0 0 6 (139699185165478) false = box27034_11_gram245_left := by decide +kernel

private def box27034_11_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram245_run0 0 0 0 6 (139699185165478) true).map Grid.toRows)
private def box27034_11_gram245_right : Option (Grid 12) := box27034_11_gram245_rightRows.map Grid.ofRows
private theorem box27034_11_gram245_right_eq : splitChild? row27034Orientation.signs box27034_11_gram245_run0 0 0 0 6 (139699185165478) true = box27034_11_gram245_right := by decide +kernel

private def box27034_11_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram245_left.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_11_gram246_run0 : Option (Grid 12) := box27034_11_gram246_run0Rows.map Grid.ofRows
private theorem box27034_11_gram246_run0_eq : (box27034_11_gram245_left.bind (run row27034Orientation.signs 1 0xb260)) = box27034_11_gram246_run0 := by decide +kernel

private theorem box27034_11_gram246_run : box27034_11_gram245_left.bind (run row27034Orientation.signs 1 0xb260) = box27034_11_gram246_run0 :=
  box27034_11_gram246_run0_eq

private def box27034_11_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram246_run0 0 0 4 6 (-185380471069631) false).map Grid.toRows)
private def box27034_11_gram246_left : Option (Grid 12) := box27034_11_gram246_leftRows.map Grid.ofRows
private theorem box27034_11_gram246_left_eq : splitChild? row27034Orientation.signs box27034_11_gram246_run0 0 0 4 6 (-185380471069631) false = box27034_11_gram246_left := by decide +kernel

private def box27034_11_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram246_run0 0 0 4 6 (-185380471069631) true).map Grid.toRows)
private def box27034_11_gram246_right : Option (Grid 12) := box27034_11_gram246_rightRows.map Grid.ofRows
private theorem box27034_11_gram246_right_eq : splitChild? row27034Orientation.signs box27034_11_gram246_run0 0 0 4 6 (-185380471069631) true = box27034_11_gram246_right := by decide +kernel

private def box27034_11_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram246_left.bind (run row27034Orientation.signs 13 0x3194916292b090b4b9639063906221b0b140b496639463406140))).map Grid.toRows)
private def box27034_11_gram247_run0 : Option (Grid 12) := box27034_11_gram247_run0Rows.map Grid.ofRows
private theorem box27034_11_gram247_run0_eq : (box27034_11_gram246_left.bind (run row27034Orientation.signs 13 0x3194916292b090b4b9639063906221b0b140b496639463406140)) = box27034_11_gram247_run0 := by decide +kernel

private theorem box27034_11_gram247_run : box27034_11_gram246_left.bind (run row27034Orientation.signs 13 0x3194916292b090b4b9639063906221b0b140b496639463406140) = box27034_11_gram247_run0 :=
  box27034_11_gram247_run0_eq

def box27034_11_gram247 : Tree 12 := .close 13 0x3194916292b090b4b9639063906221b0b140b496639463406140
private theorem box27034_11_gram247_checked : box27034_11_gram247.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram246_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram247_run (by decide +kernel)

private def box27034_11_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram246_right.bind (run row27034Orientation.signs 9 0x9064906292b0b96090b4b9649063b4606340))).map Grid.toRows)
private def box27034_11_gram248_run0 : Option (Grid 12) := box27034_11_gram248_run0Rows.map Grid.ofRows
private theorem box27034_11_gram248_run0_eq : (box27034_11_gram246_right.bind (run row27034Orientation.signs 9 0x9064906292b0b96090b4b9649063b4606340)) = box27034_11_gram248_run0 := by decide +kernel

private theorem box27034_11_gram248_run : box27034_11_gram246_right.bind (run row27034Orientation.signs 9 0x9064906292b0b96090b4b9649063b4606340) = box27034_11_gram248_run0 :=
  box27034_11_gram248_run0_eq

def box27034_11_gram248 : Tree 12 := .close 9 0x9064906292b0b96090b4b9649063b4606340
private theorem box27034_11_gram248_checked : box27034_11_gram248.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram246_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram248_run (by decide +kernel)

def box27034_11_gram246 : Tree 12 := .split 1 0xb260 4 6 (-185380471069631) box27034_11_gram247 box27034_11_gram248
private theorem box27034_11_gram246_checked : box27034_11_gram246.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram245_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram246_run box27034_11_gram246_left_eq box27034_11_gram246_right_eq box27034_11_gram247_checked box27034_11_gram248_checked

private def box27034_11_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram245_right.bind (run row27034Orientation.signs 24 0x32403210429692b43241423121b0b140b420429692b0321090b6b963906221b0631092b69364b963b260634061406120))).map Grid.toRows)
private def box27034_11_gram249_run0 : Option (Grid 12) := box27034_11_gram249_run0Rows.map Grid.ofRows
private theorem box27034_11_gram249_run0_eq : (box27034_11_gram245_right.bind (run row27034Orientation.signs 24 0x32403210429692b43241423121b0b140b420429692b0321090b6b963906221b0631092b69364b963b260634061406120)) = box27034_11_gram249_run0 := by decide +kernel

private theorem box27034_11_gram249_run : box27034_11_gram245_right.bind (run row27034Orientation.signs 24 0x32403210429692b43241423121b0b140b420429692b0321090b6b963906221b0631092b69364b963b260634061406120) = box27034_11_gram249_run0 :=
  box27034_11_gram249_run0_eq

def box27034_11_gram249 : Tree 12 := .close 24 0x32403210429692b43241423121b0b140b420429692b0321090b6b963906221b0631092b69364b963b260634061406120
private theorem box27034_11_gram249_checked : box27034_11_gram249.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram245_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram249_run (by decide +kernel)

def box27034_11_gram245 : Tree 12 := .split 3 0xb310b140b410 0 6 (139699185165478) box27034_11_gram246 box27034_11_gram249
private theorem box27034_11_gram245_checked : box27034_11_gram245.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram239_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram245_run box27034_11_gram245_left_eq box27034_11_gram245_right_eq box27034_11_gram246_checked box27034_11_gram249_checked

def box27034_11_gram239 : Tree 12 := .split 4 0x9364b49663946340 0 11 (44475290439257) box27034_11_gram240 box27034_11_gram245
private theorem box27034_11_gram239_checked : box27034_11_gram239.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram238_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram239_run box27034_11_gram239_left_eq box27034_11_gram239_right_eq box27034_11_gram240_checked box27034_11_gram245_checked

private theorem box27034_11_gram250_run : box27034_11_gram238_right.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram238_right :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram238_right

private def box27034_11_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram238_right 0 0 0 11 (44475290439257) false).map Grid.toRows)
private def box27034_11_gram250_left : Option (Grid 12) := box27034_11_gram250_leftRows.map Grid.ofRows
private theorem box27034_11_gram250_left_eq : splitChild? row27034Orientation.signs box27034_11_gram238_right 0 0 0 11 (44475290439257) false = box27034_11_gram250_left := by decide +kernel

private def box27034_11_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram238_right 0 0 0 11 (44475290439257) true).map Grid.toRows)
private def box27034_11_gram250_right : Option (Grid 12) := box27034_11_gram250_rightRows.map Grid.ofRows
private theorem box27034_11_gram250_right_eq : splitChild? row27034Orientation.signs box27034_11_gram238_right 0 0 0 11 (44475290439257) true = box27034_11_gram250_right := by decide +kernel

private def box27034_11_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram250_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_11_gram251_run0 : Option (Grid 12) := box27034_11_gram251_run0Rows.map Grid.ofRows
private theorem box27034_11_gram251_run0_eq : (box27034_11_gram250_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_11_gram251_run0 := by decide +kernel

private theorem box27034_11_gram251_run : box27034_11_gram250_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_11_gram251_run0 :=
  box27034_11_gram251_run0_eq

private def box27034_11_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram251_run0 0 0 0 6 (139699185165478) false).map Grid.toRows)
private def box27034_11_gram251_left : Option (Grid 12) := box27034_11_gram251_leftRows.map Grid.ofRows
private theorem box27034_11_gram251_left_eq : splitChild? row27034Orientation.signs box27034_11_gram251_run0 0 0 0 6 (139699185165478) false = box27034_11_gram251_left := by decide +kernel

private def box27034_11_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram251_run0 0 0 0 6 (139699185165478) true).map Grid.toRows)
private def box27034_11_gram251_right : Option (Grid 12) := box27034_11_gram251_rightRows.map Grid.ofRows
private theorem box27034_11_gram251_right_eq : splitChild? row27034Orientation.signs box27034_11_gram251_run0 0 0 0 6 (139699185165478) true = box27034_11_gram251_right := by decide +kernel

private def box27034_11_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram251_left.bind (run row27034Orientation.signs 16 0x62406420429692b3b96393646340631061b0b3403240b14042b0b460b2606140))).map Grid.toRows)
private def box27034_11_gram252_run0 : Option (Grid 12) := box27034_11_gram252_run0Rows.map Grid.ofRows
private theorem box27034_11_gram252_run0_eq : (box27034_11_gram251_left.bind (run row27034Orientation.signs 16 0x62406420429692b3b96393646340631061b0b3403240b14042b0b460b2606140)) = box27034_11_gram252_run0 := by decide +kernel

private theorem box27034_11_gram252_run : box27034_11_gram251_left.bind (run row27034Orientation.signs 16 0x62406420429692b3b96393646340631061b0b3403240b14042b0b460b2606140) = box27034_11_gram252_run0 :=
  box27034_11_gram252_run0_eq

def box27034_11_gram252 : Tree 12 := .close 16 0x62406420429692b3b96393646340631061b0b3403240b14042b0b460b2606140
private theorem box27034_11_gram252_checked : box27034_11_gram252.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram251_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram252_run (by decide +kernel)

private def box27034_11_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram251_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_11_gram253_run0 : Option (Grid 12) := box27034_11_gram253_run0Rows.map Grid.ofRows
private theorem box27034_11_gram253_run0_eq : (box27034_11_gram251_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_11_gram253_run0 := by decide +kernel

private theorem box27034_11_gram253_run : box27034_11_gram251_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_11_gram253_run0 :=
  box27034_11_gram253_run0_eq

private def box27034_11_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram253_run0 0 0 4 6 (-139699185165479) false).map Grid.toRows)
private def box27034_11_gram253_left : Option (Grid 12) := box27034_11_gram253_leftRows.map Grid.ofRows
private theorem box27034_11_gram253_left_eq : splitChild? row27034Orientation.signs box27034_11_gram253_run0 0 0 4 6 (-139699185165479) false = box27034_11_gram253_left := by decide +kernel

private def box27034_11_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram253_run0 0 0 4 6 (-139699185165479) true).map Grid.toRows)
private def box27034_11_gram253_right : Option (Grid 12) := box27034_11_gram253_rightRows.map Grid.ofRows
private theorem box27034_11_gram253_right_eq : splitChild? row27034Orientation.signs box27034_11_gram253_run0 0 0 4 6 (-139699185165479) true = box27034_11_gram253_right := by decide +kernel

private def box27034_11_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram253_left.bind (run row27034Orientation.signs 7 0x429692b092b690b6b96442b0b460))).map Grid.toRows)
private def box27034_11_gram254_run0 : Option (Grid 12) := box27034_11_gram254_run0Rows.map Grid.ofRows
private theorem box27034_11_gram254_run0_eq : (box27034_11_gram253_left.bind (run row27034Orientation.signs 7 0x429692b092b690b6b96442b0b460)) = box27034_11_gram254_run0 := by decide +kernel

private theorem box27034_11_gram254_run : box27034_11_gram253_left.bind (run row27034Orientation.signs 7 0x429692b092b690b6b96442b0b460) = box27034_11_gram254_run0 :=
  box27034_11_gram254_run0_eq

def box27034_11_gram254 : Tree 12 := .close 7 0x429692b092b690b6b96442b0b460
private theorem box27034_11_gram254_checked : box27034_11_gram254.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram253_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram254_run (by decide +kernel)

private def box27034_11_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram253_right.bind (run row27034Orientation.signs 7 0x9064906292b690b4b9649064b460))).map Grid.toRows)
private def box27034_11_gram255_run0 : Option (Grid 12) := box27034_11_gram255_run0Rows.map Grid.ofRows
private theorem box27034_11_gram255_run0_eq : (box27034_11_gram253_right.bind (run row27034Orientation.signs 7 0x9064906292b690b4b9649064b460)) = box27034_11_gram255_run0 := by decide +kernel

private theorem box27034_11_gram255_run : box27034_11_gram253_right.bind (run row27034Orientation.signs 7 0x9064906292b690b4b9649064b460) = box27034_11_gram255_run0 :=
  box27034_11_gram255_run0_eq

def box27034_11_gram255 : Tree 12 := .close 7 0x9064906292b690b4b9649064b460
private theorem box27034_11_gram255_checked : box27034_11_gram255.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram253_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram255_run (by decide +kernel)

def box27034_11_gram253 : Tree 12 := .split 1 0xb260 4 6 (-139699185165479) box27034_11_gram254 box27034_11_gram255
private theorem box27034_11_gram253_checked : box27034_11_gram253.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram251_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram253_run box27034_11_gram253_left_eq box27034_11_gram253_right_eq box27034_11_gram254_checked box27034_11_gram255_checked

def box27034_11_gram251 : Tree 12 := .split 1 0xb410 0 6 (139699185165478) box27034_11_gram252 box27034_11_gram253
private theorem box27034_11_gram251_checked : box27034_11_gram251.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram250_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram251_run box27034_11_gram251_left_eq box27034_11_gram251_right_eq box27034_11_gram252_checked box27034_11_gram253_checked

private def box27034_11_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram250_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_11_gram256_run0 : Option (Grid 12) := box27034_11_gram256_run0Rows.map Grid.ofRows
private theorem box27034_11_gram256_run0_eq : (box27034_11_gram250_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_11_gram256_run0 := by decide +kernel

private theorem box27034_11_gram256_run : box27034_11_gram250_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_11_gram256_run0 :=
  box27034_11_gram256_run0_eq

private def box27034_11_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram256_run0 0 0 0 6 (139699185165478) false).map Grid.toRows)
private def box27034_11_gram256_left : Option (Grid 12) := box27034_11_gram256_leftRows.map Grid.ofRows
private theorem box27034_11_gram256_left_eq : splitChild? row27034Orientation.signs box27034_11_gram256_run0 0 0 0 6 (139699185165478) false = box27034_11_gram256_left := by decide +kernel

private def box27034_11_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram256_run0 0 0 0 6 (139699185165478) true).map Grid.toRows)
private def box27034_11_gram256_right : Option (Grid 12) := box27034_11_gram256_rightRows.map Grid.ofRows
private theorem box27034_11_gram256_right_eq : splitChild? row27034Orientation.signs box27034_11_gram256_run0 0 0 0 6 (139699185165478) true = box27034_11_gram256_right := by decide +kernel

private def box27034_11_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram256_left.bind (run row27034Orientation.signs 14 0x429692b3b96393646340631061b0b3403240b14042b0b460b2606140))).map Grid.toRows)
private def box27034_11_gram257_run0 : Option (Grid 12) := box27034_11_gram257_run0Rows.map Grid.ofRows
private theorem box27034_11_gram257_run0_eq : (box27034_11_gram256_left.bind (run row27034Orientation.signs 14 0x429692b3b96393646340631061b0b3403240b14042b0b460b2606140)) = box27034_11_gram257_run0 := by decide +kernel

private theorem box27034_11_gram257_run : box27034_11_gram256_left.bind (run row27034Orientation.signs 14 0x429692b3b96393646340631061b0b3403240b14042b0b460b2606140) = box27034_11_gram257_run0 :=
  box27034_11_gram257_run0_eq

def box27034_11_gram257 : Tree 12 := .close 14 0x429692b3b96393646340631061b0b3403240b14042b0b460b2606140
private theorem box27034_11_gram257_checked : box27034_11_gram257.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram256_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram257_run (by decide +kernel)

private def box27034_11_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram256_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_11_gram258_run0 : Option (Grid 12) := box27034_11_gram258_run0Rows.map Grid.ofRows
private theorem box27034_11_gram258_run0_eq : (box27034_11_gram256_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_11_gram258_run0 := by decide +kernel

private theorem box27034_11_gram258_run : box27034_11_gram256_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_11_gram258_run0 :=
  box27034_11_gram258_run0_eq

private def box27034_11_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram258_run0 0 0 4 6 (-139699185165479) false).map Grid.toRows)
private def box27034_11_gram258_left : Option (Grid 12) := box27034_11_gram258_leftRows.map Grid.ofRows
private theorem box27034_11_gram258_left_eq : splitChild? row27034Orientation.signs box27034_11_gram258_run0 0 0 4 6 (-139699185165479) false = box27034_11_gram258_left := by decide +kernel

private def box27034_11_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram258_run0 0 0 4 6 (-139699185165479) true).map Grid.toRows)
private def box27034_11_gram258_right : Option (Grid 12) := box27034_11_gram258_rightRows.map Grid.ofRows
private theorem box27034_11_gram258_right_eq : splitChild? row27034Orientation.signs box27034_11_gram258_run0 0 0 4 6 (-139699185165479) true = box27034_11_gram258_right := by decide +kernel

private def box27034_11_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram258_left.bind (run row27034Orientation.signs 6 0x6420429692b6b96442b0b460))).map Grid.toRows)
private def box27034_11_gram259_run0 : Option (Grid 12) := box27034_11_gram259_run0Rows.map Grid.ofRows
private theorem box27034_11_gram259_run0_eq : (box27034_11_gram258_left.bind (run row27034Orientation.signs 6 0x6420429692b6b96442b0b460)) = box27034_11_gram259_run0 := by decide +kernel

private theorem box27034_11_gram259_run : box27034_11_gram258_left.bind (run row27034Orientation.signs 6 0x6420429692b6b96442b0b460) = box27034_11_gram259_run0 :=
  box27034_11_gram259_run0_eq

def box27034_11_gram259 : Tree 12 := .close 6 0x6420429692b6b96442b0b460
private theorem box27034_11_gram259_checked : box27034_11_gram259.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram258_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram259_run (by decide +kernel)

private def box27034_11_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram258_right.bind (run row27034Orientation.signs 7 0xb0949064906292b690b6b964b460))).map Grid.toRows)
private def box27034_11_gram260_run0 : Option (Grid 12) := box27034_11_gram260_run0Rows.map Grid.ofRows
private theorem box27034_11_gram260_run0_eq : (box27034_11_gram258_right.bind (run row27034Orientation.signs 7 0xb0949064906292b690b6b964b460)) = box27034_11_gram260_run0 := by decide +kernel

private theorem box27034_11_gram260_run : box27034_11_gram258_right.bind (run row27034Orientation.signs 7 0xb0949064906292b690b6b964b460) = box27034_11_gram260_run0 :=
  box27034_11_gram260_run0_eq

def box27034_11_gram260 : Tree 12 := .close 7 0xb0949064906292b690b6b964b460
private theorem box27034_11_gram260_checked : box27034_11_gram260.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram258_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram260_run (by decide +kernel)

def box27034_11_gram258 : Tree 12 := .split 1 0xb260 4 6 (-139699185165479) box27034_11_gram259 box27034_11_gram260
private theorem box27034_11_gram258_checked : box27034_11_gram258.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram256_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram258_run box27034_11_gram258_left_eq box27034_11_gram258_right_eq box27034_11_gram259_checked box27034_11_gram260_checked

def box27034_11_gram256 : Tree 12 := .split 1 0xb410 0 6 (139699185165478) box27034_11_gram257 box27034_11_gram258
private theorem box27034_11_gram256_checked : box27034_11_gram256.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram250_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram256_run box27034_11_gram256_left_eq box27034_11_gram256_right_eq box27034_11_gram257_checked box27034_11_gram258_checked

def box27034_11_gram250 : Tree 12 := .split 0 0x0 0 11 (44475290439257) box27034_11_gram251 box27034_11_gram256
private theorem box27034_11_gram250_checked : box27034_11_gram250.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram238_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram250_run box27034_11_gram250_left_eq box27034_11_gram250_right_eq box27034_11_gram251_checked box27034_11_gram256_checked

def box27034_11_gram238 : Tree 12 := .split 1 0x9062 4 6 (-162539828117555) box27034_11_gram239 box27034_11_gram250
private theorem box27034_11_gram238_checked : box27034_11_gram238.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram237_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram238_run box27034_11_gram238_left_eq box27034_11_gram238_right_eq box27034_11_gram239_checked box27034_11_gram250_checked

private def box27034_11_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram237_right.bind (run row27034Orientation.signs 7 0xb140b4104261b460216061406120))).map Grid.toRows)
private def box27034_11_gram261_run0 : Option (Grid 12) := box27034_11_gram261_run0Rows.map Grid.ofRows
private theorem box27034_11_gram261_run0_eq : (box27034_11_gram237_right.bind (run row27034Orientation.signs 7 0xb140b4104261b460216061406120)) = box27034_11_gram261_run0 := by decide +kernel

private theorem box27034_11_gram261_run : box27034_11_gram237_right.bind (run row27034Orientation.signs 7 0xb140b4104261b460216061406120) = box27034_11_gram261_run0 :=
  box27034_11_gram261_run0_eq

private def box27034_11_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram261_run0 0 0 4 6 (-162539828117555) false).map Grid.toRows)
private def box27034_11_gram261_left : Option (Grid 12) := box27034_11_gram261_leftRows.map Grid.ofRows
private theorem box27034_11_gram261_left_eq : splitChild? row27034Orientation.signs box27034_11_gram261_run0 0 0 4 6 (-162539828117555) false = box27034_11_gram261_left := by decide +kernel

private def box27034_11_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram261_run0 0 0 4 6 (-162539828117555) true).map Grid.toRows)
private def box27034_11_gram261_right : Option (Grid 12) := box27034_11_gram261_rightRows.map Grid.ofRows
private theorem box27034_11_gram261_right_eq : splitChild? row27034Orientation.signs box27034_11_gram261_run0 0 0 4 6 (-162539828117555) true = box27034_11_gram261_right := by decide +kernel

private def box27034_11_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram261_left.bind (run row27034Orientation.signs 32 0x9642926142616431923132606340614021404230429632969364916492b1b26142616431603121b0b26032606340b14061406394b964916460b2b062b2616431b460216063406140))).map Grid.toRows)
private def box27034_11_gram262_run0 : Option (Grid 12) := box27034_11_gram262_run0Rows.map Grid.ofRows
private theorem box27034_11_gram262_run0_eq : (box27034_11_gram261_left.bind (run row27034Orientation.signs 32 0x9642926142616431923132606340614021404230429632969364916492b1b26142616431603121b0b26032606340b14061406394b964916460b2b062b2616431b460216063406140)) = box27034_11_gram262_run0 := by decide +kernel

private def box27034_11_gram262_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram262_run0.bind (run row27034Orientation.signs 4 0x9642926142616431))).map Grid.toRows)
private def box27034_11_gram262_run32 : Option (Grid 12) := box27034_11_gram262_run32Rows.map Grid.ofRows
private theorem box27034_11_gram262_run32_eq : (box27034_11_gram262_run0.bind (run row27034Orientation.signs 4 0x9642926142616431)) = box27034_11_gram262_run32 := by decide +kernel

private theorem box27034_11_gram262_run : box27034_11_gram261_left.bind (run row27034Orientation.signs 36 0x9642926142616431923132606340614021404230429632969364916492b1b26142616431603121b0b26032606340b14061406394b964916460b2b062b2616431b460216063406140) = box27034_11_gram262_run32 :=
  run_from_eq row27034Orientation.signs 32 4 0x9642926142616431923132606340614021404230429632969364916492b1b26142616431603121b0b26032606340b14061406394b964916460b2b062b2616431b460216063406140 box27034_11_gram262_run0_eq (box27034_11_gram262_run32_eq)

def box27034_11_gram262 : Tree 12 := .close 36 0x9642926142616431923132606340614021404230429632969364916492b1b26142616431603121b0b26032606340b14061406394b964916460b2b062b2616431b460216063406140
private theorem box27034_11_gram262_checked : box27034_11_gram262.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram261_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram262_run (by decide +kernel)

private theorem box27034_11_gram263_run : box27034_11_gram261_right.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram261_right :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram261_right

private def box27034_11_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram261_right 0 0 0 6 (185380471069630) false).map Grid.toRows)
private def box27034_11_gram263_left : Option (Grid 12) := box27034_11_gram263_leftRows.map Grid.ofRows
private theorem box27034_11_gram263_left_eq : splitChild? row27034Orientation.signs box27034_11_gram261_right 0 0 0 6 (185380471069630) false = box27034_11_gram263_left := by decide +kernel

private def box27034_11_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram261_right 0 0 0 6 (185380471069630) true).map Grid.toRows)
private def box27034_11_gram263_right : Option (Grid 12) := box27034_11_gram263_rightRows.map Grid.ofRows
private theorem box27034_11_gram263_right_eq : splitChild? row27034Orientation.signs box27034_11_gram261_right 0 0 0 6 (185380471069630) true = box27034_11_gram263_right := by decide +kernel

private def box27034_11_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram263_left.bind (run row27034Orientation.signs 4 0x42b0b260b062b260))).map Grid.toRows)
private def box27034_11_gram264_run0 : Option (Grid 12) := box27034_11_gram264_run0Rows.map Grid.ofRows
private theorem box27034_11_gram264_run0_eq : (box27034_11_gram263_left.bind (run row27034Orientation.signs 4 0x42b0b260b062b260)) = box27034_11_gram264_run0 := by decide +kernel

private theorem box27034_11_gram264_run : box27034_11_gram263_left.bind (run row27034Orientation.signs 4 0x42b0b260b062b260) = box27034_11_gram264_run0 :=
  box27034_11_gram264_run0_eq

private def box27034_11_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram264_run0 0 0 4 6 (-139699185165479) false).map Grid.toRows)
private def box27034_11_gram264_left : Option (Grid 12) := box27034_11_gram264_leftRows.map Grid.ofRows
private theorem box27034_11_gram264_left_eq : splitChild? row27034Orientation.signs box27034_11_gram264_run0 0 0 4 6 (-139699185165479) false = box27034_11_gram264_left := by decide +kernel

private def box27034_11_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram264_run0 0 0 4 6 (-139699185165479) true).map Grid.toRows)
private def box27034_11_gram264_right : Option (Grid 12) := box27034_11_gram264_rightRows.map Grid.ofRows
private theorem box27034_11_gram264_right_eq : splitChild? row27034Orientation.signs box27034_11_gram264_run0 0 0 4 6 (-139699185165479) true = box27034_11_gram264_right := by decide +kernel

private def box27034_11_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram264_left.bind (run row27034Orientation.signs 20 0x423032104296329692b4b2614231b1402140b42042969364321092b66394b964b460216063406140))).map Grid.toRows)
private def box27034_11_gram265_run0 : Option (Grid 12) := box27034_11_gram265_run0Rows.map Grid.ofRows
private theorem box27034_11_gram265_run0_eq : (box27034_11_gram264_left.bind (run row27034Orientation.signs 20 0x423032104296329692b4b2614231b1402140b42042969364321092b66394b964b460216063406140)) = box27034_11_gram265_run0 := by decide +kernel

private theorem box27034_11_gram265_run : box27034_11_gram264_left.bind (run row27034Orientation.signs 20 0x423032104296329692b4b2614231b1402140b42042969364321092b66394b964b460216063406140) = box27034_11_gram265_run0 :=
  box27034_11_gram265_run0_eq

def box27034_11_gram265 : Tree 12 := .close 20 0x423032104296329692b4b2614231b1402140b42042969364321092b66394b964b460216063406140
private theorem box27034_11_gram265_checked : box27034_11_gram265.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram264_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram265_run (by decide +kernel)

private def box27034_11_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram264_right.bind (run row27034Orientation.signs 9 0x642042969231914332109364216063406140))).map Grid.toRows)
private def box27034_11_gram266_run0 : Option (Grid 12) := box27034_11_gram266_run0Rows.map Grid.ofRows
private theorem box27034_11_gram266_run0_eq : (box27034_11_gram264_right.bind (run row27034Orientation.signs 9 0x642042969231914332109364216063406140)) = box27034_11_gram266_run0 := by decide +kernel

private theorem box27034_11_gram266_run : box27034_11_gram264_right.bind (run row27034Orientation.signs 9 0x642042969231914332109364216063406140) = box27034_11_gram266_run0 :=
  box27034_11_gram266_run0_eq

def box27034_11_gram266 : Tree 12 := .close 9 0x642042969231914332109364216063406140
private theorem box27034_11_gram266_checked : box27034_11_gram266.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram264_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram266_run (by decide +kernel)

def box27034_11_gram264 : Tree 12 := .split 4 0x42b0b260b062b260 4 6 (-139699185165479) box27034_11_gram265 box27034_11_gram266
private theorem box27034_11_gram264_checked : box27034_11_gram264.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram263_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram264_run box27034_11_gram264_left_eq box27034_11_gram264_right_eq box27034_11_gram265_checked box27034_11_gram266_checked

private def box27034_11_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram263_right.bind (run row27034Orientation.signs 25 0x649393623261923121b0b260631032109364916460b221b0b260b14061406410631060b2b062b261b460b160216061406120))).map Grid.toRows)
private def box27034_11_gram267_run0 : Option (Grid 12) := box27034_11_gram267_run0Rows.map Grid.ofRows
private theorem box27034_11_gram267_run0_eq : (box27034_11_gram263_right.bind (run row27034Orientation.signs 25 0x649393623261923121b0b260631032109364916460b221b0b260b14061406410631060b2b062b261b460b160216061406120)) = box27034_11_gram267_run0 := by decide +kernel

private theorem box27034_11_gram267_run : box27034_11_gram263_right.bind (run row27034Orientation.signs 25 0x649393623261923121b0b260631032109364916460b221b0b260b14061406410631060b2b062b261b460b160216061406120) = box27034_11_gram267_run0 :=
  box27034_11_gram267_run0_eq

def box27034_11_gram267 : Tree 12 := .close 25 0x649393623261923121b0b260631032109364916460b221b0b260b14061406410631060b2b062b261b460b160216061406120
private theorem box27034_11_gram267_checked : box27034_11_gram267.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram263_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram267_run (by decide +kernel)

def box27034_11_gram263 : Tree 12 := .split 0 0x0 0 6 (185380471069630) box27034_11_gram264 box27034_11_gram267
private theorem box27034_11_gram263_checked : box27034_11_gram263.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram261_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram263_run box27034_11_gram263_left_eq box27034_11_gram263_right_eq box27034_11_gram264_checked box27034_11_gram267_checked

def box27034_11_gram261 : Tree 12 := .split 7 0xb140b4104261b460216061406120 4 6 (-162539828117555) box27034_11_gram262 box27034_11_gram263
private theorem box27034_11_gram261_checked : box27034_11_gram261.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram237_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram261_run box27034_11_gram261_left_eq box27034_11_gram261_right_eq box27034_11_gram262_checked box27034_11_gram263_checked

def box27034_11_gram237 : Tree 12 := .split 0 0x0 0 6 (162539828117554) box27034_11_gram238 box27034_11_gram261
private theorem box27034_11_gram237_checked : box27034_11_gram237.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram236_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram237_run box27034_11_gram237_left_eq box27034_11_gram237_right_eq box27034_11_gram238_checked box27034_11_gram261_checked

private theorem box27034_11_gram268_run : box27034_11_gram236_right.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram236_right :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram236_right

private def box27034_11_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram236_right 0 0 0 6 (162539828117554) false).map Grid.toRows)
private def box27034_11_gram268_left : Option (Grid 12) := box27034_11_gram268_leftRows.map Grid.ofRows
private theorem box27034_11_gram268_left_eq : splitChild? row27034Orientation.signs box27034_11_gram236_right 0 0 0 6 (162539828117554) false = box27034_11_gram268_left := by decide +kernel

private def box27034_11_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram236_right 0 0 0 6 (162539828117554) true).map Grid.toRows)
private def box27034_11_gram268_right : Option (Grid 12) := box27034_11_gram268_rightRows.map Grid.ofRows
private theorem box27034_11_gram268_right_eq : splitChild? row27034Orientation.signs box27034_11_gram236_right 0 0 0 6 (162539828117554) true = box27034_11_gram268_right := by decide +kernel

private theorem box27034_11_gram269_run : box27034_11_gram268_left.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram268_left :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram268_left

private def box27034_11_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram268_left 0 0 4 6 (-162539828117555) false).map Grid.toRows)
private def box27034_11_gram269_left : Option (Grid 12) := box27034_11_gram269_leftRows.map Grid.ofRows
private theorem box27034_11_gram269_left_eq : splitChild? row27034Orientation.signs box27034_11_gram268_left 0 0 4 6 (-162539828117555) false = box27034_11_gram269_left := by decide +kernel

private def box27034_11_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram268_left 0 0 4 6 (-162539828117555) true).map Grid.toRows)
private def box27034_11_gram269_right : Option (Grid 12) := box27034_11_gram269_rightRows.map Grid.ofRows
private theorem box27034_11_gram269_right_eq : splitChild? row27034Orientation.signs box27034_11_gram268_left 0 0 4 6 (-162539828117555) true = box27034_11_gram269_right := by decide +kernel

private def box27034_11_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram269_left.bind (run row27034Orientation.signs 3 0xb49663944260))).map Grid.toRows)
private def box27034_11_gram270_run0 : Option (Grid 12) := box27034_11_gram270_run0Rows.map Grid.ofRows
private theorem box27034_11_gram270_run0_eq : (box27034_11_gram269_left.bind (run row27034Orientation.signs 3 0xb49663944260)) = box27034_11_gram270_run0 := by decide +kernel

private theorem box27034_11_gram270_run : box27034_11_gram269_left.bind (run row27034Orientation.signs 3 0xb49663944260) = box27034_11_gram270_run0 :=
  box27034_11_gram270_run0_eq

private def box27034_11_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram270_run0 0 0 0 11 (91259811462814) false).map Grid.toRows)
private def box27034_11_gram270_left : Option (Grid 12) := box27034_11_gram270_leftRows.map Grid.ofRows
private theorem box27034_11_gram270_left_eq : splitChild? row27034Orientation.signs box27034_11_gram270_run0 0 0 0 11 (91259811462814) false = box27034_11_gram270_left := by decide +kernel

private def box27034_11_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram270_run0 0 0 0 11 (91259811462814) true).map Grid.toRows)
private def box27034_11_gram270_right : Option (Grid 12) := box27034_11_gram270_rightRows.map Grid.ofRows
private theorem box27034_11_gram270_right_eq : splitChild? row27034Orientation.signs box27034_11_gram270_run0 0 0 0 11 (91259811462814) true = box27034_11_gram270_right := by decide +kernel

private def box27034_11_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram270_left.bind (run row27034Orientation.signs 2 0xb140b310))).map Grid.toRows)
private def box27034_11_gram271_run0 : Option (Grid 12) := box27034_11_gram271_run0Rows.map Grid.ofRows
private theorem box27034_11_gram271_run0_eq : (box27034_11_gram270_left.bind (run row27034Orientation.signs 2 0xb140b310)) = box27034_11_gram271_run0 := by decide +kernel

private theorem box27034_11_gram271_run : box27034_11_gram270_left.bind (run row27034Orientation.signs 2 0xb140b310) = box27034_11_gram271_run0 :=
  box27034_11_gram271_run0_eq

private def box27034_11_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram271_run0 0 0 0 6 (139699185165478) false).map Grid.toRows)
private def box27034_11_gram271_left : Option (Grid 12) := box27034_11_gram271_leftRows.map Grid.ofRows
private theorem box27034_11_gram271_left_eq : splitChild? row27034Orientation.signs box27034_11_gram271_run0 0 0 0 6 (139699185165478) false = box27034_11_gram271_left := by decide +kernel

private def box27034_11_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram271_run0 0 0 0 6 (139699185165478) true).map Grid.toRows)
private def box27034_11_gram271_right : Option (Grid 12) := box27034_11_gram271_rightRows.map Grid.ofRows
private theorem box27034_11_gram271_right_eq : splitChild? row27034Orientation.signs box27034_11_gram271_run0 0 0 0 6 (139699185165478) true = box27034_11_gram271_right := by decide +kernel

private def box27034_11_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram271_left.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_11_gram272_run0 : Option (Grid 12) := box27034_11_gram272_run0Rows.map Grid.ofRows
private theorem box27034_11_gram272_run0_eq : (box27034_11_gram271_left.bind (run row27034Orientation.signs 1 0xb260)) = box27034_11_gram272_run0 := by decide +kernel

private theorem box27034_11_gram272_run : box27034_11_gram271_left.bind (run row27034Orientation.signs 1 0xb260) = box27034_11_gram272_run0 :=
  box27034_11_gram272_run0_eq

private def box27034_11_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram272_run0 0 0 4 6 (-185380471069631) false).map Grid.toRows)
private def box27034_11_gram272_left : Option (Grid 12) := box27034_11_gram272_leftRows.map Grid.ofRows
private theorem box27034_11_gram272_left_eq : splitChild? row27034Orientation.signs box27034_11_gram272_run0 0 0 4 6 (-185380471069631) false = box27034_11_gram272_left := by decide +kernel

private def box27034_11_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram272_run0 0 0 4 6 (-185380471069631) true).map Grid.toRows)
private def box27034_11_gram272_right : Option (Grid 12) := box27034_11_gram272_rightRows.map Grid.ofRows
private theorem box27034_11_gram272_right_eq : splitChild? row27034Orientation.signs box27034_11_gram272_run0 0 0 4 6 (-185380471069631) true = box27034_11_gram272_right := by decide +kernel

private def box27034_11_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram272_left.bind (run row27034Orientation.signs 13 0x32404296329692b3b96342313210936421b0b140b49663946340))).map Grid.toRows)
private def box27034_11_gram273_run0 : Option (Grid 12) := box27034_11_gram273_run0Rows.map Grid.ofRows
private theorem box27034_11_gram273_run0_eq : (box27034_11_gram272_left.bind (run row27034Orientation.signs 13 0x32404296329692b3b96342313210936421b0b140b49663946340)) = box27034_11_gram273_run0 := by decide +kernel

private theorem box27034_11_gram273_run : box27034_11_gram272_left.bind (run row27034Orientation.signs 13 0x32404296329692b3b96342313210936421b0b140b49663946340) = box27034_11_gram273_run0 :=
  box27034_11_gram273_run0_eq

def box27034_11_gram273 : Tree 12 := .close 13 0x32404296329692b3b96342313210936421b0b140b49663946340
private theorem box27034_11_gram273_checked : box27034_11_gram273.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram272_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram273_run (by decide +kernel)

private def box27034_11_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram272_right.bind (run row27034Orientation.signs 11 0x429692b492b3b96342b0b460b4109364b16063406140))).map Grid.toRows)
private def box27034_11_gram274_run0 : Option (Grid 12) := box27034_11_gram274_run0Rows.map Grid.ofRows
private theorem box27034_11_gram274_run0_eq : (box27034_11_gram272_right.bind (run row27034Orientation.signs 11 0x429692b492b3b96342b0b460b4109364b16063406140)) = box27034_11_gram274_run0 := by decide +kernel

private theorem box27034_11_gram274_run : box27034_11_gram272_right.bind (run row27034Orientation.signs 11 0x429692b492b3b96342b0b460b4109364b16063406140) = box27034_11_gram274_run0 :=
  box27034_11_gram274_run0_eq

def box27034_11_gram274 : Tree 12 := .close 11 0x429692b492b3b96342b0b460b4109364b16063406140
private theorem box27034_11_gram274_checked : box27034_11_gram274.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram272_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram274_run (by decide +kernel)

def box27034_11_gram272 : Tree 12 := .split 1 0xb260 4 6 (-185380471069631) box27034_11_gram273 box27034_11_gram274
private theorem box27034_11_gram272_checked : box27034_11_gram272.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram271_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram272_run box27034_11_gram272_left_eq box27034_11_gram272_right_eq box27034_11_gram273_checked box27034_11_gram274_checked

private def box27034_11_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram271_right.bind (run row27034Orientation.signs 8 0x92b6b96342313210936421b0b2606340))).map Grid.toRows)
private def box27034_11_gram275_run0 : Option (Grid 12) := box27034_11_gram275_run0Rows.map Grid.ofRows
private theorem box27034_11_gram275_run0_eq : (box27034_11_gram271_right.bind (run row27034Orientation.signs 8 0x92b6b96342313210936421b0b2606340)) = box27034_11_gram275_run0 := by decide +kernel

private theorem box27034_11_gram275_run : box27034_11_gram271_right.bind (run row27034Orientation.signs 8 0x92b6b96342313210936421b0b2606340) = box27034_11_gram275_run0 :=
  box27034_11_gram275_run0_eq

private def box27034_11_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram275_run0 0 0 4 6 (-185380471069631) false).map Grid.toRows)
private def box27034_11_gram275_left : Option (Grid 12) := box27034_11_gram275_leftRows.map Grid.ofRows
private theorem box27034_11_gram275_left_eq : splitChild? row27034Orientation.signs box27034_11_gram275_run0 0 0 4 6 (-185380471069631) false = box27034_11_gram275_left := by decide +kernel

private def box27034_11_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram275_run0 0 0 4 6 (-185380471069631) true).map Grid.toRows)
private def box27034_11_gram275_right : Option (Grid 12) := box27034_11_gram275_rightRows.map Grid.ofRows
private theorem box27034_11_gram275_right_eq : splitChild? row27034Orientation.signs box27034_11_gram275_run0 0 0 4 6 (-185380471069631) true = box27034_11_gram275_right := by decide +kernel

private def box27034_11_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram275_left.bind (run row27034Orientation.signs 2 0x61306394))).map Grid.toRows)
private def box27034_11_gram276_run0 : Option (Grid 12) := box27034_11_gram276_run0Rows.map Grid.ofRows
private theorem box27034_11_gram276_run0_eq : (box27034_11_gram275_left.bind (run row27034Orientation.signs 2 0x61306394)) = box27034_11_gram276_run0 := by decide +kernel

private theorem box27034_11_gram276_run : box27034_11_gram275_left.bind (run row27034Orientation.signs 2 0x61306394) = box27034_11_gram276_run0 :=
  box27034_11_gram276_run0_eq

def box27034_11_gram276 : Tree 12 := .close 2 0x61306394
private theorem box27034_11_gram276_checked : box27034_11_gram276.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram275_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram276_run (by decide +kernel)

private def box27034_11_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram275_right.bind (run row27034Orientation.signs 8 0x4296926492b3b9634231214042969364))).map Grid.toRows)
private def box27034_11_gram277_run0 : Option (Grid 12) := box27034_11_gram277_run0Rows.map Grid.ofRows
private theorem box27034_11_gram277_run0_eq : (box27034_11_gram275_right.bind (run row27034Orientation.signs 8 0x4296926492b3b9634231214042969364)) = box27034_11_gram277_run0 := by decide +kernel

private theorem box27034_11_gram277_run : box27034_11_gram275_right.bind (run row27034Orientation.signs 8 0x4296926492b3b9634231214042969364) = box27034_11_gram277_run0 :=
  box27034_11_gram277_run0_eq

def box27034_11_gram277 : Tree 12 := .close 8 0x4296926492b3b9634231214042969364
private theorem box27034_11_gram277_checked : box27034_11_gram277.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram275_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram277_run (by decide +kernel)

def box27034_11_gram275 : Tree 12 := .split 8 0x92b6b96342313210936421b0b2606340 4 6 (-185380471069631) box27034_11_gram276 box27034_11_gram277
private theorem box27034_11_gram275_checked : box27034_11_gram275.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram271_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram275_run box27034_11_gram275_left_eq box27034_11_gram275_right_eq box27034_11_gram276_checked box27034_11_gram277_checked

def box27034_11_gram271 : Tree 12 := .split 2 0xb140b310 0 6 (139699185165478) box27034_11_gram272 box27034_11_gram275
private theorem box27034_11_gram271_checked : box27034_11_gram271.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram270_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram271_run box27034_11_gram271_left_eq box27034_11_gram271_right_eq box27034_11_gram272_checked box27034_11_gram275_checked

private def box27034_11_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram270_right.bind (run row27034Orientation.signs 1 0xb140))).map Grid.toRows)
private def box27034_11_gram278_run0 : Option (Grid 12) := box27034_11_gram278_run0Rows.map Grid.ofRows
private theorem box27034_11_gram278_run0_eq : (box27034_11_gram270_right.bind (run row27034Orientation.signs 1 0xb140)) = box27034_11_gram278_run0 := by decide +kernel

private theorem box27034_11_gram278_run : box27034_11_gram270_right.bind (run row27034Orientation.signs 1 0xb140) = box27034_11_gram278_run0 :=
  box27034_11_gram278_run0_eq

private def box27034_11_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram278_run0 0 0 0 6 (139699185165478) false).map Grid.toRows)
private def box27034_11_gram278_left : Option (Grid 12) := box27034_11_gram278_leftRows.map Grid.ofRows
private theorem box27034_11_gram278_left_eq : splitChild? row27034Orientation.signs box27034_11_gram278_run0 0 0 0 6 (139699185165478) false = box27034_11_gram278_left := by decide +kernel

private def box27034_11_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram278_run0 0 0 0 6 (139699185165478) true).map Grid.toRows)
private def box27034_11_gram278_right : Option (Grid 12) := box27034_11_gram278_rightRows.map Grid.ofRows
private theorem box27034_11_gram278_right_eq : splitChild? row27034Orientation.signs box27034_11_gram278_run0 0 0 0 6 (139699185165478) true = box27034_11_gram278_right := by decide +kernel

private def box27034_11_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram278_left.bind (run row27034Orientation.signs 8 0xb3104231b1203210936421b0b2606340))).map Grid.toRows)
private def box27034_11_gram279_run0 : Option (Grid 12) := box27034_11_gram279_run0Rows.map Grid.ofRows
private theorem box27034_11_gram279_run0_eq : (box27034_11_gram278_left.bind (run row27034Orientation.signs 8 0xb3104231b1203210936421b0b2606340)) = box27034_11_gram279_run0 := by decide +kernel

private theorem box27034_11_gram279_run : box27034_11_gram278_left.bind (run row27034Orientation.signs 8 0xb3104231b1203210936421b0b2606340) = box27034_11_gram279_run0 :=
  box27034_11_gram279_run0_eq

private def box27034_11_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram279_run0 0 0 4 6 (-185380471069631) false).map Grid.toRows)
private def box27034_11_gram279_left : Option (Grid 12) := box27034_11_gram279_leftRows.map Grid.ofRows
private theorem box27034_11_gram279_left_eq : splitChild? row27034Orientation.signs box27034_11_gram279_run0 0 0 4 6 (-185380471069631) false = box27034_11_gram279_left := by decide +kernel

private def box27034_11_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram279_run0 0 0 4 6 (-185380471069631) true).map Grid.toRows)
private def box27034_11_gram279_right : Option (Grid 12) := box27034_11_gram279_rightRows.map Grid.ofRows
private theorem box27034_11_gram279_right_eq : splitChild? row27034Orientation.signs box27034_11_gram279_run0 0 0 4 6 (-185380471069631) true = box27034_11_gram279_right := by decide +kernel

private def box27034_11_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram279_left.bind (run row27034Orientation.signs 19 0x319491622140429692b492b3b963b463423121b0b140b49642966394936492b3b96363406140))).map Grid.toRows)
private def box27034_11_gram280_run0 : Option (Grid 12) := box27034_11_gram280_run0Rows.map Grid.ofRows
private theorem box27034_11_gram280_run0_eq : (box27034_11_gram279_left.bind (run row27034Orientation.signs 19 0x319491622140429692b492b3b963b463423121b0b140b49642966394936492b3b96363406140)) = box27034_11_gram280_run0 := by decide +kernel

private theorem box27034_11_gram280_run : box27034_11_gram279_left.bind (run row27034Orientation.signs 19 0x319491622140429692b492b3b963b463423121b0b140b49642966394936492b3b96363406140) = box27034_11_gram280_run0 :=
  box27034_11_gram280_run0_eq

def box27034_11_gram280 : Tree 12 := .close 19 0x319491622140429692b492b3b963b463423121b0b140b49642966394936492b3b96363406140
private theorem box27034_11_gram280_checked : box27034_11_gram280.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram279_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram280_run (by decide +kernel)

private def box27034_11_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram279_right.bind (run row27034Orientation.signs 5 0x429692b3b96393644260))).map Grid.toRows)
private def box27034_11_gram281_run0 : Option (Grid 12) := box27034_11_gram281_run0Rows.map Grid.ofRows
private theorem box27034_11_gram281_run0_eq : (box27034_11_gram279_right.bind (run row27034Orientation.signs 5 0x429692b3b96393644260)) = box27034_11_gram281_run0 := by decide +kernel

private theorem box27034_11_gram281_run : box27034_11_gram279_right.bind (run row27034Orientation.signs 5 0x429692b3b96393644260) = box27034_11_gram281_run0 :=
  box27034_11_gram281_run0_eq

def box27034_11_gram281 : Tree 12 := .close 5 0x429692b3b96393644260
private theorem box27034_11_gram281_checked : box27034_11_gram281.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram279_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram281_run (by decide +kernel)

def box27034_11_gram279 : Tree 12 := .split 8 0xb3104231b1203210936421b0b2606340 4 6 (-185380471069631) box27034_11_gram280 box27034_11_gram281
private theorem box27034_11_gram279_checked : box27034_11_gram279.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram278_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram279_run box27034_11_gram279_left_eq box27034_11_gram279_right_eq box27034_11_gram280_checked box27034_11_gram281_checked

private def box27034_11_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram278_right.bind (run row27034Orientation.signs 25 0x32403210429692b4324142312140b420429692b492b3b410b310429692b3b963423121b0b120b3103210936421b0b2606340))).map Grid.toRows)
private def box27034_11_gram282_run0 : Option (Grid 12) := box27034_11_gram282_run0Rows.map Grid.ofRows
private theorem box27034_11_gram282_run0_eq : (box27034_11_gram278_right.bind (run row27034Orientation.signs 25 0x32403210429692b4324142312140b420429692b492b3b410b310429692b3b963423121b0b120b3103210936421b0b2606340)) = box27034_11_gram282_run0 := by decide +kernel

private theorem box27034_11_gram282_run : box27034_11_gram278_right.bind (run row27034Orientation.signs 25 0x32403210429692b4324142312140b420429692b492b3b410b310429692b3b963423121b0b120b3103210936421b0b2606340) = box27034_11_gram282_run0 :=
  box27034_11_gram282_run0_eq

def box27034_11_gram282 : Tree 12 := .close 25 0x32403210429692b4324142312140b420429692b492b3b410b310429692b3b963423121b0b120b3103210936421b0b2606340
private theorem box27034_11_gram282_checked : box27034_11_gram282.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram278_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram282_run (by decide +kernel)

def box27034_11_gram278 : Tree 12 := .split 1 0xb140 0 6 (139699185165478) box27034_11_gram279 box27034_11_gram282
private theorem box27034_11_gram278_checked : box27034_11_gram278.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram270_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram278_run box27034_11_gram278_left_eq box27034_11_gram278_right_eq box27034_11_gram279_checked box27034_11_gram282_checked

def box27034_11_gram270 : Tree 12 := .split 3 0xb49663944260 0 11 (91259811462814) box27034_11_gram271 box27034_11_gram278
private theorem box27034_11_gram270_checked : box27034_11_gram270.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram269_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram270_run box27034_11_gram270_left_eq box27034_11_gram270_right_eq box27034_11_gram271_checked box27034_11_gram278_checked

private theorem box27034_11_gram283_run : box27034_11_gram269_right.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram269_right :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram269_right

private def box27034_11_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram269_right 0 0 0 11 (91259811462814) false).map Grid.toRows)
private def box27034_11_gram283_left : Option (Grid 12) := box27034_11_gram283_leftRows.map Grid.ofRows
private theorem box27034_11_gram283_left_eq : splitChild? row27034Orientation.signs box27034_11_gram269_right 0 0 0 11 (91259811462814) false = box27034_11_gram283_left := by decide +kernel

private def box27034_11_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram269_right 0 0 0 11 (91259811462814) true).map Grid.toRows)
private def box27034_11_gram283_right : Option (Grid 12) := box27034_11_gram283_rightRows.map Grid.ofRows
private theorem box27034_11_gram283_right_eq : splitChild? row27034Orientation.signs box27034_11_gram269_right 0 0 0 11 (91259811462814) true = box27034_11_gram283_right := by decide +kernel

private def box27034_11_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram283_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_11_gram284_run0 : Option (Grid 12) := box27034_11_gram284_run0Rows.map Grid.ofRows
private theorem box27034_11_gram284_run0_eq : (box27034_11_gram283_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_11_gram284_run0 := by decide +kernel

private theorem box27034_11_gram284_run : box27034_11_gram283_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_11_gram284_run0 :=
  box27034_11_gram284_run0_eq

private def box27034_11_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram284_run0 0 0 0 6 (139699185165478) false).map Grid.toRows)
private def box27034_11_gram284_left : Option (Grid 12) := box27034_11_gram284_leftRows.map Grid.ofRows
private theorem box27034_11_gram284_left_eq : splitChild? row27034Orientation.signs box27034_11_gram284_run0 0 0 0 6 (139699185165478) false = box27034_11_gram284_left := by decide +kernel

private def box27034_11_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram284_run0 0 0 0 6 (139699185165478) true).map Grid.toRows)
private def box27034_11_gram284_right : Option (Grid 12) := box27034_11_gram284_rightRows.map Grid.ofRows
private theorem box27034_11_gram284_right_eq : splitChild? row27034Orientation.signs box27034_11_gram284_run0 0 0 0 6 (139699185165478) true = box27034_11_gram284_right := by decide +kernel

private def box27034_11_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram284_left.bind (run row27034Orientation.signs 3 0x6310b2606140))).map Grid.toRows)
private def box27034_11_gram285_run0 : Option (Grid 12) := box27034_11_gram285_run0Rows.map Grid.ofRows
private theorem box27034_11_gram285_run0_eq : (box27034_11_gram284_left.bind (run row27034Orientation.signs 3 0x6310b2606140)) = box27034_11_gram285_run0 := by decide +kernel

private theorem box27034_11_gram285_run : box27034_11_gram284_left.bind (run row27034Orientation.signs 3 0x6310b2606140) = box27034_11_gram285_run0 :=
  box27034_11_gram285_run0_eq

private def box27034_11_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram285_run0 0 0 4 6 (-139699185165479) false).map Grid.toRows)
private def box27034_11_gram285_left : Option (Grid 12) := box27034_11_gram285_leftRows.map Grid.ofRows
private theorem box27034_11_gram285_left_eq : splitChild? row27034Orientation.signs box27034_11_gram285_run0 0 0 4 6 (-139699185165479) false = box27034_11_gram285_left := by decide +kernel

private def box27034_11_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram285_run0 0 0 4 6 (-139699185165479) true).map Grid.toRows)
private def box27034_11_gram285_right : Option (Grid 12) := box27034_11_gram285_rightRows.map Grid.ofRows
private theorem box27034_11_gram285_right_eq : splitChild? row27034Orientation.signs box27034_11_gram285_run0 0 0 4 6 (-139699185165479) true = box27034_11_gram285_right := by decide +kernel

private def box27034_11_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram285_left.bind (run row27034Orientation.signs 13 0xb294b96492b3b963b34032406310b496936442b0b46063406140))).map Grid.toRows)
private def box27034_11_gram286_run0 : Option (Grid 12) := box27034_11_gram286_run0Rows.map Grid.ofRows
private theorem box27034_11_gram286_run0_eq : (box27034_11_gram285_left.bind (run row27034Orientation.signs 13 0xb294b96492b3b963b34032406310b496936442b0b46063406140)) = box27034_11_gram286_run0 := by decide +kernel

private theorem box27034_11_gram286_run : box27034_11_gram285_left.bind (run row27034Orientation.signs 13 0xb294b96492b3b963b34032406310b496936442b0b46063406140) = box27034_11_gram286_run0 :=
  box27034_11_gram286_run0_eq

def box27034_11_gram286 : Tree 12 := .close 13 0xb294b96492b3b963b34032406310b496936442b0b46063406140
private theorem box27034_11_gram286_checked : box27034_11_gram286.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram285_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram286_run (by decide +kernel)

private def box27034_11_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram285_right.bind (run row27034Orientation.signs 4 0x4296926442b0b460))).map Grid.toRows)
private def box27034_11_gram287_run0 : Option (Grid 12) := box27034_11_gram287_run0Rows.map Grid.ofRows
private theorem box27034_11_gram287_run0_eq : (box27034_11_gram285_right.bind (run row27034Orientation.signs 4 0x4296926442b0b460)) = box27034_11_gram287_run0 := by decide +kernel

private theorem box27034_11_gram287_run : box27034_11_gram285_right.bind (run row27034Orientation.signs 4 0x4296926442b0b460) = box27034_11_gram287_run0 :=
  box27034_11_gram287_run0_eq

def box27034_11_gram287 : Tree 12 := .close 4 0x4296926442b0b460
private theorem box27034_11_gram287_checked : box27034_11_gram287.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram285_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram287_run (by decide +kernel)

def box27034_11_gram285 : Tree 12 := .split 3 0x6310b2606140 4 6 (-139699185165479) box27034_11_gram286 box27034_11_gram287
private theorem box27034_11_gram285_checked : box27034_11_gram285.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram284_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram285_run box27034_11_gram285_left_eq box27034_11_gram285_right_eq box27034_11_gram286_checked box27034_11_gram287_checked

private def box27034_11_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram284_right.bind (run row27034Orientation.signs 2 0xb2606120))).map Grid.toRows)
private def box27034_11_gram288_run0 : Option (Grid 12) := box27034_11_gram288_run0Rows.map Grid.ofRows
private theorem box27034_11_gram288_run0_eq : (box27034_11_gram284_right.bind (run row27034Orientation.signs 2 0xb2606120)) = box27034_11_gram288_run0 := by decide +kernel

private theorem box27034_11_gram288_run : box27034_11_gram284_right.bind (run row27034Orientation.signs 2 0xb2606120) = box27034_11_gram288_run0 :=
  box27034_11_gram288_run0_eq

private def box27034_11_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram288_run0 0 0 4 6 (-139699185165479) false).map Grid.toRows)
private def box27034_11_gram288_left : Option (Grid 12) := box27034_11_gram288_leftRows.map Grid.ofRows
private theorem box27034_11_gram288_left_eq : splitChild? row27034Orientation.signs box27034_11_gram288_run0 0 0 4 6 (-139699185165479) false = box27034_11_gram288_left := by decide +kernel

private def box27034_11_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram288_run0 0 0 4 6 (-139699185165479) true).map Grid.toRows)
private def box27034_11_gram288_right : Option (Grid 12) := box27034_11_gram288_rightRows.map Grid.ofRows
private theorem box27034_11_gram288_right_eq : splitChild? row27034Orientation.signs box27034_11_gram288_run0 0 0 4 6 (-139699185165479) true = box27034_11_gram288_right := by decide +kernel

private def box27034_11_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram288_left.bind (run row27034Orientation.signs 14 0x429692b3b964936442b0b4606340b410b31032106394b16021606140))).map Grid.toRows)
private def box27034_11_gram289_run0 : Option (Grid 12) := box27034_11_gram289_run0Rows.map Grid.ofRows
private theorem box27034_11_gram289_run0_eq : (box27034_11_gram288_left.bind (run row27034Orientation.signs 14 0x429692b3b964936442b0b4606340b410b31032106394b16021606140)) = box27034_11_gram289_run0 := by decide +kernel

private theorem box27034_11_gram289_run : box27034_11_gram288_left.bind (run row27034Orientation.signs 14 0x429692b3b964936442b0b4606340b410b31032106394b16021606140) = box27034_11_gram289_run0 :=
  box27034_11_gram289_run0_eq

def box27034_11_gram289 : Tree 12 := .close 14 0x429692b3b964936442b0b4606340b410b31032106394b16021606140
private theorem box27034_11_gram289_checked : box27034_11_gram289.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram288_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram289_run (by decide +kernel)

private def box27034_11_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram288_right.bind (run row27034Orientation.signs 10 0x429692b3b96342b0b410b3109364b16063406140))).map Grid.toRows)
private def box27034_11_gram290_run0 : Option (Grid 12) := box27034_11_gram290_run0Rows.map Grid.ofRows
private theorem box27034_11_gram290_run0_eq : (box27034_11_gram288_right.bind (run row27034Orientation.signs 10 0x429692b3b96342b0b410b3109364b16063406140)) = box27034_11_gram290_run0 := by decide +kernel

private theorem box27034_11_gram290_run : box27034_11_gram288_right.bind (run row27034Orientation.signs 10 0x429692b3b96342b0b410b3109364b16063406140) = box27034_11_gram290_run0 :=
  box27034_11_gram290_run0_eq

def box27034_11_gram290 : Tree 12 := .close 10 0x429692b3b96342b0b410b3109364b16063406140
private theorem box27034_11_gram290_checked : box27034_11_gram290.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram288_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram290_run (by decide +kernel)

def box27034_11_gram288 : Tree 12 := .split 2 0xb2606120 4 6 (-139699185165479) box27034_11_gram289 box27034_11_gram290
private theorem box27034_11_gram288_checked : box27034_11_gram288.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram284_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram288_run box27034_11_gram288_left_eq box27034_11_gram288_right_eq box27034_11_gram289_checked box27034_11_gram290_checked

def box27034_11_gram284 : Tree 12 := .split 1 0xb410 0 6 (139699185165478) box27034_11_gram285 box27034_11_gram288
private theorem box27034_11_gram284_checked : box27034_11_gram284.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram283_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram284_run box27034_11_gram284_left_eq box27034_11_gram284_right_eq box27034_11_gram285_checked box27034_11_gram288_checked

private def box27034_11_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram283_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_11_gram291_run0 : Option (Grid 12) := box27034_11_gram291_run0Rows.map Grid.ofRows
private theorem box27034_11_gram291_run0_eq : (box27034_11_gram283_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_11_gram291_run0 := by decide +kernel

private theorem box27034_11_gram291_run : box27034_11_gram283_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_11_gram291_run0 :=
  box27034_11_gram291_run0_eq

private def box27034_11_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram291_run0 0 0 0 6 (139699185165478) false).map Grid.toRows)
private def box27034_11_gram291_left : Option (Grid 12) := box27034_11_gram291_leftRows.map Grid.ofRows
private theorem box27034_11_gram291_left_eq : splitChild? row27034Orientation.signs box27034_11_gram291_run0 0 0 0 6 (139699185165478) false = box27034_11_gram291_left := by decide +kernel

private def box27034_11_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram291_run0 0 0 0 6 (139699185165478) true).map Grid.toRows)
private def box27034_11_gram291_right : Option (Grid 12) := box27034_11_gram291_rightRows.map Grid.ofRows
private theorem box27034_11_gram291_right_eq : splitChild? row27034Orientation.signs box27034_11_gram291_run0 0 0 0 6 (139699185165478) true = box27034_11_gram291_right := by decide +kernel

private def box27034_11_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram291_left.bind (run row27034Orientation.signs 9 0x936463103210423121b0b260426063406140))).map Grid.toRows)
private def box27034_11_gram292_run0 : Option (Grid 12) := box27034_11_gram292_run0Rows.map Grid.ofRows
private theorem box27034_11_gram292_run0_eq : (box27034_11_gram291_left.bind (run row27034Orientation.signs 9 0x936463103210423121b0b260426063406140)) = box27034_11_gram292_run0 := by decide +kernel

private theorem box27034_11_gram292_run : box27034_11_gram291_left.bind (run row27034Orientation.signs 9 0x936463103210423121b0b260426063406140) = box27034_11_gram292_run0 :=
  box27034_11_gram292_run0_eq

private def box27034_11_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram292_run0 0 0 4 6 (-139699185165479) false).map Grid.toRows)
private def box27034_11_gram292_left : Option (Grid 12) := box27034_11_gram292_leftRows.map Grid.ofRows
private theorem box27034_11_gram292_left_eq : splitChild? row27034Orientation.signs box27034_11_gram292_run0 0 0 4 6 (-139699185165479) false = box27034_11_gram292_left := by decide +kernel

private def box27034_11_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram292_run0 0 0 4 6 (-139699185165479) true).map Grid.toRows)
private def box27034_11_gram292_right : Option (Grid 12) := box27034_11_gram292_rightRows.map Grid.ofRows
private theorem box27034_11_gram292_right_eq : splitChild? row27034Orientation.signs box27034_11_gram292_run0 0 0 4 6 (-139699185165479) true = box27034_11_gram292_right := by decide +kernel

private def box27034_11_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram292_left.bind (run row27034Orientation.signs 17 0xb294b96492b3b96342b0b46063403240b410b3106310b49693644260b16063406140))).map Grid.toRows)
private def box27034_11_gram293_run0 : Option (Grid 12) := box27034_11_gram293_run0Rows.map Grid.ofRows
private theorem box27034_11_gram293_run0_eq : (box27034_11_gram292_left.bind (run row27034Orientation.signs 17 0xb294b96492b3b96342b0b46063403240b410b3106310b49693644260b16063406140)) = box27034_11_gram293_run0 := by decide +kernel

private theorem box27034_11_gram293_run : box27034_11_gram292_left.bind (run row27034Orientation.signs 17 0xb294b96492b3b96342b0b46063403240b410b3106310b49693644260b16063406140) = box27034_11_gram293_run0 :=
  box27034_11_gram293_run0_eq

def box27034_11_gram293 : Tree 12 := .close 17 0xb294b96492b3b96342b0b46063403240b410b3106310b49693644260b16063406140
private theorem box27034_11_gram293_checked : box27034_11_gram293.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram292_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram293_run (by decide +kernel)

private def box27034_11_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram292_right.bind (run row27034Orientation.signs 9 0x6420429692b3b963b3214260b16063406140))).map Grid.toRows)
private def box27034_11_gram294_run0 : Option (Grid 12) := box27034_11_gram294_run0Rows.map Grid.ofRows
private theorem box27034_11_gram294_run0_eq : (box27034_11_gram292_right.bind (run row27034Orientation.signs 9 0x6420429692b3b963b3214260b16063406140)) = box27034_11_gram294_run0 := by decide +kernel

private theorem box27034_11_gram294_run : box27034_11_gram292_right.bind (run row27034Orientation.signs 9 0x6420429692b3b963b3214260b16063406140) = box27034_11_gram294_run0 :=
  box27034_11_gram294_run0_eq

def box27034_11_gram294 : Tree 12 := .close 9 0x6420429692b3b963b3214260b16063406140
private theorem box27034_11_gram294_checked : box27034_11_gram294.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram292_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram294_run (by decide +kernel)

def box27034_11_gram292 : Tree 12 := .split 9 0x936463103210423121b0b260426063406140 4 6 (-139699185165479) box27034_11_gram293 box27034_11_gram294
private theorem box27034_11_gram292_checked : box27034_11_gram292.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram291_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram292_run box27034_11_gram292_left_eq box27034_11_gram292_right_eq box27034_11_gram293_checked box27034_11_gram294_checked

private def box27034_11_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram291_right.bind (run row27034Orientation.signs 5 0xb410b12090b6b2606120))).map Grid.toRows)
private def box27034_11_gram295_run0 : Option (Grid 12) := box27034_11_gram295_run0Rows.map Grid.ofRows
private theorem box27034_11_gram295_run0_eq : (box27034_11_gram291_right.bind (run row27034Orientation.signs 5 0xb410b12090b6b2606120)) = box27034_11_gram295_run0 := by decide +kernel

private theorem box27034_11_gram295_run : box27034_11_gram291_right.bind (run row27034Orientation.signs 5 0xb410b12090b6b2606120) = box27034_11_gram295_run0 :=
  box27034_11_gram295_run0_eq

private def box27034_11_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram295_run0 0 0 4 6 (-139699185165479) false).map Grid.toRows)
private def box27034_11_gram295_left : Option (Grid 12) := box27034_11_gram295_leftRows.map Grid.ofRows
private theorem box27034_11_gram295_left_eq : splitChild? row27034Orientation.signs box27034_11_gram295_run0 0 0 4 6 (-139699185165479) false = box27034_11_gram295_left := by decide +kernel

private def box27034_11_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram295_run0 0 0 4 6 (-139699185165479) true).map Grid.toRows)
private def box27034_11_gram295_right : Option (Grid 12) := box27034_11_gram295_rightRows.map Grid.ofRows
private theorem box27034_11_gram295_right_eq : splitChild? row27034Orientation.signs box27034_11_gram295_run0 0 0 4 6 (-139699185165479) true = box27034_11_gram295_right := by decide +kernel

private def box27034_11_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram295_left.bind (run row27034Orientation.signs 16 0x6240429692b3b96342b0b4606340b410b31032106394936421b0b16063406140))).map Grid.toRows)
private def box27034_11_gram296_run0 : Option (Grid 12) := box27034_11_gram296_run0Rows.map Grid.ofRows
private theorem box27034_11_gram296_run0_eq : (box27034_11_gram295_left.bind (run row27034Orientation.signs 16 0x6240429692b3b96342b0b4606340b410b31032106394936421b0b16063406140)) = box27034_11_gram296_run0 := by decide +kernel

private theorem box27034_11_gram296_run : box27034_11_gram295_left.bind (run row27034Orientation.signs 16 0x6240429692b3b96342b0b4606340b410b31032106394936421b0b16063406140) = box27034_11_gram296_run0 :=
  box27034_11_gram296_run0_eq

def box27034_11_gram296 : Tree 12 := .close 16 0x6240429692b3b96342b0b4606340b410b31032106394936421b0b16063406140
private theorem box27034_11_gram296_checked : box27034_11_gram296.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram295_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram296_run (by decide +kernel)

private def box27034_11_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram295_right.bind (run row27034Orientation.signs 5 0x906292b090b4b964b460))).map Grid.toRows)
private def box27034_11_gram297_run0 : Option (Grid 12) := box27034_11_gram297_run0Rows.map Grid.ofRows
private theorem box27034_11_gram297_run0_eq : (box27034_11_gram295_right.bind (run row27034Orientation.signs 5 0x906292b090b4b964b460)) = box27034_11_gram297_run0 := by decide +kernel

private theorem box27034_11_gram297_run : box27034_11_gram295_right.bind (run row27034Orientation.signs 5 0x906292b090b4b964b460) = box27034_11_gram297_run0 :=
  box27034_11_gram297_run0_eq

def box27034_11_gram297 : Tree 12 := .close 5 0x906292b090b4b964b460
private theorem box27034_11_gram297_checked : box27034_11_gram297.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram295_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram297_run (by decide +kernel)

def box27034_11_gram295 : Tree 12 := .split 5 0xb410b12090b6b2606120 4 6 (-139699185165479) box27034_11_gram296 box27034_11_gram297
private theorem box27034_11_gram295_checked : box27034_11_gram295.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram291_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram295_run box27034_11_gram295_left_eq box27034_11_gram295_right_eq box27034_11_gram296_checked box27034_11_gram297_checked

def box27034_11_gram291 : Tree 12 := .split 1 0xb130 0 6 (139699185165478) box27034_11_gram292 box27034_11_gram295
private theorem box27034_11_gram291_checked : box27034_11_gram291.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram283_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram291_run box27034_11_gram291_left_eq box27034_11_gram291_right_eq box27034_11_gram292_checked box27034_11_gram295_checked

def box27034_11_gram283 : Tree 12 := .split 0 0x0 0 11 (91259811462814) box27034_11_gram284 box27034_11_gram291
private theorem box27034_11_gram283_checked : box27034_11_gram283.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram269_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram283_run box27034_11_gram283_left_eq box27034_11_gram283_right_eq box27034_11_gram284_checked box27034_11_gram291_checked

def box27034_11_gram269 : Tree 12 := .split 0 0x0 4 6 (-162539828117555) box27034_11_gram270 box27034_11_gram283
private theorem box27034_11_gram269_checked : box27034_11_gram269.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram268_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram269_run box27034_11_gram269_left_eq box27034_11_gram269_right_eq box27034_11_gram270_checked box27034_11_gram283_checked

private def box27034_11_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram268_right.bind (run row27034Orientation.signs 3 0x426161406120))).map Grid.toRows)
private def box27034_11_gram298_run0 : Option (Grid 12) := box27034_11_gram298_run0Rows.map Grid.ofRows
private theorem box27034_11_gram298_run0_eq : (box27034_11_gram268_right.bind (run row27034Orientation.signs 3 0x426161406120)) = box27034_11_gram298_run0 := by decide +kernel

private theorem box27034_11_gram298_run : box27034_11_gram268_right.bind (run row27034Orientation.signs 3 0x426161406120) = box27034_11_gram298_run0 :=
  box27034_11_gram298_run0_eq

private def box27034_11_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram298_run0 0 0 4 6 (-162539828117555) false).map Grid.toRows)
private def box27034_11_gram298_left : Option (Grid 12) := box27034_11_gram298_leftRows.map Grid.ofRows
private theorem box27034_11_gram298_left_eq : splitChild? row27034Orientation.signs box27034_11_gram298_run0 0 0 4 6 (-162539828117555) false = box27034_11_gram298_left := by decide +kernel

private def box27034_11_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram298_run0 0 0 4 6 (-162539828117555) true).map Grid.toRows)
private def box27034_11_gram298_right : Option (Grid 12) := box27034_11_gram298_rightRows.map Grid.ofRows
private theorem box27034_11_gram298_right_eq : splitChild? row27034Orientation.signs box27034_11_gram298_run0 0 0 4 6 (-162539828117555) true = box27034_11_gram298_right := by decide +kernel

private def box27034_11_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram298_left.bind (run row27034Orientation.signs 19 0x4230429632969364643192313260216063406140936491646431603163406394643163406140))).map Grid.toRows)
private def box27034_11_gram299_run0 : Option (Grid 12) := box27034_11_gram299_run0Rows.map Grid.ofRows
private theorem box27034_11_gram299_run0_eq : (box27034_11_gram298_left.bind (run row27034Orientation.signs 19 0x4230429632969364643192313260216063406140936491646431603163406394643163406140)) = box27034_11_gram299_run0 := by decide +kernel

private theorem box27034_11_gram299_run : box27034_11_gram298_left.bind (run row27034Orientation.signs 19 0x4230429632969364643192313260216063406140936491646431603163406394643163406140) = box27034_11_gram299_run0 :=
  box27034_11_gram299_run0_eq

def box27034_11_gram299 : Tree 12 := .close 19 0x4230429632969364643192313260216063406140936491646431603163406394643163406140
private theorem box27034_11_gram299_checked : box27034_11_gram299.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram298_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram299_run (by decide +kernel)

private theorem box27034_11_gram300_run : box27034_11_gram298_right.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram298_right :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram298_right

private def box27034_11_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram298_right 0 0 0 11 (91259811462814) false).map Grid.toRows)
private def box27034_11_gram300_left : Option (Grid 12) := box27034_11_gram300_leftRows.map Grid.ofRows
private theorem box27034_11_gram300_left_eq : splitChild? row27034Orientation.signs box27034_11_gram298_right 0 0 0 11 (91259811462814) false = box27034_11_gram300_left := by decide +kernel

private def box27034_11_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram298_right 0 0 0 11 (91259811462814) true).map Grid.toRows)
private def box27034_11_gram300_right : Option (Grid 12) := box27034_11_gram300_rightRows.map Grid.ofRows
private theorem box27034_11_gram300_right_eq : splitChild? row27034Orientation.signs box27034_11_gram298_right 0 0 0 11 (91259811462814) true = box27034_11_gram300_right := by decide +kernel

private theorem box27034_11_gram301_run : box27034_11_gram300_left.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram300_left :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram300_left

private def box27034_11_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram300_left 0 0 0 6 (185380471069630) false).map Grid.toRows)
private def box27034_11_gram301_left : Option (Grid 12) := box27034_11_gram301_leftRows.map Grid.ofRows
private theorem box27034_11_gram301_left_eq : splitChild? row27034Orientation.signs box27034_11_gram300_left 0 0 0 6 (185380471069630) false = box27034_11_gram301_left := by decide +kernel

private def box27034_11_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram300_left 0 0 0 6 (185380471069630) true).map Grid.toRows)
private def box27034_11_gram301_right : Option (Grid 12) := box27034_11_gram301_rightRows.map Grid.ofRows
private theorem box27034_11_gram301_right_eq : splitChild? row27034Orientation.signs box27034_11_gram300_left 0 0 0 6 (185380471069630) true = box27034_11_gram301_right := by decide +kernel

private def box27034_11_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram301_left.bind (run row27034Orientation.signs 7 0x4231b310321021b0b140b460b260))).map Grid.toRows)
private def box27034_11_gram302_run0 : Option (Grid 12) := box27034_11_gram302_run0Rows.map Grid.ofRows
private theorem box27034_11_gram302_run0_eq : (box27034_11_gram301_left.bind (run row27034Orientation.signs 7 0x4231b310321021b0b140b460b260)) = box27034_11_gram302_run0 := by decide +kernel

private theorem box27034_11_gram302_run : box27034_11_gram301_left.bind (run row27034Orientation.signs 7 0x4231b310321021b0b140b460b260) = box27034_11_gram302_run0 :=
  box27034_11_gram302_run0_eq

private def box27034_11_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram302_run0 0 0 4 6 (-139699185165479) false).map Grid.toRows)
private def box27034_11_gram302_left : Option (Grid 12) := box27034_11_gram302_leftRows.map Grid.ofRows
private theorem box27034_11_gram302_left_eq : splitChild? row27034Orientation.signs box27034_11_gram302_run0 0 0 4 6 (-139699185165479) false = box27034_11_gram302_left := by decide +kernel

private def box27034_11_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram302_run0 0 0 4 6 (-139699185165479) true).map Grid.toRows)
private def box27034_11_gram302_right : Option (Grid 12) := box27034_11_gram302_rightRows.map Grid.ofRows
private theorem box27034_11_gram302_right_eq : splitChild? row27034Orientation.signs box27034_11_gram302_run0 0 0 4 6 (-139699185165479) true = box27034_11_gram302_right := by decide +kernel

private def box27034_11_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram302_left.bind (run row27034Orientation.signs 11 0x429692b3b96342313210936421b0b1406394b4606340))).map Grid.toRows)
private def box27034_11_gram303_run0 : Option (Grid 12) := box27034_11_gram303_run0Rows.map Grid.ofRows
private theorem box27034_11_gram303_run0_eq : (box27034_11_gram302_left.bind (run row27034Orientation.signs 11 0x429692b3b96342313210936421b0b1406394b4606340)) = box27034_11_gram303_run0 := by decide +kernel

private theorem box27034_11_gram303_run : box27034_11_gram302_left.bind (run row27034Orientation.signs 11 0x429692b3b96342313210936421b0b1406394b4606340) = box27034_11_gram303_run0 :=
  box27034_11_gram303_run0_eq

def box27034_11_gram303 : Tree 12 := .close 11 0x429692b3b96342313210936421b0b1406394b4606340
private theorem box27034_11_gram303_checked : box27034_11_gram303.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram302_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram303_run (by decide +kernel)

private def box27034_11_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram302_right.bind (run row27034Orientation.signs 9 0x429692b3b963b31093644260b16063406140))).map Grid.toRows)
private def box27034_11_gram304_run0 : Option (Grid 12) := box27034_11_gram304_run0Rows.map Grid.ofRows
private theorem box27034_11_gram304_run0_eq : (box27034_11_gram302_right.bind (run row27034Orientation.signs 9 0x429692b3b963b31093644260b16063406140)) = box27034_11_gram304_run0 := by decide +kernel

private theorem box27034_11_gram304_run : box27034_11_gram302_right.bind (run row27034Orientation.signs 9 0x429692b3b963b31093644260b16063406140) = box27034_11_gram304_run0 :=
  box27034_11_gram304_run0_eq

def box27034_11_gram304 : Tree 12 := .close 9 0x429692b3b963b31093644260b16063406140
private theorem box27034_11_gram304_checked : box27034_11_gram304.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram302_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram304_run (by decide +kernel)

def box27034_11_gram302 : Tree 12 := .split 7 0x4231b310321021b0b140b460b260 4 6 (-139699185165479) box27034_11_gram303 box27034_11_gram304
private theorem box27034_11_gram302_checked : box27034_11_gram302.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram301_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram302_run box27034_11_gram302_left_eq box27034_11_gram302_right_eq box27034_11_gram303_checked box27034_11_gram304_checked

private def box27034_11_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram301_right.bind (run row27034Orientation.signs 10 0x3210423121b0b1403210b460b260216061406120))).map Grid.toRows)
private def box27034_11_gram305_run0 : Option (Grid 12) := box27034_11_gram305_run0Rows.map Grid.ofRows
private theorem box27034_11_gram305_run0_eq : (box27034_11_gram301_right.bind (run row27034Orientation.signs 10 0x3210423121b0b1403210b460b260216061406120)) = box27034_11_gram305_run0 := by decide +kernel

private theorem box27034_11_gram305_run : box27034_11_gram301_right.bind (run row27034Orientation.signs 10 0x3210423121b0b1403210b460b260216061406120) = box27034_11_gram305_run0 :=
  box27034_11_gram305_run0_eq

private def box27034_11_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram305_run0 0 0 4 6 (-139699185165479) false).map Grid.toRows)
private def box27034_11_gram305_left : Option (Grid 12) := box27034_11_gram305_leftRows.map Grid.ofRows
private theorem box27034_11_gram305_left_eq : splitChild? row27034Orientation.signs box27034_11_gram305_run0 0 0 4 6 (-139699185165479) false = box27034_11_gram305_left := by decide +kernel

private def box27034_11_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram305_run0 0 0 4 6 (-139699185165479) true).map Grid.toRows)
private def box27034_11_gram305_right : Option (Grid 12) := box27034_11_gram305_rightRows.map Grid.ofRows
private theorem box27034_11_gram305_right_eq : splitChild? row27034Orientation.signs box27034_11_gram305_run0 0 0 4 6 (-139699185165479) true = box27034_11_gram305_right := by decide +kernel

private def box27034_11_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram305_left.bind (run row27034Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27034_11_gram306_run0 : Option (Grid 12) := box27034_11_gram306_run0Rows.map Grid.ofRows
private theorem box27034_11_gram306_run0_eq : (box27034_11_gram305_left.bind (run row27034Orientation.signs 1 0x6041)) = box27034_11_gram306_run0 := by decide +kernel

private theorem box27034_11_gram306_run : box27034_11_gram305_left.bind (run row27034Orientation.signs 1 0x6041) = box27034_11_gram306_run0 :=
  box27034_11_gram306_run0_eq

def box27034_11_gram306 : Tree 12 := .close 1 0x6041
private theorem box27034_11_gram306_checked : box27034_11_gram306.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram305_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram306_run (by decide +kernel)

private def box27034_11_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram305_right.bind (run row27034Orientation.signs 5 0x42969231936491646340))).map Grid.toRows)
private def box27034_11_gram307_run0 : Option (Grid 12) := box27034_11_gram307_run0Rows.map Grid.ofRows
private theorem box27034_11_gram307_run0_eq : (box27034_11_gram305_right.bind (run row27034Orientation.signs 5 0x42969231936491646340)) = box27034_11_gram307_run0 := by decide +kernel

private theorem box27034_11_gram307_run : box27034_11_gram305_right.bind (run row27034Orientation.signs 5 0x42969231936491646340) = box27034_11_gram307_run0 :=
  box27034_11_gram307_run0_eq

def box27034_11_gram307 : Tree 12 := .close 5 0x42969231936491646340
private theorem box27034_11_gram307_checked : box27034_11_gram307.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram305_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram307_run (by decide +kernel)

def box27034_11_gram305 : Tree 12 := .split 10 0x3210423121b0b1403210b460b260216061406120 4 6 (-139699185165479) box27034_11_gram306 box27034_11_gram307
private theorem box27034_11_gram305_checked : box27034_11_gram305.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram301_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram305_run box27034_11_gram305_left_eq box27034_11_gram305_right_eq box27034_11_gram306_checked box27034_11_gram307_checked

def box27034_11_gram301 : Tree 12 := .split 0 0x0 0 6 (185380471069630) box27034_11_gram302 box27034_11_gram305
private theorem box27034_11_gram301_checked : box27034_11_gram301.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram300_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram301_run box27034_11_gram301_left_eq box27034_11_gram301_right_eq box27034_11_gram302_checked box27034_11_gram305_checked

private def box27034_11_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram300_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_11_gram308_run0 : Option (Grid 12) := box27034_11_gram308_run0Rows.map Grid.ofRows
private theorem box27034_11_gram308_run0_eq : (box27034_11_gram300_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_11_gram308_run0 := by decide +kernel

private theorem box27034_11_gram308_run : box27034_11_gram300_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_11_gram308_run0 :=
  box27034_11_gram308_run0_eq

private def box27034_11_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram308_run0 0 0 0 6 (185380471069630) false).map Grid.toRows)
private def box27034_11_gram308_left : Option (Grid 12) := box27034_11_gram308_leftRows.map Grid.ofRows
private theorem box27034_11_gram308_left_eq : splitChild? row27034Orientation.signs box27034_11_gram308_run0 0 0 0 6 (185380471069630) false = box27034_11_gram308_left := by decide +kernel

private def box27034_11_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram308_run0 0 0 0 6 (185380471069630) true).map Grid.toRows)
private def box27034_11_gram308_right : Option (Grid 12) := box27034_11_gram308_rightRows.map Grid.ofRows
private theorem box27034_11_gram308_right_eq : splitChild? row27034Orientation.signs box27034_11_gram308_run0 0 0 0 6 (185380471069630) true = box27034_11_gram308_right := by decide +kernel

private def box27034_11_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram308_left.bind (run row27034Orientation.signs 5 0xb310321021b0b120b260))).map Grid.toRows)
private def box27034_11_gram309_run0 : Option (Grid 12) := box27034_11_gram309_run0Rows.map Grid.ofRows
private theorem box27034_11_gram309_run0_eq : (box27034_11_gram308_left.bind (run row27034Orientation.signs 5 0xb310321021b0b120b260)) = box27034_11_gram309_run0 := by decide +kernel

private theorem box27034_11_gram309_run : box27034_11_gram308_left.bind (run row27034Orientation.signs 5 0xb310321021b0b120b260) = box27034_11_gram309_run0 :=
  box27034_11_gram309_run0_eq

private def box27034_11_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram309_run0 0 0 4 6 (-139699185165479) false).map Grid.toRows)
private def box27034_11_gram309_left : Option (Grid 12) := box27034_11_gram309_leftRows.map Grid.ofRows
private theorem box27034_11_gram309_left_eq : splitChild? row27034Orientation.signs box27034_11_gram309_run0 0 0 4 6 (-139699185165479) false = box27034_11_gram309_left := by decide +kernel

private def box27034_11_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram309_run0 0 0 4 6 (-139699185165479) true).map Grid.toRows)
private def box27034_11_gram309_right : Option (Grid 12) := box27034_11_gram309_rightRows.map Grid.ofRows
private theorem box27034_11_gram309_right_eq : splitChild? row27034Orientation.signs box27034_11_gram309_run0 0 0 4 6 (-139699185165479) true = box27034_11_gram309_right := by decide +kernel

private def box27034_11_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram309_left.bind (run row27034Orientation.signs 13 0x432132403210429692b3b963423121b0b140b496639493646340))).map Grid.toRows)
private def box27034_11_gram310_run0 : Option (Grid 12) := box27034_11_gram310_run0Rows.map Grid.ofRows
private theorem box27034_11_gram310_run0_eq : (box27034_11_gram309_left.bind (run row27034Orientation.signs 13 0x432132403210429692b3b963423121b0b140b496639493646340)) = box27034_11_gram310_run0 := by decide +kernel

private theorem box27034_11_gram310_run : box27034_11_gram309_left.bind (run row27034Orientation.signs 13 0x432132403210429692b3b963423121b0b140b496639493646340) = box27034_11_gram310_run0 :=
  box27034_11_gram310_run0_eq

def box27034_11_gram310 : Tree 12 := .close 13 0x432132403210429692b3b963423121b0b140b496639493646340
private theorem box27034_11_gram310_checked : box27034_11_gram310.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram309_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram310_run (by decide +kernel)

private def box27034_11_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram309_right.bind (run row27034Orientation.signs 8 0x429692b3b96342b0b4609364b4636340))).map Grid.toRows)
private def box27034_11_gram311_run0 : Option (Grid 12) := box27034_11_gram311_run0Rows.map Grid.ofRows
private theorem box27034_11_gram311_run0_eq : (box27034_11_gram309_right.bind (run row27034Orientation.signs 8 0x429692b3b96342b0b4609364b4636340)) = box27034_11_gram311_run0 := by decide +kernel

private theorem box27034_11_gram311_run : box27034_11_gram309_right.bind (run row27034Orientation.signs 8 0x429692b3b96342b0b4609364b4636340) = box27034_11_gram311_run0 :=
  box27034_11_gram311_run0_eq

def box27034_11_gram311 : Tree 12 := .close 8 0x429692b3b96342b0b4609364b4636340
private theorem box27034_11_gram311_checked : box27034_11_gram311.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram309_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram311_run (by decide +kernel)

def box27034_11_gram309 : Tree 12 := .split 5 0xb310321021b0b120b260 4 6 (-139699185165479) box27034_11_gram310 box27034_11_gram311
private theorem box27034_11_gram309_checked : box27034_11_gram309.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram308_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram309_run box27034_11_gram309_left_eq box27034_11_gram309_right_eq box27034_11_gram310_checked box27034_11_gram311_checked

private def box27034_11_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram308_right.bind (run row27034Orientation.signs 13 0x92b3b9634231b3103210936421b0b140b1206310b460b2606120))).map Grid.toRows)
private def box27034_11_gram312_run0 : Option (Grid 12) := box27034_11_gram312_run0Rows.map Grid.ofRows
private theorem box27034_11_gram312_run0_eq : (box27034_11_gram308_right.bind (run row27034Orientation.signs 13 0x92b3b9634231b3103210936421b0b140b1206310b460b2606120)) = box27034_11_gram312_run0 := by decide +kernel

private theorem box27034_11_gram312_run : box27034_11_gram308_right.bind (run row27034Orientation.signs 13 0x92b3b9634231b3103210936421b0b140b1206310b460b2606120) = box27034_11_gram312_run0 :=
  box27034_11_gram312_run0_eq

private def box27034_11_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram312_run0 0 0 4 6 (-139699185165479) false).map Grid.toRows)
private def box27034_11_gram312_left : Option (Grid 12) := box27034_11_gram312_leftRows.map Grid.ofRows
private theorem box27034_11_gram312_left_eq : splitChild? row27034Orientation.signs box27034_11_gram312_run0 0 0 4 6 (-139699185165479) false = box27034_11_gram312_left := by decide +kernel

private def box27034_11_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram312_run0 0 0 4 6 (-139699185165479) true).map Grid.toRows)
private def box27034_11_gram312_right : Option (Grid 12) := box27034_11_gram312_rightRows.map Grid.ofRows
private theorem box27034_11_gram312_right_eq : splitChild? row27034Orientation.signs box27034_11_gram312_run0 0 0 4 6 (-139699185165479) true = box27034_11_gram312_right := by decide +kernel

private def box27034_11_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram312_left.bind (run row27034Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27034_11_gram313_run0 : Option (Grid 12) := box27034_11_gram313_run0Rows.map Grid.ofRows
private theorem box27034_11_gram313_run0_eq : (box27034_11_gram312_left.bind (run row27034Orientation.signs 1 0x6041)) = box27034_11_gram313_run0 := by decide +kernel

private theorem box27034_11_gram313_run : box27034_11_gram312_left.bind (run row27034Orientation.signs 1 0x6041) = box27034_11_gram313_run0 :=
  box27034_11_gram313_run0_eq

def box27034_11_gram313 : Tree 12 := .close 1 0x6041
private theorem box27034_11_gram313_checked : box27034_11_gram313.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram312_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram313_run (by decide +kernel)

private def box27034_11_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram312_right.bind (run row27034Orientation.signs 7 0x4296923142312140429693649164))).map Grid.toRows)
private def box27034_11_gram314_run0 : Option (Grid 12) := box27034_11_gram314_run0Rows.map Grid.ofRows
private theorem box27034_11_gram314_run0_eq : (box27034_11_gram312_right.bind (run row27034Orientation.signs 7 0x4296923142312140429693649164)) = box27034_11_gram314_run0 := by decide +kernel

private theorem box27034_11_gram314_run : box27034_11_gram312_right.bind (run row27034Orientation.signs 7 0x4296923142312140429693649164) = box27034_11_gram314_run0 :=
  box27034_11_gram314_run0_eq

def box27034_11_gram314 : Tree 12 := .close 7 0x4296923142312140429693649164
private theorem box27034_11_gram314_checked : box27034_11_gram314.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram312_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram314_run (by decide +kernel)

def box27034_11_gram312 : Tree 12 := .split 13 0x92b3b9634231b3103210936421b0b140b1206310b460b2606120 4 6 (-139699185165479) box27034_11_gram313 box27034_11_gram314
private theorem box27034_11_gram312_checked : box27034_11_gram312.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram308_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram312_run box27034_11_gram312_left_eq box27034_11_gram312_right_eq box27034_11_gram313_checked box27034_11_gram314_checked

def box27034_11_gram308 : Tree 12 := .split 1 0xb130 0 6 (185380471069630) box27034_11_gram309 box27034_11_gram312
private theorem box27034_11_gram308_checked : box27034_11_gram308.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram300_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram308_run box27034_11_gram308_left_eq box27034_11_gram308_right_eq box27034_11_gram309_checked box27034_11_gram312_checked

def box27034_11_gram300 : Tree 12 := .split 0 0x0 0 11 (91259811462814) box27034_11_gram301 box27034_11_gram308
private theorem box27034_11_gram300_checked : box27034_11_gram300.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram298_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram300_run box27034_11_gram300_left_eq box27034_11_gram300_right_eq box27034_11_gram301_checked box27034_11_gram308_checked

def box27034_11_gram298 : Tree 12 := .split 3 0x426161406120 4 6 (-162539828117555) box27034_11_gram299 box27034_11_gram300
private theorem box27034_11_gram298_checked : box27034_11_gram298.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram268_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram298_run box27034_11_gram298_left_eq box27034_11_gram298_right_eq box27034_11_gram299_checked box27034_11_gram300_checked

def box27034_11_gram268 : Tree 12 := .split 0 0x0 0 6 (162539828117554) box27034_11_gram269 box27034_11_gram298
private theorem box27034_11_gram268_checked : box27034_11_gram268.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram236_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram268_run box27034_11_gram268_left_eq box27034_11_gram268_right_eq box27034_11_gram269_checked box27034_11_gram298_checked

def box27034_11_gram236 : Tree 12 := .split 2 0xb4966394 0 11 (67867550951036) box27034_11_gram237 box27034_11_gram268
theorem box27034_11_gram236_checked : box27034_11_gram236.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram235_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram236_run box27034_11_gram236_left_eq box27034_11_gram236_right_eq box27034_11_gram237_checked box27034_11_gram268_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
