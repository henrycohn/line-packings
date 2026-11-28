module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box09.Bounds

/-! # Gram checks for row 27034 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_9_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram219_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_9_gram220_run0 : Option (Grid 12) := box27034_9_gram220_run0Rows.map Grid.ofRows
private theorem box27034_9_gram220_run0_eq : (box27034_9_gram219_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_9_gram220_run0 := by decide +kernel

private theorem box27034_9_gram220_run : box27034_9_gram219_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_9_gram220_run0 :=
  box27034_9_gram220_run0_eq

private def box27034_9_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram220_run0 0 0 0 11 (66498250251276) false).map Grid.toRows)
private def box27034_9_gram220_left : Option (Grid 12) := box27034_9_gram220_leftRows.map Grid.ofRows
private theorem box27034_9_gram220_left_eq : splitChild? row27034Orientation.signs box27034_9_gram220_run0 0 0 0 11 (66498250251276) false = box27034_9_gram220_left := by decide +kernel

private def box27034_9_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram220_run0 0 0 0 11 (66498250251276) true).map Grid.toRows)
private def box27034_9_gram220_right : Option (Grid 12) := box27034_9_gram220_rightRows.map Grid.ofRows
private theorem box27034_9_gram220_right_eq : splitChild? row27034Orientation.signs box27034_9_gram220_run0 0 0 0 11 (66498250251276) true = box27034_9_gram220_right := by decide +kernel

private theorem box27034_9_gram221_run : box27034_9_gram220_left.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram220_left :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram220_left

private def box27034_9_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram220_left 0 0 0 6 (161441033371359) false).map Grid.toRows)
private def box27034_9_gram221_left : Option (Grid 12) := box27034_9_gram221_leftRows.map Grid.ofRows
private theorem box27034_9_gram221_left_eq : splitChild? row27034Orientation.signs box27034_9_gram220_left 0 0 0 6 (161441033371359) false = box27034_9_gram221_left := by decide +kernel

private def box27034_9_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram220_left 0 0 0 6 (161441033371359) true).map Grid.toRows)
private def box27034_9_gram221_right : Option (Grid 12) := box27034_9_gram221_rightRows.map Grid.ofRows
private theorem box27034_9_gram221_right_eq : splitChild? row27034Orientation.signs box27034_9_gram220_left 0 0 0 6 (161441033371359) true = box27034_9_gram221_right := by decide +kernel

private def box27034_9_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram221_left.bind (run row27034Orientation.signs 1 0x9062))).map Grid.toRows)
private def box27034_9_gram222_run0 : Option (Grid 12) := box27034_9_gram222_run0Rows.map Grid.ofRows
private theorem box27034_9_gram222_run0_eq : (box27034_9_gram221_left.bind (run row27034Orientation.signs 1 0x9062)) = box27034_9_gram222_run0 := by decide +kernel

private theorem box27034_9_gram222_run : box27034_9_gram221_left.bind (run row27034Orientation.signs 1 0x9062) = box27034_9_gram222_run0 :=
  box27034_9_gram222_run0_eq

private def box27034_9_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram222_run0 0 0 4 6 (-161441033371360) false).map Grid.toRows)
private def box27034_9_gram222_left : Option (Grid 12) := box27034_9_gram222_leftRows.map Grid.ofRows
private theorem box27034_9_gram222_left_eq : splitChild? row27034Orientation.signs box27034_9_gram222_run0 0 0 4 6 (-161441033371360) false = box27034_9_gram222_left := by decide +kernel

private def box27034_9_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram222_run0 0 0 4 6 (-161441033371360) true).map Grid.toRows)
private def box27034_9_gram222_right : Option (Grid 12) := box27034_9_gram222_rightRows.map Grid.ofRows
private theorem box27034_9_gram222_right_eq : splitChild? row27034Orientation.signs box27034_9_gram222_run0 0 0 4 6 (-161441033371360) true = box27034_9_gram222_right := by decide +kernel

private def box27034_9_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram222_left.bind (run row27034Orientation.signs 4 0x9364b49663946340))).map Grid.toRows)
private def box27034_9_gram223_run0 : Option (Grid 12) := box27034_9_gram223_run0Rows.map Grid.ofRows
private theorem box27034_9_gram223_run0_eq : (box27034_9_gram222_left.bind (run row27034Orientation.signs 4 0x9364b49663946340)) = box27034_9_gram223_run0 := by decide +kernel

private theorem box27034_9_gram223_run : box27034_9_gram222_left.bind (run row27034Orientation.signs 4 0x9364b49663946340) = box27034_9_gram223_run0 :=
  box27034_9_gram223_run0_eq

private def box27034_9_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram223_run0 0 0 0 11 (43000918258515) false).map Grid.toRows)
private def box27034_9_gram223_left : Option (Grid 12) := box27034_9_gram223_leftRows.map Grid.ofRows
private theorem box27034_9_gram223_left_eq : splitChild? row27034Orientation.signs box27034_9_gram223_run0 0 0 0 11 (43000918258515) false = box27034_9_gram223_left := by decide +kernel

private def box27034_9_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram223_run0 0 0 0 11 (43000918258515) true).map Grid.toRows)
private def box27034_9_gram223_right : Option (Grid 12) := box27034_9_gram223_rightRows.map Grid.ofRows
private theorem box27034_9_gram223_right_eq : splitChild? row27034Orientation.signs box27034_9_gram223_run0 0 0 0 11 (43000918258515) true = box27034_9_gram223_right := by decide +kernel

private def box27034_9_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram223_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_9_gram224_run0 : Option (Grid 12) := box27034_9_gram224_run0Rows.map Grid.ofRows
private theorem box27034_9_gram224_run0_eq : (box27034_9_gram223_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_9_gram224_run0 := by decide +kernel

private theorem box27034_9_gram224_run : box27034_9_gram223_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_9_gram224_run0 :=
  box27034_9_gram224_run0_eq

private def box27034_9_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram224_run0 0 0 0 6 (138420428953118) false).map Grid.toRows)
private def box27034_9_gram224_left : Option (Grid 12) := box27034_9_gram224_leftRows.map Grid.ofRows
private theorem box27034_9_gram224_left_eq : splitChild? row27034Orientation.signs box27034_9_gram224_run0 0 0 0 6 (138420428953118) false = box27034_9_gram224_left := by decide +kernel

private def box27034_9_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram224_run0 0 0 0 6 (138420428953118) true).map Grid.toRows)
private def box27034_9_gram224_right : Option (Grid 12) := box27034_9_gram224_rightRows.map Grid.ofRows
private theorem box27034_9_gram224_right_eq : splitChild? row27034Orientation.signs box27034_9_gram224_run0 0 0 0 6 (138420428953118) true = box27034_9_gram224_right := by decide +kernel

private def box27034_9_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram224_left.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_9_gram225_run0 : Option (Grid 12) := box27034_9_gram225_run0Rows.map Grid.ofRows
private theorem box27034_9_gram225_run0_eq : (box27034_9_gram224_left.bind (run row27034Orientation.signs 1 0xb260)) = box27034_9_gram225_run0 := by decide +kernel

private theorem box27034_9_gram225_run : box27034_9_gram224_left.bind (run row27034Orientation.signs 1 0xb260) = box27034_9_gram225_run0 :=
  box27034_9_gram225_run0_eq

private def box27034_9_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram225_run0 0 0 4 6 (-184461637789601) false).map Grid.toRows)
private def box27034_9_gram225_left : Option (Grid 12) := box27034_9_gram225_leftRows.map Grid.ofRows
private theorem box27034_9_gram225_left_eq : splitChild? row27034Orientation.signs box27034_9_gram225_run0 0 0 4 6 (-184461637789601) false = box27034_9_gram225_left := by decide +kernel

private def box27034_9_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram225_run0 0 0 4 6 (-184461637789601) true).map Grid.toRows)
private def box27034_9_gram225_right : Option (Grid 12) := box27034_9_gram225_rightRows.map Grid.ofRows
private theorem box27034_9_gram225_right_eq : splitChild? row27034Orientation.signs box27034_9_gram225_run0 0 0 4 6 (-184461637789601) true = box27034_9_gram225_right := by decide +kernel

private def box27034_9_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram225_left.bind (run row27034Orientation.signs 5 0xb094906292b6b964b460))).map Grid.toRows)
private def box27034_9_gram226_run0 : Option (Grid 12) := box27034_9_gram226_run0Rows.map Grid.ofRows
private theorem box27034_9_gram226_run0_eq : (box27034_9_gram225_left.bind (run row27034Orientation.signs 5 0xb094906292b6b964b460)) = box27034_9_gram226_run0 := by decide +kernel

private theorem box27034_9_gram226_run : box27034_9_gram225_left.bind (run row27034Orientation.signs 5 0xb094906292b6b964b460) = box27034_9_gram226_run0 :=
  box27034_9_gram226_run0_eq

def box27034_9_gram226 : Tree 12 := .close 5 0xb094906292b6b964b460
private theorem box27034_9_gram226_checked : box27034_9_gram226.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram225_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram226_run (by decide +kernel)

private def box27034_9_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram225_right.bind (run row27034Orientation.signs 9 0x9064906292b0b96090b4b9649063b4606340))).map Grid.toRows)
private def box27034_9_gram227_run0 : Option (Grid 12) := box27034_9_gram227_run0Rows.map Grid.ofRows
private theorem box27034_9_gram227_run0_eq : (box27034_9_gram225_right.bind (run row27034Orientation.signs 9 0x9064906292b0b96090b4b9649063b4606340)) = box27034_9_gram227_run0 := by decide +kernel

private theorem box27034_9_gram227_run : box27034_9_gram225_right.bind (run row27034Orientation.signs 9 0x9064906292b0b96090b4b9649063b4606340) = box27034_9_gram227_run0 :=
  box27034_9_gram227_run0_eq

def box27034_9_gram227 : Tree 12 := .close 9 0x9064906292b0b96090b4b9649063b4606340
private theorem box27034_9_gram227_checked : box27034_9_gram227.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram225_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram227_run (by decide +kernel)

def box27034_9_gram225 : Tree 12 := .split 1 0xb260 4 6 (-184461637789601) box27034_9_gram226 box27034_9_gram227
private theorem box27034_9_gram225_checked : box27034_9_gram225.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram224_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram225_run box27034_9_gram225_left_eq box27034_9_gram225_right_eq box27034_9_gram226_checked box27034_9_gram227_checked

private def box27034_9_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram224_right.bind (run row27034Orientation.signs 10 0xb240429692b0906292b690b4b9649063b460b260))).map Grid.toRows)
private def box27034_9_gram228_run0 : Option (Grid 12) := box27034_9_gram228_run0Rows.map Grid.ofRows
private theorem box27034_9_gram228_run0_eq : (box27034_9_gram224_right.bind (run row27034Orientation.signs 10 0xb240429692b0906292b690b4b9649063b460b260)) = box27034_9_gram228_run0 := by decide +kernel

private theorem box27034_9_gram228_run : box27034_9_gram224_right.bind (run row27034Orientation.signs 10 0xb240429692b0906292b690b4b9649063b460b260) = box27034_9_gram228_run0 :=
  box27034_9_gram228_run0_eq

def box27034_9_gram228 : Tree 12 := .close 10 0xb240429692b0906292b690b4b9649063b460b260
private theorem box27034_9_gram228_checked : box27034_9_gram228.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram224_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram228_run (by decide +kernel)

def box27034_9_gram224 : Tree 12 := .split 1 0xb410 0 6 (138420428953118) box27034_9_gram225 box27034_9_gram228
private theorem box27034_9_gram224_checked : box27034_9_gram224.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram223_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram224_run box27034_9_gram224_left_eq box27034_9_gram224_right_eq box27034_9_gram225_checked box27034_9_gram228_checked

private def box27034_9_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram223_right.bind (run row27034Orientation.signs 3 0xb310b140b410))).map Grid.toRows)
private def box27034_9_gram229_run0 : Option (Grid 12) := box27034_9_gram229_run0Rows.map Grid.ofRows
private theorem box27034_9_gram229_run0_eq : (box27034_9_gram223_right.bind (run row27034Orientation.signs 3 0xb310b140b410)) = box27034_9_gram229_run0 := by decide +kernel

private theorem box27034_9_gram229_run : box27034_9_gram223_right.bind (run row27034Orientation.signs 3 0xb310b140b410) = box27034_9_gram229_run0 :=
  box27034_9_gram229_run0_eq

private def box27034_9_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram229_run0 0 0 0 6 (138420428953118) false).map Grid.toRows)
private def box27034_9_gram229_left : Option (Grid 12) := box27034_9_gram229_leftRows.map Grid.ofRows
private theorem box27034_9_gram229_left_eq : splitChild? row27034Orientation.signs box27034_9_gram229_run0 0 0 0 6 (138420428953118) false = box27034_9_gram229_left := by decide +kernel

private def box27034_9_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram229_run0 0 0 0 6 (138420428953118) true).map Grid.toRows)
private def box27034_9_gram229_right : Option (Grid 12) := box27034_9_gram229_rightRows.map Grid.ofRows
private theorem box27034_9_gram229_right_eq : splitChild? row27034Orientation.signs box27034_9_gram229_run0 0 0 0 6 (138420428953118) true = box27034_9_gram229_right := by decide +kernel

private def box27034_9_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram229_left.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_9_gram230_run0 : Option (Grid 12) := box27034_9_gram230_run0Rows.map Grid.ofRows
private theorem box27034_9_gram230_run0_eq : (box27034_9_gram229_left.bind (run row27034Orientation.signs 1 0xb260)) = box27034_9_gram230_run0 := by decide +kernel

private theorem box27034_9_gram230_run : box27034_9_gram229_left.bind (run row27034Orientation.signs 1 0xb260) = box27034_9_gram230_run0 :=
  box27034_9_gram230_run0_eq

private def box27034_9_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram230_run0 0 0 4 6 (-184461637789601) false).map Grid.toRows)
private def box27034_9_gram230_left : Option (Grid 12) := box27034_9_gram230_leftRows.map Grid.ofRows
private theorem box27034_9_gram230_left_eq : splitChild? row27034Orientation.signs box27034_9_gram230_run0 0 0 4 6 (-184461637789601) false = box27034_9_gram230_left := by decide +kernel

private def box27034_9_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram230_run0 0 0 4 6 (-184461637789601) true).map Grid.toRows)
private def box27034_9_gram230_right : Option (Grid 12) := box27034_9_gram230_rightRows.map Grid.ofRows
private theorem box27034_9_gram230_right_eq : splitChild? row27034Orientation.signs box27034_9_gram230_run0 0 0 4 6 (-184461637789601) true = box27034_9_gram230_right := by decide +kernel

private def box27034_9_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram230_left.bind (run row27034Orientation.signs 13 0x3194916292b090b4b9639063906221b0b140b496639463406140))).map Grid.toRows)
private def box27034_9_gram231_run0 : Option (Grid 12) := box27034_9_gram231_run0Rows.map Grid.ofRows
private theorem box27034_9_gram231_run0_eq : (box27034_9_gram230_left.bind (run row27034Orientation.signs 13 0x3194916292b090b4b9639063906221b0b140b496639463406140)) = box27034_9_gram231_run0 := by decide +kernel

private theorem box27034_9_gram231_run : box27034_9_gram230_left.bind (run row27034Orientation.signs 13 0x3194916292b090b4b9639063906221b0b140b496639463406140) = box27034_9_gram231_run0 :=
  box27034_9_gram231_run0_eq

def box27034_9_gram231 : Tree 12 := .close 13 0x3194916292b090b4b9639063906221b0b140b496639463406140
private theorem box27034_9_gram231_checked : box27034_9_gram231.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram230_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram231_run (by decide +kernel)

private def box27034_9_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram230_right.bind (run row27034Orientation.signs 6 0x906292b090b4b9649063b460))).map Grid.toRows)
private def box27034_9_gram232_run0 : Option (Grid 12) := box27034_9_gram232_run0Rows.map Grid.ofRows
private theorem box27034_9_gram232_run0_eq : (box27034_9_gram230_right.bind (run row27034Orientation.signs 6 0x906292b090b4b9649063b460)) = box27034_9_gram232_run0 := by decide +kernel

private theorem box27034_9_gram232_run : box27034_9_gram230_right.bind (run row27034Orientation.signs 6 0x906292b090b4b9649063b460) = box27034_9_gram232_run0 :=
  box27034_9_gram232_run0_eq

def box27034_9_gram232 : Tree 12 := .close 6 0x906292b090b4b9649063b460
private theorem box27034_9_gram232_checked : box27034_9_gram232.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram230_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram232_run (by decide +kernel)

def box27034_9_gram230 : Tree 12 := .split 1 0xb260 4 6 (-184461637789601) box27034_9_gram231 box27034_9_gram232
private theorem box27034_9_gram230_checked : box27034_9_gram230.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram229_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram230_run box27034_9_gram230_left_eq box27034_9_gram230_right_eq box27034_9_gram231_checked box27034_9_gram232_checked

private def box27034_9_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram229_right.bind (run row27034Orientation.signs 21 0x32403210429692b43241423121b0b140b420429692b0321090b6b963906221b092b69364b963b2606340))).map Grid.toRows)
private def box27034_9_gram233_run0 : Option (Grid 12) := box27034_9_gram233_run0Rows.map Grid.ofRows
private theorem box27034_9_gram233_run0_eq : (box27034_9_gram229_right.bind (run row27034Orientation.signs 21 0x32403210429692b43241423121b0b140b420429692b0321090b6b963906221b092b69364b963b2606340)) = box27034_9_gram233_run0 := by decide +kernel

private theorem box27034_9_gram233_run : box27034_9_gram229_right.bind (run row27034Orientation.signs 21 0x32403210429692b43241423121b0b140b420429692b0321090b6b963906221b092b69364b963b2606340) = box27034_9_gram233_run0 :=
  box27034_9_gram233_run0_eq

def box27034_9_gram233 : Tree 12 := .close 21 0x32403210429692b43241423121b0b140b420429692b0321090b6b963906221b092b69364b963b2606340
private theorem box27034_9_gram233_checked : box27034_9_gram233.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram229_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram233_run (by decide +kernel)

def box27034_9_gram229 : Tree 12 := .split 3 0xb310b140b410 0 6 (138420428953118) box27034_9_gram230 box27034_9_gram233
private theorem box27034_9_gram229_checked : box27034_9_gram229.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram223_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram229_run box27034_9_gram229_left_eq box27034_9_gram229_right_eq box27034_9_gram230_checked box27034_9_gram233_checked

def box27034_9_gram223 : Tree 12 := .split 4 0x9364b49663946340 0 11 (43000918258515) box27034_9_gram224 box27034_9_gram229
private theorem box27034_9_gram223_checked : box27034_9_gram223.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram222_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram223_run box27034_9_gram223_left_eq box27034_9_gram223_right_eq box27034_9_gram224_checked box27034_9_gram229_checked

private theorem box27034_9_gram234_run : box27034_9_gram222_right.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram222_right :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram222_right

private def box27034_9_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram222_right 0 0 0 11 (43000918258515) false).map Grid.toRows)
private def box27034_9_gram234_left : Option (Grid 12) := box27034_9_gram234_leftRows.map Grid.ofRows
private theorem box27034_9_gram234_left_eq : splitChild? row27034Orientation.signs box27034_9_gram222_right 0 0 0 11 (43000918258515) false = box27034_9_gram234_left := by decide +kernel

private def box27034_9_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram222_right 0 0 0 11 (43000918258515) true).map Grid.toRows)
private def box27034_9_gram234_right : Option (Grid 12) := box27034_9_gram234_rightRows.map Grid.ofRows
private theorem box27034_9_gram234_right_eq : splitChild? row27034Orientation.signs box27034_9_gram222_right 0 0 0 11 (43000918258515) true = box27034_9_gram234_right := by decide +kernel

private def box27034_9_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram234_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_9_gram235_run0 : Option (Grid 12) := box27034_9_gram235_run0Rows.map Grid.ofRows
private theorem box27034_9_gram235_run0_eq : (box27034_9_gram234_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_9_gram235_run0 := by decide +kernel

private theorem box27034_9_gram235_run : box27034_9_gram234_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_9_gram235_run0 :=
  box27034_9_gram235_run0_eq

private def box27034_9_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram235_run0 0 0 0 6 (138420428953118) false).map Grid.toRows)
private def box27034_9_gram235_left : Option (Grid 12) := box27034_9_gram235_leftRows.map Grid.ofRows
private theorem box27034_9_gram235_left_eq : splitChild? row27034Orientation.signs box27034_9_gram235_run0 0 0 0 6 (138420428953118) false = box27034_9_gram235_left := by decide +kernel

private def box27034_9_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram235_run0 0 0 0 6 (138420428953118) true).map Grid.toRows)
private def box27034_9_gram235_right : Option (Grid 12) := box27034_9_gram235_rightRows.map Grid.ofRows
private theorem box27034_9_gram235_right_eq : splitChild? row27034Orientation.signs box27034_9_gram235_run0 0 0 0 6 (138420428953118) true = box27034_9_gram235_right := by decide +kernel

private def box27034_9_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram235_left.bind (run row27034Orientation.signs 14 0x429692b3b96393646340631061b0b3403240b14042b0b460b2606140))).map Grid.toRows)
private def box27034_9_gram236_run0 : Option (Grid 12) := box27034_9_gram236_run0Rows.map Grid.ofRows
private theorem box27034_9_gram236_run0_eq : (box27034_9_gram235_left.bind (run row27034Orientation.signs 14 0x429692b3b96393646340631061b0b3403240b14042b0b460b2606140)) = box27034_9_gram236_run0 := by decide +kernel

private theorem box27034_9_gram236_run : box27034_9_gram235_left.bind (run row27034Orientation.signs 14 0x429692b3b96393646340631061b0b3403240b14042b0b460b2606140) = box27034_9_gram236_run0 :=
  box27034_9_gram236_run0_eq

def box27034_9_gram236 : Tree 12 := .close 14 0x429692b3b96393646340631061b0b3403240b14042b0b460b2606140
private theorem box27034_9_gram236_checked : box27034_9_gram236.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram235_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram236_run (by decide +kernel)

private def box27034_9_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram235_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_9_gram237_run0 : Option (Grid 12) := box27034_9_gram237_run0Rows.map Grid.ofRows
private theorem box27034_9_gram237_run0_eq : (box27034_9_gram235_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_9_gram237_run0 := by decide +kernel

private theorem box27034_9_gram237_run : box27034_9_gram235_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_9_gram237_run0 :=
  box27034_9_gram237_run0_eq

private def box27034_9_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram237_run0 0 0 4 6 (-138420428953119) false).map Grid.toRows)
private def box27034_9_gram237_left : Option (Grid 12) := box27034_9_gram237_leftRows.map Grid.ofRows
private theorem box27034_9_gram237_left_eq : splitChild? row27034Orientation.signs box27034_9_gram237_run0 0 0 4 6 (-138420428953119) false = box27034_9_gram237_left := by decide +kernel

private def box27034_9_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram237_run0 0 0 4 6 (-138420428953119) true).map Grid.toRows)
private def box27034_9_gram237_right : Option (Grid 12) := box27034_9_gram237_rightRows.map Grid.ofRows
private theorem box27034_9_gram237_right_eq : splitChild? row27034Orientation.signs box27034_9_gram237_run0 0 0 4 6 (-138420428953119) true = box27034_9_gram237_right := by decide +kernel

private def box27034_9_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram237_left.bind (run row27034Orientation.signs 8 0xb0949064906292b092b690b6b964b460))).map Grid.toRows)
private def box27034_9_gram238_run0 : Option (Grid 12) := box27034_9_gram238_run0Rows.map Grid.ofRows
private theorem box27034_9_gram238_run0_eq : (box27034_9_gram237_left.bind (run row27034Orientation.signs 8 0xb0949064906292b092b690b6b964b460)) = box27034_9_gram238_run0 := by decide +kernel

private theorem box27034_9_gram238_run : box27034_9_gram237_left.bind (run row27034Orientation.signs 8 0xb0949064906292b092b690b6b964b460) = box27034_9_gram238_run0 :=
  box27034_9_gram238_run0_eq

def box27034_9_gram238 : Tree 12 := .close 8 0xb0949064906292b092b690b6b964b460
private theorem box27034_9_gram238_checked : box27034_9_gram238.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram237_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram238_run (by decide +kernel)

private def box27034_9_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram237_right.bind (run row27034Orientation.signs 7 0x9064906292b690b4b9649064b460))).map Grid.toRows)
private def box27034_9_gram239_run0 : Option (Grid 12) := box27034_9_gram239_run0Rows.map Grid.ofRows
private theorem box27034_9_gram239_run0_eq : (box27034_9_gram237_right.bind (run row27034Orientation.signs 7 0x9064906292b690b4b9649064b460)) = box27034_9_gram239_run0 := by decide +kernel

private theorem box27034_9_gram239_run : box27034_9_gram237_right.bind (run row27034Orientation.signs 7 0x9064906292b690b4b9649064b460) = box27034_9_gram239_run0 :=
  box27034_9_gram239_run0_eq

def box27034_9_gram239 : Tree 12 := .close 7 0x9064906292b690b4b9649064b460
private theorem box27034_9_gram239_checked : box27034_9_gram239.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram237_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram239_run (by decide +kernel)

def box27034_9_gram237 : Tree 12 := .split 1 0xb260 4 6 (-138420428953119) box27034_9_gram238 box27034_9_gram239
private theorem box27034_9_gram237_checked : box27034_9_gram237.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram235_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram237_run box27034_9_gram237_left_eq box27034_9_gram237_right_eq box27034_9_gram238_checked box27034_9_gram239_checked

def box27034_9_gram235 : Tree 12 := .split 1 0xb410 0 6 (138420428953118) box27034_9_gram236 box27034_9_gram237
private theorem box27034_9_gram235_checked : box27034_9_gram235.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram234_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram235_run box27034_9_gram235_left_eq box27034_9_gram235_right_eq box27034_9_gram236_checked box27034_9_gram237_checked

private def box27034_9_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram234_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_9_gram240_run0 : Option (Grid 12) := box27034_9_gram240_run0Rows.map Grid.ofRows
private theorem box27034_9_gram240_run0_eq : (box27034_9_gram234_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_9_gram240_run0 := by decide +kernel

private theorem box27034_9_gram240_run : box27034_9_gram234_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_9_gram240_run0 :=
  box27034_9_gram240_run0_eq

private def box27034_9_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram240_run0 0 0 0 6 (138420428953118) false).map Grid.toRows)
private def box27034_9_gram240_left : Option (Grid 12) := box27034_9_gram240_leftRows.map Grid.ofRows
private theorem box27034_9_gram240_left_eq : splitChild? row27034Orientation.signs box27034_9_gram240_run0 0 0 0 6 (138420428953118) false = box27034_9_gram240_left := by decide +kernel

private def box27034_9_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram240_run0 0 0 0 6 (138420428953118) true).map Grid.toRows)
private def box27034_9_gram240_right : Option (Grid 12) := box27034_9_gram240_rightRows.map Grid.ofRows
private theorem box27034_9_gram240_right_eq : splitChild? row27034Orientation.signs box27034_9_gram240_run0 0 0 0 6 (138420428953118) true = box27034_9_gram240_right := by decide +kernel

private def box27034_9_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram240_left.bind (run row27034Orientation.signs 16 0x429692b3b96363406310936461b0b3403240b140631042b0b460b26063406140))).map Grid.toRows)
private def box27034_9_gram241_run0 : Option (Grid 12) := box27034_9_gram241_run0Rows.map Grid.ofRows
private theorem box27034_9_gram241_run0_eq : (box27034_9_gram240_left.bind (run row27034Orientation.signs 16 0x429692b3b96363406310936461b0b3403240b140631042b0b460b26063406140)) = box27034_9_gram241_run0 := by decide +kernel

private theorem box27034_9_gram241_run : box27034_9_gram240_left.bind (run row27034Orientation.signs 16 0x429692b3b96363406310936461b0b3403240b140631042b0b460b26063406140) = box27034_9_gram241_run0 :=
  box27034_9_gram241_run0_eq

def box27034_9_gram241 : Tree 12 := .close 16 0x429692b3b96363406310936461b0b3403240b140631042b0b460b26063406140
private theorem box27034_9_gram241_checked : box27034_9_gram241.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram240_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram241_run (by decide +kernel)

private def box27034_9_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram240_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_9_gram242_run0 : Option (Grid 12) := box27034_9_gram242_run0Rows.map Grid.ofRows
private theorem box27034_9_gram242_run0_eq : (box27034_9_gram240_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_9_gram242_run0 := by decide +kernel

private theorem box27034_9_gram242_run : box27034_9_gram240_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_9_gram242_run0 :=
  box27034_9_gram242_run0_eq

private def box27034_9_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram242_run0 0 0 4 6 (-138420428953119) false).map Grid.toRows)
private def box27034_9_gram242_left : Option (Grid 12) := box27034_9_gram242_leftRows.map Grid.ofRows
private theorem box27034_9_gram242_left_eq : splitChild? row27034Orientation.signs box27034_9_gram242_run0 0 0 4 6 (-138420428953119) false = box27034_9_gram242_left := by decide +kernel

private def box27034_9_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram242_run0 0 0 4 6 (-138420428953119) true).map Grid.toRows)
private def box27034_9_gram242_right : Option (Grid 12) := box27034_9_gram242_rightRows.map Grid.ofRows
private theorem box27034_9_gram242_right_eq : splitChild? row27034Orientation.signs box27034_9_gram242_run0 0 0 4 6 (-138420428953119) true = box27034_9_gram242_right := by decide +kernel

private def box27034_9_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram242_left.bind (run row27034Orientation.signs 5 0x429692b6b96442b0b460))).map Grid.toRows)
private def box27034_9_gram243_run0 : Option (Grid 12) := box27034_9_gram243_run0Rows.map Grid.ofRows
private theorem box27034_9_gram243_run0_eq : (box27034_9_gram242_left.bind (run row27034Orientation.signs 5 0x429692b6b96442b0b460)) = box27034_9_gram243_run0 := by decide +kernel

private theorem box27034_9_gram243_run : box27034_9_gram242_left.bind (run row27034Orientation.signs 5 0x429692b6b96442b0b460) = box27034_9_gram243_run0 :=
  box27034_9_gram243_run0_eq

def box27034_9_gram243 : Tree 12 := .close 5 0x429692b6b96442b0b460
private theorem box27034_9_gram243_checked : box27034_9_gram243.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram242_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram243_run (by decide +kernel)

private def box27034_9_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram242_right.bind (run row27034Orientation.signs 4 0x4296926442b0b460))).map Grid.toRows)
private def box27034_9_gram244_run0 : Option (Grid 12) := box27034_9_gram244_run0Rows.map Grid.ofRows
private theorem box27034_9_gram244_run0_eq : (box27034_9_gram242_right.bind (run row27034Orientation.signs 4 0x4296926442b0b460)) = box27034_9_gram244_run0 := by decide +kernel

private theorem box27034_9_gram244_run : box27034_9_gram242_right.bind (run row27034Orientation.signs 4 0x4296926442b0b460) = box27034_9_gram244_run0 :=
  box27034_9_gram244_run0_eq

def box27034_9_gram244 : Tree 12 := .close 4 0x4296926442b0b460
private theorem box27034_9_gram244_checked : box27034_9_gram244.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram242_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram244_run (by decide +kernel)

def box27034_9_gram242 : Tree 12 := .split 1 0xb260 4 6 (-138420428953119) box27034_9_gram243 box27034_9_gram244
private theorem box27034_9_gram242_checked : box27034_9_gram242.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram240_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram242_run box27034_9_gram242_left_eq box27034_9_gram242_right_eq box27034_9_gram243_checked box27034_9_gram244_checked

def box27034_9_gram240 : Tree 12 := .split 1 0xb410 0 6 (138420428953118) box27034_9_gram241 box27034_9_gram242
private theorem box27034_9_gram240_checked : box27034_9_gram240.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram234_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram240_run box27034_9_gram240_left_eq box27034_9_gram240_right_eq box27034_9_gram241_checked box27034_9_gram242_checked

def box27034_9_gram234 : Tree 12 := .split 0 0x0 0 11 (43000918258515) box27034_9_gram235 box27034_9_gram240
private theorem box27034_9_gram234_checked : box27034_9_gram234.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram222_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram234_run box27034_9_gram234_left_eq box27034_9_gram234_right_eq box27034_9_gram235_checked box27034_9_gram240_checked

def box27034_9_gram222 : Tree 12 := .split 1 0x9062 4 6 (-161441033371360) box27034_9_gram223 box27034_9_gram234
private theorem box27034_9_gram222_checked : box27034_9_gram222.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram221_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram222_run box27034_9_gram222_left_eq box27034_9_gram222_right_eq box27034_9_gram223_checked box27034_9_gram234_checked

private def box27034_9_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram221_right.bind (run row27034Orientation.signs 7 0xb14032104261b460216061406120))).map Grid.toRows)
private def box27034_9_gram245_run0 : Option (Grid 12) := box27034_9_gram245_run0Rows.map Grid.ofRows
private theorem box27034_9_gram245_run0_eq : (box27034_9_gram221_right.bind (run row27034Orientation.signs 7 0xb14032104261b460216061406120)) = box27034_9_gram245_run0 := by decide +kernel

private theorem box27034_9_gram245_run : box27034_9_gram221_right.bind (run row27034Orientation.signs 7 0xb14032104261b460216061406120) = box27034_9_gram245_run0 :=
  box27034_9_gram245_run0_eq

private def box27034_9_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram245_run0 0 0 4 6 (-161441033371360) false).map Grid.toRows)
private def box27034_9_gram245_left : Option (Grid 12) := box27034_9_gram245_leftRows.map Grid.ofRows
private theorem box27034_9_gram245_left_eq : splitChild? row27034Orientation.signs box27034_9_gram245_run0 0 0 4 6 (-161441033371360) false = box27034_9_gram245_left := by decide +kernel

private def box27034_9_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram245_run0 0 0 4 6 (-161441033371360) true).map Grid.toRows)
private def box27034_9_gram245_right : Option (Grid 12) := box27034_9_gram245_rightRows.map Grid.ofRows
private theorem box27034_9_gram245_right_eq : splitChild? row27034Orientation.signs box27034_9_gram245_run0 0 0 4 6 (-161441033371360) true = box27034_9_gram245_right := by decide +kernel

private def box27034_9_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram245_left.bind (run row27034Orientation.signs 29 0x32404230321042963296936492b1b261423121b0b140b9649164b062b2616431b4602160b1406140b4106310639460b2b062b261b46021606140))).map Grid.toRows)
private def box27034_9_gram246_run0 : Option (Grid 12) := box27034_9_gram246_run0Rows.map Grid.ofRows
private theorem box27034_9_gram246_run0_eq : (box27034_9_gram245_left.bind (run row27034Orientation.signs 29 0x32404230321042963296936492b1b261423121b0b140b9649164b062b2616431b4602160b1406140b4106310639460b2b062b261b46021606140)) = box27034_9_gram246_run0 := by decide +kernel

private theorem box27034_9_gram246_run : box27034_9_gram245_left.bind (run row27034Orientation.signs 29 0x32404230321042963296936492b1b261423121b0b140b9649164b062b2616431b4602160b1406140b4106310639460b2b062b261b46021606140) = box27034_9_gram246_run0 :=
  box27034_9_gram246_run0_eq

def box27034_9_gram246 : Tree 12 := .close 29 0x32404230321042963296936492b1b261423121b0b140b9649164b062b2616431b4602160b1406140b4106310639460b2b062b261b46021606140
private theorem box27034_9_gram246_checked : box27034_9_gram246.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram245_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram246_run (by decide +kernel)

private theorem box27034_9_gram247_run : box27034_9_gram245_right.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram245_right :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram245_right

private def box27034_9_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram245_right 0 0 0 6 (184461637789600) false).map Grid.toRows)
private def box27034_9_gram247_left : Option (Grid 12) := box27034_9_gram247_leftRows.map Grid.ofRows
private theorem box27034_9_gram247_left_eq : splitChild? row27034Orientation.signs box27034_9_gram245_right 0 0 0 6 (184461637789600) false = box27034_9_gram247_left := by decide +kernel

private def box27034_9_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram245_right 0 0 0 6 (184461637789600) true).map Grid.toRows)
private def box27034_9_gram247_right : Option (Grid 12) := box27034_9_gram247_rightRows.map Grid.ofRows
private theorem box27034_9_gram247_right_eq : splitChild? row27034Orientation.signs box27034_9_gram245_right 0 0 0 6 (184461637789600) true = box27034_9_gram247_right := by decide +kernel

private def box27034_9_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram247_left.bind (run row27034Orientation.signs 9 0xb260b410b06242b0b4104231b26021606140))).map Grid.toRows)
private def box27034_9_gram248_run0 : Option (Grid 12) := box27034_9_gram248_run0Rows.map Grid.ofRows
private theorem box27034_9_gram248_run0_eq : (box27034_9_gram247_left.bind (run row27034Orientation.signs 9 0xb260b410b06242b0b4104231b26021606140)) = box27034_9_gram248_run0 := by decide +kernel

private theorem box27034_9_gram248_run : box27034_9_gram247_left.bind (run row27034Orientation.signs 9 0xb260b410b06242b0b4104231b26021606140) = box27034_9_gram248_run0 :=
  box27034_9_gram248_run0_eq

private def box27034_9_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram248_run0 0 0 4 6 (-138420428953119) false).map Grid.toRows)
private def box27034_9_gram248_left : Option (Grid 12) := box27034_9_gram248_leftRows.map Grid.ofRows
private theorem box27034_9_gram248_left_eq : splitChild? row27034Orientation.signs box27034_9_gram248_run0 0 0 4 6 (-138420428953119) false = box27034_9_gram248_left := by decide +kernel

private def box27034_9_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram248_run0 0 0 4 6 (-138420428953119) true).map Grid.toRows)
private def box27034_9_gram248_right : Option (Grid 12) := box27034_9_gram248_rightRows.map Grid.ofRows
private theorem box27034_9_gram248_right_eq : splitChild? row27034Orientation.signs box27034_9_gram248_run0 0 0 4 6 (-138420428953119) true = box27034_9_gram248_right := by decide +kernel

private def box27034_9_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram248_left.bind (run row27034Orientation.signs 20 0x423032104296329692b4b2614231b1402140b42042969364321092b66394b964b460216063406140))).map Grid.toRows)
private def box27034_9_gram249_run0 : Option (Grid 12) := box27034_9_gram249_run0Rows.map Grid.ofRows
private theorem box27034_9_gram249_run0_eq : (box27034_9_gram248_left.bind (run row27034Orientation.signs 20 0x423032104296329692b4b2614231b1402140b42042969364321092b66394b964b460216063406140)) = box27034_9_gram249_run0 := by decide +kernel

private theorem box27034_9_gram249_run : box27034_9_gram248_left.bind (run row27034Orientation.signs 20 0x423032104296329692b4b2614231b1402140b42042969364321092b66394b964b460216063406140) = box27034_9_gram249_run0 :=
  box27034_9_gram249_run0_eq

def box27034_9_gram249 : Tree 12 := .close 20 0x423032104296329692b4b2614231b1402140b42042969364321092b66394b964b460216063406140
private theorem box27034_9_gram249_checked : box27034_9_gram249.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram248_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram249_run (by decide +kernel)

private def box27034_9_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram248_right.bind (run row27034Orientation.signs 9 0x624042969231321093649164216063406140))).map Grid.toRows)
private def box27034_9_gram250_run0 : Option (Grid 12) := box27034_9_gram250_run0Rows.map Grid.ofRows
private theorem box27034_9_gram250_run0_eq : (box27034_9_gram248_right.bind (run row27034Orientation.signs 9 0x624042969231321093649164216063406140)) = box27034_9_gram250_run0 := by decide +kernel

private theorem box27034_9_gram250_run : box27034_9_gram248_right.bind (run row27034Orientation.signs 9 0x624042969231321093649164216063406140) = box27034_9_gram250_run0 :=
  box27034_9_gram250_run0_eq

def box27034_9_gram250 : Tree 12 := .close 9 0x624042969231321093649164216063406140
private theorem box27034_9_gram250_checked : box27034_9_gram250.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram248_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram250_run (by decide +kernel)

def box27034_9_gram248 : Tree 12 := .split 9 0xb260b410b06242b0b4104231b26021606140 4 6 (-138420428953119) box27034_9_gram249 box27034_9_gram250
private theorem box27034_9_gram248_checked : box27034_9_gram248.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram247_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram248_run box27034_9_gram248_left_eq box27034_9_gram248_right_eq box27034_9_gram249_checked box27034_9_gram250_checked

private def box27034_9_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram247_right.bind (run row27034Orientation.signs 25 0x63949362923132b021b0b260b310631032109364916460b2b06221b0b260b140631060b2b062b261b460b160216061406120))).map Grid.toRows)
private def box27034_9_gram251_run0 : Option (Grid 12) := box27034_9_gram251_run0Rows.map Grid.ofRows
private theorem box27034_9_gram251_run0_eq : (box27034_9_gram247_right.bind (run row27034Orientation.signs 25 0x63949362923132b021b0b260b310631032109364916460b2b06221b0b260b140631060b2b062b261b460b160216061406120)) = box27034_9_gram251_run0 := by decide +kernel

private theorem box27034_9_gram251_run : box27034_9_gram247_right.bind (run row27034Orientation.signs 25 0x63949362923132b021b0b260b310631032109364916460b2b06221b0b260b140631060b2b062b261b460b160216061406120) = box27034_9_gram251_run0 :=
  box27034_9_gram251_run0_eq

def box27034_9_gram251 : Tree 12 := .close 25 0x63949362923132b021b0b260b310631032109364916460b2b06221b0b260b140631060b2b062b261b460b160216061406120
private theorem box27034_9_gram251_checked : box27034_9_gram251.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram247_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram251_run (by decide +kernel)

def box27034_9_gram247 : Tree 12 := .split 0 0x0 0 6 (184461637789600) box27034_9_gram248 box27034_9_gram251
private theorem box27034_9_gram247_checked : box27034_9_gram247.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram245_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram247_run box27034_9_gram247_left_eq box27034_9_gram247_right_eq box27034_9_gram248_checked box27034_9_gram251_checked

def box27034_9_gram245 : Tree 12 := .split 7 0xb14032104261b460216061406120 4 6 (-161441033371360) box27034_9_gram246 box27034_9_gram247
private theorem box27034_9_gram245_checked : box27034_9_gram245.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram221_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram245_run box27034_9_gram245_left_eq box27034_9_gram245_right_eq box27034_9_gram246_checked box27034_9_gram247_checked

def box27034_9_gram221 : Tree 12 := .split 0 0x0 0 6 (161441033371359) box27034_9_gram222 box27034_9_gram245
private theorem box27034_9_gram221_checked : box27034_9_gram221.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram220_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram221_run box27034_9_gram221_left_eq box27034_9_gram221_right_eq box27034_9_gram222_checked box27034_9_gram245_checked

private def box27034_9_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram220_right.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_9_gram252_run0 : Option (Grid 12) := box27034_9_gram252_run0Rows.map Grid.ofRows
private theorem box27034_9_gram252_run0_eq : (box27034_9_gram220_right.bind (run row27034Orientation.signs 1 0xb310)) = box27034_9_gram252_run0 := by decide +kernel

private theorem box27034_9_gram252_run : box27034_9_gram220_right.bind (run row27034Orientation.signs 1 0xb310) = box27034_9_gram252_run0 :=
  box27034_9_gram252_run0_eq

private def box27034_9_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram252_run0 0 0 0 6 (161441033371359) false).map Grid.toRows)
private def box27034_9_gram252_left : Option (Grid 12) := box27034_9_gram252_leftRows.map Grid.ofRows
private theorem box27034_9_gram252_left_eq : splitChild? row27034Orientation.signs box27034_9_gram252_run0 0 0 0 6 (161441033371359) false = box27034_9_gram252_left := by decide +kernel

private def box27034_9_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram252_run0 0 0 0 6 (161441033371359) true).map Grid.toRows)
private def box27034_9_gram252_right : Option (Grid 12) := box27034_9_gram252_rightRows.map Grid.ofRows
private theorem box27034_9_gram252_right_eq : splitChild? row27034Orientation.signs box27034_9_gram252_run0 0 0 0 6 (161441033371359) true = box27034_9_gram252_right := by decide +kernel

private theorem box27034_9_gram253_run : box27034_9_gram252_left.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram252_left :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram252_left

private def box27034_9_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram252_left 0 0 4 6 (-161441033371360) false).map Grid.toRows)
private def box27034_9_gram253_left : Option (Grid 12) := box27034_9_gram253_leftRows.map Grid.ofRows
private theorem box27034_9_gram253_left_eq : splitChild? row27034Orientation.signs box27034_9_gram252_left 0 0 4 6 (-161441033371360) false = box27034_9_gram253_left := by decide +kernel

private def box27034_9_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram252_left 0 0 4 6 (-161441033371360) true).map Grid.toRows)
private def box27034_9_gram253_right : Option (Grid 12) := box27034_9_gram253_rightRows.map Grid.ofRows
private theorem box27034_9_gram253_right_eq : splitChild? row27034Orientation.signs box27034_9_gram252_left 0 0 4 6 (-161441033371360) true = box27034_9_gram253_right := by decide +kernel

private def box27034_9_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram253_left.bind (run row27034Orientation.signs 5 0x9364b496429663946340))).map Grid.toRows)
private def box27034_9_gram254_run0 : Option (Grid 12) := box27034_9_gram254_run0Rows.map Grid.ofRows
private theorem box27034_9_gram254_run0_eq : (box27034_9_gram253_left.bind (run row27034Orientation.signs 5 0x9364b496429663946340)) = box27034_9_gram254_run0 := by decide +kernel

private theorem box27034_9_gram254_run : box27034_9_gram253_left.bind (run row27034Orientation.signs 5 0x9364b496429663946340) = box27034_9_gram254_run0 :=
  box27034_9_gram254_run0_eq

private def box27034_9_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram254_run0 0 0 0 11 (89995582244037) false).map Grid.toRows)
private def box27034_9_gram254_left : Option (Grid 12) := box27034_9_gram254_leftRows.map Grid.ofRows
private theorem box27034_9_gram254_left_eq : splitChild? row27034Orientation.signs box27034_9_gram254_run0 0 0 0 11 (89995582244037) false = box27034_9_gram254_left := by decide +kernel

private def box27034_9_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram254_run0 0 0 0 11 (89995582244037) true).map Grid.toRows)
private def box27034_9_gram254_right : Option (Grid 12) := box27034_9_gram254_rightRows.map Grid.ofRows
private theorem box27034_9_gram254_right_eq : splitChild? row27034Orientation.signs box27034_9_gram254_run0 0 0 0 11 (89995582244037) true = box27034_9_gram254_right := by decide +kernel

private def box27034_9_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram254_left.bind (run row27034Orientation.signs 3 0xb140b410b310))).map Grid.toRows)
private def box27034_9_gram255_run0 : Option (Grid 12) := box27034_9_gram255_run0Rows.map Grid.ofRows
private theorem box27034_9_gram255_run0_eq : (box27034_9_gram254_left.bind (run row27034Orientation.signs 3 0xb140b410b310)) = box27034_9_gram255_run0 := by decide +kernel

private theorem box27034_9_gram255_run : box27034_9_gram254_left.bind (run row27034Orientation.signs 3 0xb140b410b310) = box27034_9_gram255_run0 :=
  box27034_9_gram255_run0_eq

private def box27034_9_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram255_run0 0 0 0 6 (138420428953118) false).map Grid.toRows)
private def box27034_9_gram255_left : Option (Grid 12) := box27034_9_gram255_leftRows.map Grid.ofRows
private theorem box27034_9_gram255_left_eq : splitChild? row27034Orientation.signs box27034_9_gram255_run0 0 0 0 6 (138420428953118) false = box27034_9_gram255_left := by decide +kernel

private def box27034_9_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram255_run0 0 0 0 6 (138420428953118) true).map Grid.toRows)
private def box27034_9_gram255_right : Option (Grid 12) := box27034_9_gram255_rightRows.map Grid.ofRows
private theorem box27034_9_gram255_right_eq : splitChild? row27034Orientation.signs box27034_9_gram255_run0 0 0 0 6 (138420428953118) true = box27034_9_gram255_right := by decide +kernel

private def box27034_9_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram255_left.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_9_gram256_run0 : Option (Grid 12) := box27034_9_gram256_run0Rows.map Grid.ofRows
private theorem box27034_9_gram256_run0_eq : (box27034_9_gram255_left.bind (run row27034Orientation.signs 1 0xb260)) = box27034_9_gram256_run0 := by decide +kernel

private theorem box27034_9_gram256_run : box27034_9_gram255_left.bind (run row27034Orientation.signs 1 0xb260) = box27034_9_gram256_run0 :=
  box27034_9_gram256_run0_eq

private def box27034_9_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram256_run0 0 0 4 6 (-184461637789601) false).map Grid.toRows)
private def box27034_9_gram256_left : Option (Grid 12) := box27034_9_gram256_leftRows.map Grid.ofRows
private theorem box27034_9_gram256_left_eq : splitChild? row27034Orientation.signs box27034_9_gram256_run0 0 0 4 6 (-184461637789601) false = box27034_9_gram256_left := by decide +kernel

private def box27034_9_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram256_run0 0 0 4 6 (-184461637789601) true).map Grid.toRows)
private def box27034_9_gram256_right : Option (Grid 12) := box27034_9_gram256_rightRows.map Grid.ofRows
private theorem box27034_9_gram256_right_eq : splitChild? row27034Orientation.signs box27034_9_gram256_run0 0 0 4 6 (-184461637789601) true = box27034_9_gram256_right := by decide +kernel

private def box27034_9_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram256_left.bind (run row27034Orientation.signs 13 0x32404296329692b3b96342313210936421b0b140b49663946340))).map Grid.toRows)
private def box27034_9_gram257_run0 : Option (Grid 12) := box27034_9_gram257_run0Rows.map Grid.ofRows
private theorem box27034_9_gram257_run0_eq : (box27034_9_gram256_left.bind (run row27034Orientation.signs 13 0x32404296329692b3b96342313210936421b0b140b49663946340)) = box27034_9_gram257_run0 := by decide +kernel

private theorem box27034_9_gram257_run : box27034_9_gram256_left.bind (run row27034Orientation.signs 13 0x32404296329692b3b96342313210936421b0b140b49663946340) = box27034_9_gram257_run0 :=
  box27034_9_gram257_run0_eq

def box27034_9_gram257 : Tree 12 := .close 13 0x32404296329692b3b96342313210936421b0b140b49663946340
private theorem box27034_9_gram257_checked : box27034_9_gram257.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram256_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram257_run (by decide +kernel)

private def box27034_9_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram256_right.bind (run row27034Orientation.signs 11 0x429692b492b3b96342b0b460b4109364b16063406140))).map Grid.toRows)
private def box27034_9_gram258_run0 : Option (Grid 12) := box27034_9_gram258_run0Rows.map Grid.ofRows
private theorem box27034_9_gram258_run0_eq : (box27034_9_gram256_right.bind (run row27034Orientation.signs 11 0x429692b492b3b96342b0b460b4109364b16063406140)) = box27034_9_gram258_run0 := by decide +kernel

private theorem box27034_9_gram258_run : box27034_9_gram256_right.bind (run row27034Orientation.signs 11 0x429692b492b3b96342b0b460b4109364b16063406140) = box27034_9_gram258_run0 :=
  box27034_9_gram258_run0_eq

def box27034_9_gram258 : Tree 12 := .close 11 0x429692b492b3b96342b0b460b4109364b16063406140
private theorem box27034_9_gram258_checked : box27034_9_gram258.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram256_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram258_run (by decide +kernel)

def box27034_9_gram256 : Tree 12 := .split 1 0xb260 4 6 (-184461637789601) box27034_9_gram257 box27034_9_gram258
private theorem box27034_9_gram256_checked : box27034_9_gram256.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram255_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram256_run box27034_9_gram256_left_eq box27034_9_gram256_right_eq box27034_9_gram257_checked box27034_9_gram258_checked

private def box27034_9_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram255_right.bind (run row27034Orientation.signs 12 0x429692b090b6b9639062321092b69364b96321b0b2606340))).map Grid.toRows)
private def box27034_9_gram259_run0 : Option (Grid 12) := box27034_9_gram259_run0Rows.map Grid.ofRows
private theorem box27034_9_gram259_run0_eq : (box27034_9_gram255_right.bind (run row27034Orientation.signs 12 0x429692b090b6b9639062321092b69364b96321b0b2606340)) = box27034_9_gram259_run0 := by decide +kernel

private theorem box27034_9_gram259_run : box27034_9_gram255_right.bind (run row27034Orientation.signs 12 0x429692b090b6b9639062321092b69364b96321b0b2606340) = box27034_9_gram259_run0 :=
  box27034_9_gram259_run0_eq

private def box27034_9_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram259_run0 0 0 4 6 (-184461637789601) false).map Grid.toRows)
private def box27034_9_gram259_left : Option (Grid 12) := box27034_9_gram259_leftRows.map Grid.ofRows
private theorem box27034_9_gram259_left_eq : splitChild? row27034Orientation.signs box27034_9_gram259_run0 0 0 4 6 (-184461637789601) false = box27034_9_gram259_left := by decide +kernel

private def box27034_9_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram259_run0 0 0 4 6 (-184461637789601) true).map Grid.toRows)
private def box27034_9_gram259_right : Option (Grid 12) := box27034_9_gram259_rightRows.map Grid.ofRows
private theorem box27034_9_gram259_right_eq : splitChild? row27034Orientation.signs box27034_9_gram259_run0 0 0 4 6 (-184461637789601) true = box27034_9_gram259_right := by decide +kernel

private def box27034_9_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram259_left.bind (run row27034Orientation.signs 8 0x32404296329692b4639493644231b460))).map Grid.toRows)
private def box27034_9_gram260_run0 : Option (Grid 12) := box27034_9_gram260_run0Rows.map Grid.ofRows
private theorem box27034_9_gram260_run0_eq : (box27034_9_gram259_left.bind (run row27034Orientation.signs 8 0x32404296329692b4639493644231b460)) = box27034_9_gram260_run0 := by decide +kernel

private theorem box27034_9_gram260_run : box27034_9_gram259_left.bind (run row27034Orientation.signs 8 0x32404296329692b4639493644231b460) = box27034_9_gram260_run0 :=
  box27034_9_gram260_run0_eq

def box27034_9_gram260 : Tree 12 := .close 8 0x32404296329692b4639493644231b460
private theorem box27034_9_gram260_checked : box27034_9_gram260.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram259_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram260_run (by decide +kernel)

private def box27034_9_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram259_right.bind (run row27034Orientation.signs 7 0x4296926492b3b963423142969364))).map Grid.toRows)
private def box27034_9_gram261_run0 : Option (Grid 12) := box27034_9_gram261_run0Rows.map Grid.ofRows
private theorem box27034_9_gram261_run0_eq : (box27034_9_gram259_right.bind (run row27034Orientation.signs 7 0x4296926492b3b963423142969364)) = box27034_9_gram261_run0 := by decide +kernel

private theorem box27034_9_gram261_run : box27034_9_gram259_right.bind (run row27034Orientation.signs 7 0x4296926492b3b963423142969364) = box27034_9_gram261_run0 :=
  box27034_9_gram261_run0_eq

def box27034_9_gram261 : Tree 12 := .close 7 0x4296926492b3b963423142969364
private theorem box27034_9_gram261_checked : box27034_9_gram261.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram259_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram261_run (by decide +kernel)

def box27034_9_gram259 : Tree 12 := .split 12 0x429692b090b6b9639062321092b69364b96321b0b2606340 4 6 (-184461637789601) box27034_9_gram260 box27034_9_gram261
private theorem box27034_9_gram259_checked : box27034_9_gram259.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram255_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram259_run box27034_9_gram259_left_eq box27034_9_gram259_right_eq box27034_9_gram260_checked box27034_9_gram261_checked

def box27034_9_gram255 : Tree 12 := .split 3 0xb140b410b310 0 6 (138420428953118) box27034_9_gram256 box27034_9_gram259
private theorem box27034_9_gram255_checked : box27034_9_gram255.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram254_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram255_run box27034_9_gram255_left_eq box27034_9_gram255_right_eq box27034_9_gram256_checked box27034_9_gram259_checked

private def box27034_9_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram254_right.bind (run row27034Orientation.signs 1 0xb140))).map Grid.toRows)
private def box27034_9_gram262_run0 : Option (Grid 12) := box27034_9_gram262_run0Rows.map Grid.ofRows
private theorem box27034_9_gram262_run0_eq : (box27034_9_gram254_right.bind (run row27034Orientation.signs 1 0xb140)) = box27034_9_gram262_run0 := by decide +kernel

private theorem box27034_9_gram262_run : box27034_9_gram254_right.bind (run row27034Orientation.signs 1 0xb140) = box27034_9_gram262_run0 :=
  box27034_9_gram262_run0_eq

private def box27034_9_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram262_run0 0 0 0 6 (138420428953118) false).map Grid.toRows)
private def box27034_9_gram262_left : Option (Grid 12) := box27034_9_gram262_leftRows.map Grid.ofRows
private theorem box27034_9_gram262_left_eq : splitChild? row27034Orientation.signs box27034_9_gram262_run0 0 0 0 6 (138420428953118) false = box27034_9_gram262_left := by decide +kernel

private def box27034_9_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram262_run0 0 0 0 6 (138420428953118) true).map Grid.toRows)
private def box27034_9_gram262_right : Option (Grid 12) := box27034_9_gram262_rightRows.map Grid.ofRows
private theorem box27034_9_gram262_right_eq : splitChild? row27034Orientation.signs box27034_9_gram262_run0 0 0 0 6 (138420428953118) true = box27034_9_gram262_right := by decide +kernel

private def box27034_9_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram262_left.bind (run row27034Orientation.signs 8 0x4231b310321021b0b1209364b2606340))).map Grid.toRows)
private def box27034_9_gram263_run0 : Option (Grid 12) := box27034_9_gram263_run0Rows.map Grid.ofRows
private theorem box27034_9_gram263_run0_eq : (box27034_9_gram262_left.bind (run row27034Orientation.signs 8 0x4231b310321021b0b1209364b2606340)) = box27034_9_gram263_run0 := by decide +kernel

private theorem box27034_9_gram263_run : box27034_9_gram262_left.bind (run row27034Orientation.signs 8 0x4231b310321021b0b1209364b2606340) = box27034_9_gram263_run0 :=
  box27034_9_gram263_run0_eq

private def box27034_9_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram263_run0 0 0 4 6 (-184461637789601) false).map Grid.toRows)
private def box27034_9_gram263_left : Option (Grid 12) := box27034_9_gram263_leftRows.map Grid.ofRows
private theorem box27034_9_gram263_left_eq : splitChild? row27034Orientation.signs box27034_9_gram263_run0 0 0 4 6 (-184461637789601) false = box27034_9_gram263_left := by decide +kernel

private def box27034_9_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram263_run0 0 0 4 6 (-184461637789601) true).map Grid.toRows)
private def box27034_9_gram263_right : Option (Grid 12) := box27034_9_gram263_rightRows.map Grid.ofRows
private theorem box27034_9_gram263_right_eq : splitChild? row27034Orientation.signs box27034_9_gram263_run0 0 0 4 6 (-184461637789601) true = box27034_9_gram263_right := by decide +kernel

private def box27034_9_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram263_left.bind (run row27034Orientation.signs 18 0x432132403210429692b492b3b963b463423121b0b140b49642966394936492b3b9636340))).map Grid.toRows)
private def box27034_9_gram264_run0 : Option (Grid 12) := box27034_9_gram264_run0Rows.map Grid.ofRows
private theorem box27034_9_gram264_run0_eq : (box27034_9_gram263_left.bind (run row27034Orientation.signs 18 0x432132403210429692b492b3b963b463423121b0b140b49642966394936492b3b9636340)) = box27034_9_gram264_run0 := by decide +kernel

private theorem box27034_9_gram264_run : box27034_9_gram263_left.bind (run row27034Orientation.signs 18 0x432132403210429692b492b3b963b463423121b0b140b49642966394936492b3b9636340) = box27034_9_gram264_run0 :=
  box27034_9_gram264_run0_eq

def box27034_9_gram264 : Tree 12 := .close 18 0x432132403210429692b492b3b963b463423121b0b140b49642966394936492b3b9636340
private theorem box27034_9_gram264_checked : box27034_9_gram264.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram263_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram264_run (by decide +kernel)

private def box27034_9_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram263_right.bind (run row27034Orientation.signs 11 0xb29492b3b963b460b410b31093644260b16063406140))).map Grid.toRows)
private def box27034_9_gram265_run0 : Option (Grid 12) := box27034_9_gram265_run0Rows.map Grid.ofRows
private theorem box27034_9_gram265_run0_eq : (box27034_9_gram263_right.bind (run row27034Orientation.signs 11 0xb29492b3b963b460b410b31093644260b16063406140)) = box27034_9_gram265_run0 := by decide +kernel

private theorem box27034_9_gram265_run : box27034_9_gram263_right.bind (run row27034Orientation.signs 11 0xb29492b3b963b460b410b31093644260b16063406140) = box27034_9_gram265_run0 :=
  box27034_9_gram265_run0_eq

def box27034_9_gram265 : Tree 12 := .close 11 0xb29492b3b963b460b410b31093644260b16063406140
private theorem box27034_9_gram265_checked : box27034_9_gram265.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram263_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram265_run (by decide +kernel)

def box27034_9_gram263 : Tree 12 := .split 8 0x4231b310321021b0b1209364b2606340 4 6 (-184461637789601) box27034_9_gram264 box27034_9_gram265
private theorem box27034_9_gram263_checked : box27034_9_gram263.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram262_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram263_run box27034_9_gram263_left_eq box27034_9_gram263_right_eq box27034_9_gram264_checked box27034_9_gram265_checked

private def box27034_9_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram262_right.bind (run row27034Orientation.signs 24 0x432132403210429692b4b96342312140b410b310429692b3b963423121b0b120b3103210936421b0b260b16063406120))).map Grid.toRows)
private def box27034_9_gram266_run0 : Option (Grid 12) := box27034_9_gram266_run0Rows.map Grid.ofRows
private theorem box27034_9_gram266_run0_eq : (box27034_9_gram262_right.bind (run row27034Orientation.signs 24 0x432132403210429692b4b96342312140b410b310429692b3b963423121b0b120b3103210936421b0b260b16063406120)) = box27034_9_gram266_run0 := by decide +kernel

private theorem box27034_9_gram266_run : box27034_9_gram262_right.bind (run row27034Orientation.signs 24 0x432132403210429692b4b96342312140b410b310429692b3b963423121b0b120b3103210936421b0b260b16063406120) = box27034_9_gram266_run0 :=
  box27034_9_gram266_run0_eq

def box27034_9_gram266 : Tree 12 := .close 24 0x432132403210429692b4b96342312140b410b310429692b3b963423121b0b120b3103210936421b0b260b16063406120
private theorem box27034_9_gram266_checked : box27034_9_gram266.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram262_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram266_run (by decide +kernel)

def box27034_9_gram262 : Tree 12 := .split 1 0xb140 0 6 (138420428953118) box27034_9_gram263 box27034_9_gram266
private theorem box27034_9_gram262_checked : box27034_9_gram262.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram254_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram262_run box27034_9_gram262_left_eq box27034_9_gram262_right_eq box27034_9_gram263_checked box27034_9_gram266_checked

def box27034_9_gram254 : Tree 12 := .split 5 0x9364b496429663946340 0 11 (89995582244037) box27034_9_gram255 box27034_9_gram262
private theorem box27034_9_gram254_checked : box27034_9_gram254.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram253_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram254_run box27034_9_gram254_left_eq box27034_9_gram254_right_eq box27034_9_gram255_checked box27034_9_gram262_checked

private theorem box27034_9_gram267_run : box27034_9_gram253_right.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram253_right :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram253_right

private def box27034_9_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram253_right 0 0 0 11 (89995582244037) false).map Grid.toRows)
private def box27034_9_gram267_left : Option (Grid 12) := box27034_9_gram267_leftRows.map Grid.ofRows
private theorem box27034_9_gram267_left_eq : splitChild? row27034Orientation.signs box27034_9_gram253_right 0 0 0 11 (89995582244037) false = box27034_9_gram267_left := by decide +kernel

private def box27034_9_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram253_right 0 0 0 11 (89995582244037) true).map Grid.toRows)
private def box27034_9_gram267_right : Option (Grid 12) := box27034_9_gram267_rightRows.map Grid.ofRows
private theorem box27034_9_gram267_right_eq : splitChild? row27034Orientation.signs box27034_9_gram253_right 0 0 0 11 (89995582244037) true = box27034_9_gram267_right := by decide +kernel

private def box27034_9_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram267_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_9_gram268_run0 : Option (Grid 12) := box27034_9_gram268_run0Rows.map Grid.ofRows
private theorem box27034_9_gram268_run0_eq : (box27034_9_gram267_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_9_gram268_run0 := by decide +kernel

private theorem box27034_9_gram268_run : box27034_9_gram267_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_9_gram268_run0 :=
  box27034_9_gram268_run0_eq

private def box27034_9_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram268_run0 0 0 0 6 (138420428953118) false).map Grid.toRows)
private def box27034_9_gram268_left : Option (Grid 12) := box27034_9_gram268_leftRows.map Grid.ofRows
private theorem box27034_9_gram268_left_eq : splitChild? row27034Orientation.signs box27034_9_gram268_run0 0 0 0 6 (138420428953118) false = box27034_9_gram268_left := by decide +kernel

private def box27034_9_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram268_run0 0 0 0 6 (138420428953118) true).map Grid.toRows)
private def box27034_9_gram268_right : Option (Grid 12) := box27034_9_gram268_rightRows.map Grid.ofRows
private theorem box27034_9_gram268_right_eq : splitChild? row27034Orientation.signs box27034_9_gram268_run0 0 0 0 6 (138420428953118) true = box27034_9_gram268_right := by decide +kernel

private def box27034_9_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram268_left.bind (run row27034Orientation.signs 3 0x6310b2606140))).map Grid.toRows)
private def box27034_9_gram269_run0 : Option (Grid 12) := box27034_9_gram269_run0Rows.map Grid.ofRows
private theorem box27034_9_gram269_run0_eq : (box27034_9_gram268_left.bind (run row27034Orientation.signs 3 0x6310b2606140)) = box27034_9_gram269_run0 := by decide +kernel

private theorem box27034_9_gram269_run : box27034_9_gram268_left.bind (run row27034Orientation.signs 3 0x6310b2606140) = box27034_9_gram269_run0 :=
  box27034_9_gram269_run0_eq

private def box27034_9_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram269_run0 0 0 4 6 (-138420428953119) false).map Grid.toRows)
private def box27034_9_gram269_left : Option (Grid 12) := box27034_9_gram269_leftRows.map Grid.ofRows
private theorem box27034_9_gram269_left_eq : splitChild? row27034Orientation.signs box27034_9_gram269_run0 0 0 4 6 (-138420428953119) false = box27034_9_gram269_left := by decide +kernel

private def box27034_9_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram269_run0 0 0 4 6 (-138420428953119) true).map Grid.toRows)
private def box27034_9_gram269_right : Option (Grid 12) := box27034_9_gram269_rightRows.map Grid.ofRows
private theorem box27034_9_gram269_right_eq : splitChild? row27034Orientation.signs box27034_9_gram269_run0 0 0 4 6 (-138420428953119) true = box27034_9_gram269_right := by decide +kernel

private def box27034_9_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram269_left.bind (run row27034Orientation.signs 14 0x6294926492b3b963b942b34032406310b496936442b0b46063406140))).map Grid.toRows)
private def box27034_9_gram270_run0 : Option (Grid 12) := box27034_9_gram270_run0Rows.map Grid.ofRows
private theorem box27034_9_gram270_run0_eq : (box27034_9_gram269_left.bind (run row27034Orientation.signs 14 0x6294926492b3b963b942b34032406310b496936442b0b46063406140)) = box27034_9_gram270_run0 := by decide +kernel

private theorem box27034_9_gram270_run : box27034_9_gram269_left.bind (run row27034Orientation.signs 14 0x6294926492b3b963b942b34032406310b496936442b0b46063406140) = box27034_9_gram270_run0 :=
  box27034_9_gram270_run0_eq

def box27034_9_gram270 : Tree 12 := .close 14 0x6294926492b3b963b942b34032406310b496936442b0b46063406140
private theorem box27034_9_gram270_checked : box27034_9_gram270.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram269_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram270_run (by decide +kernel)

private def box27034_9_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram269_right.bind (run row27034Orientation.signs 4 0x4296926442b0b460))).map Grid.toRows)
private def box27034_9_gram271_run0 : Option (Grid 12) := box27034_9_gram271_run0Rows.map Grid.ofRows
private theorem box27034_9_gram271_run0_eq : (box27034_9_gram269_right.bind (run row27034Orientation.signs 4 0x4296926442b0b460)) = box27034_9_gram271_run0 := by decide +kernel

private theorem box27034_9_gram271_run : box27034_9_gram269_right.bind (run row27034Orientation.signs 4 0x4296926442b0b460) = box27034_9_gram271_run0 :=
  box27034_9_gram271_run0_eq

def box27034_9_gram271 : Tree 12 := .close 4 0x4296926442b0b460
private theorem box27034_9_gram271_checked : box27034_9_gram271.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram269_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram271_run (by decide +kernel)

def box27034_9_gram269 : Tree 12 := .split 3 0x6310b2606140 4 6 (-138420428953119) box27034_9_gram270 box27034_9_gram271
private theorem box27034_9_gram269_checked : box27034_9_gram269.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram268_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram269_run box27034_9_gram269_left_eq box27034_9_gram269_right_eq box27034_9_gram270_checked box27034_9_gram271_checked

private def box27034_9_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram268_right.bind (run row27034Orientation.signs 4 0x6310b26061406120))).map Grid.toRows)
private def box27034_9_gram272_run0 : Option (Grid 12) := box27034_9_gram272_run0Rows.map Grid.ofRows
private theorem box27034_9_gram272_run0_eq : (box27034_9_gram268_right.bind (run row27034Orientation.signs 4 0x6310b26061406120)) = box27034_9_gram272_run0 := by decide +kernel

private theorem box27034_9_gram272_run : box27034_9_gram268_right.bind (run row27034Orientation.signs 4 0x6310b26061406120) = box27034_9_gram272_run0 :=
  box27034_9_gram272_run0_eq

private def box27034_9_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram272_run0 0 0 4 6 (-138420428953119) false).map Grid.toRows)
private def box27034_9_gram272_left : Option (Grid 12) := box27034_9_gram272_leftRows.map Grid.ofRows
private theorem box27034_9_gram272_left_eq : splitChild? row27034Orientation.signs box27034_9_gram272_run0 0 0 4 6 (-138420428953119) false = box27034_9_gram272_left := by decide +kernel

private def box27034_9_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram272_run0 0 0 4 6 (-138420428953119) true).map Grid.toRows)
private def box27034_9_gram272_right : Option (Grid 12) := box27034_9_gram272_rightRows.map Grid.ofRows
private theorem box27034_9_gram272_right_eq : splitChild? row27034Orientation.signs box27034_9_gram272_run0 0 0 4 6 (-138420428953119) true = box27034_9_gram272_right := by decide +kernel

private def box27034_9_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram272_left.bind (run row27034Orientation.signs 16 0x6240429692b3b96342b0b4606340b410b310631032109364b160216063406140))).map Grid.toRows)
private def box27034_9_gram273_run0 : Option (Grid 12) := box27034_9_gram273_run0Rows.map Grid.ofRows
private theorem box27034_9_gram273_run0_eq : (box27034_9_gram272_left.bind (run row27034Orientation.signs 16 0x6240429692b3b96342b0b4606340b410b310631032109364b160216063406140)) = box27034_9_gram273_run0 := by decide +kernel

private theorem box27034_9_gram273_run : box27034_9_gram272_left.bind (run row27034Orientation.signs 16 0x6240429692b3b96342b0b4606340b410b310631032109364b160216063406140) = box27034_9_gram273_run0 :=
  box27034_9_gram273_run0_eq

def box27034_9_gram273 : Tree 12 := .close 16 0x6240429692b3b96342b0b4606340b410b310631032109364b160216063406140
private theorem box27034_9_gram273_checked : box27034_9_gram273.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram272_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram273_run (by decide +kernel)

private def box27034_9_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram272_right.bind (run row27034Orientation.signs 15 0xb094b963906390629231b460b410b310321093649164b160216063406140))).map Grid.toRows)
private def box27034_9_gram274_run0 : Option (Grid 12) := box27034_9_gram274_run0Rows.map Grid.ofRows
private theorem box27034_9_gram274_run0_eq : (box27034_9_gram272_right.bind (run row27034Orientation.signs 15 0xb094b963906390629231b460b410b310321093649164b160216063406140)) = box27034_9_gram274_run0 := by decide +kernel

private theorem box27034_9_gram274_run : box27034_9_gram272_right.bind (run row27034Orientation.signs 15 0xb094b963906390629231b460b410b310321093649164b160216063406140) = box27034_9_gram274_run0 :=
  box27034_9_gram274_run0_eq

def box27034_9_gram274 : Tree 12 := .close 15 0xb094b963906390629231b460b410b310321093649164b160216063406140
private theorem box27034_9_gram274_checked : box27034_9_gram274.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram272_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram274_run (by decide +kernel)

def box27034_9_gram272 : Tree 12 := .split 4 0x6310b26061406120 4 6 (-138420428953119) box27034_9_gram273 box27034_9_gram274
private theorem box27034_9_gram272_checked : box27034_9_gram272.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram268_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram272_run box27034_9_gram272_left_eq box27034_9_gram272_right_eq box27034_9_gram273_checked box27034_9_gram274_checked

def box27034_9_gram268 : Tree 12 := .split 1 0xb410 0 6 (138420428953118) box27034_9_gram269 box27034_9_gram272
private theorem box27034_9_gram268_checked : box27034_9_gram268.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram267_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram268_run box27034_9_gram268_left_eq box27034_9_gram268_right_eq box27034_9_gram269_checked box27034_9_gram272_checked

private def box27034_9_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram267_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_9_gram275_run0 : Option (Grid 12) := box27034_9_gram275_run0Rows.map Grid.ofRows
private theorem box27034_9_gram275_run0_eq : (box27034_9_gram267_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_9_gram275_run0 := by decide +kernel

private theorem box27034_9_gram275_run : box27034_9_gram267_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_9_gram275_run0 :=
  box27034_9_gram275_run0_eq

private def box27034_9_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram275_run0 0 0 0 6 (138420428953118) false).map Grid.toRows)
private def box27034_9_gram275_left : Option (Grid 12) := box27034_9_gram275_leftRows.map Grid.ofRows
private theorem box27034_9_gram275_left_eq : splitChild? row27034Orientation.signs box27034_9_gram275_run0 0 0 0 6 (138420428953118) false = box27034_9_gram275_left := by decide +kernel

private def box27034_9_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram275_run0 0 0 0 6 (138420428953118) true).map Grid.toRows)
private def box27034_9_gram275_right : Option (Grid 12) := box27034_9_gram275_rightRows.map Grid.ofRows
private theorem box27034_9_gram275_right_eq : splitChild? row27034Orientation.signs box27034_9_gram275_run0 0 0 0 6 (138420428953118) true = box27034_9_gram275_right := by decide +kernel

private def box27034_9_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram275_left.bind (run row27034Orientation.signs 9 0xb4109364b1206310321021b0b26063406140))).map Grid.toRows)
private def box27034_9_gram276_run0 : Option (Grid 12) := box27034_9_gram276_run0Rows.map Grid.ofRows
private theorem box27034_9_gram276_run0_eq : (box27034_9_gram275_left.bind (run row27034Orientation.signs 9 0xb4109364b1206310321021b0b26063406140)) = box27034_9_gram276_run0 := by decide +kernel

private theorem box27034_9_gram276_run : box27034_9_gram275_left.bind (run row27034Orientation.signs 9 0xb4109364b1206310321021b0b26063406140) = box27034_9_gram276_run0 :=
  box27034_9_gram276_run0_eq

private def box27034_9_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram276_run0 0 0 4 6 (-138420428953119) false).map Grid.toRows)
private def box27034_9_gram276_left : Option (Grid 12) := box27034_9_gram276_leftRows.map Grid.ofRows
private theorem box27034_9_gram276_left_eq : splitChild? row27034Orientation.signs box27034_9_gram276_run0 0 0 4 6 (-138420428953119) false = box27034_9_gram276_left := by decide +kernel

private def box27034_9_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram276_run0 0 0 4 6 (-138420428953119) true).map Grid.toRows)
private def box27034_9_gram276_right : Option (Grid 12) := box27034_9_gram276_rightRows.map Grid.ofRows
private theorem box27034_9_gram276_right_eq : splitChild? row27034Orientation.signs box27034_9_gram276_run0 0 0 4 6 (-138420428953119) true = box27034_9_gram276_right := by decide +kernel

private def box27034_9_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram276_left.bind (run row27034Orientation.signs 14 0xb294b96492b3b96342b0b4606340b410b3106310b4969364b1606140))).map Grid.toRows)
private def box27034_9_gram277_run0 : Option (Grid 12) := box27034_9_gram277_run0Rows.map Grid.ofRows
private theorem box27034_9_gram277_run0_eq : (box27034_9_gram276_left.bind (run row27034Orientation.signs 14 0xb294b96492b3b96342b0b4606340b410b3106310b4969364b1606140)) = box27034_9_gram277_run0 := by decide +kernel

private theorem box27034_9_gram277_run : box27034_9_gram276_left.bind (run row27034Orientation.signs 14 0xb294b96492b3b96342b0b4606340b410b3106310b4969364b1606140) = box27034_9_gram277_run0 :=
  box27034_9_gram277_run0_eq

def box27034_9_gram277 : Tree 12 := .close 14 0xb294b96492b3b96342b0b4606340b410b3106310b4969364b1606140
private theorem box27034_9_gram277_checked : box27034_9_gram277.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram276_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram277_run (by decide +kernel)

private def box27034_9_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram276_right.bind (run row27034Orientation.signs 11 0xb294b964926492b3b963b32142b0b460b16063406140))).map Grid.toRows)
private def box27034_9_gram278_run0 : Option (Grid 12) := box27034_9_gram278_run0Rows.map Grid.ofRows
private theorem box27034_9_gram278_run0_eq : (box27034_9_gram276_right.bind (run row27034Orientation.signs 11 0xb294b964926492b3b963b32142b0b460b16063406140)) = box27034_9_gram278_run0 := by decide +kernel

private theorem box27034_9_gram278_run : box27034_9_gram276_right.bind (run row27034Orientation.signs 11 0xb294b964926492b3b963b32142b0b460b16063406140) = box27034_9_gram278_run0 :=
  box27034_9_gram278_run0_eq

def box27034_9_gram278 : Tree 12 := .close 11 0xb294b964926492b3b963b32142b0b460b16063406140
private theorem box27034_9_gram278_checked : box27034_9_gram278.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram276_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram278_run (by decide +kernel)

def box27034_9_gram276 : Tree 12 := .split 9 0xb4109364b1206310321021b0b26063406140 4 6 (-138420428953119) box27034_9_gram277 box27034_9_gram278
private theorem box27034_9_gram276_checked : box27034_9_gram276.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram275_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram276_run box27034_9_gram276_left_eq box27034_9_gram276_right_eq box27034_9_gram277_checked box27034_9_gram278_checked

private def box27034_9_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram275_right.bind (run row27034Orientation.signs 11 0xb410b3103210936421b0b1206310b260634061406120))).map Grid.toRows)
private def box27034_9_gram279_run0 : Option (Grid 12) := box27034_9_gram279_run0Rows.map Grid.ofRows
private theorem box27034_9_gram279_run0_eq : (box27034_9_gram275_right.bind (run row27034Orientation.signs 11 0xb410b3103210936421b0b1206310b260634061406120)) = box27034_9_gram279_run0 := by decide +kernel

private theorem box27034_9_gram279_run : box27034_9_gram275_right.bind (run row27034Orientation.signs 11 0xb410b3103210936421b0b1206310b260634061406120) = box27034_9_gram279_run0 :=
  box27034_9_gram279_run0_eq

private def box27034_9_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram279_run0 0 0 4 6 (-138420428953119) false).map Grid.toRows)
private def box27034_9_gram279_left : Option (Grid 12) := box27034_9_gram279_leftRows.map Grid.ofRows
private theorem box27034_9_gram279_left_eq : splitChild? row27034Orientation.signs box27034_9_gram279_run0 0 0 4 6 (-138420428953119) false = box27034_9_gram279_left := by decide +kernel

private def box27034_9_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram279_run0 0 0 4 6 (-138420428953119) true).map Grid.toRows)
private def box27034_9_gram279_right : Option (Grid 12) := box27034_9_gram279_rightRows.map Grid.ofRows
private theorem box27034_9_gram279_right_eq : splitChild? row27034Orientation.signs box27034_9_gram279_run0 0 0 4 6 (-138420428953119) true = box27034_9_gram279_right := by decide +kernel

private def box27034_9_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram279_left.bind (run row27034Orientation.signs 14 0x429692b4b96492b3b96342b0b4606340b410b310b4966394b1606140))).map Grid.toRows)
private def box27034_9_gram280_run0 : Option (Grid 12) := box27034_9_gram280_run0Rows.map Grid.ofRows
private theorem box27034_9_gram280_run0_eq : (box27034_9_gram279_left.bind (run row27034Orientation.signs 14 0x429692b4b96492b3b96342b0b4606340b410b310b4966394b1606140)) = box27034_9_gram280_run0 := by decide +kernel

private theorem box27034_9_gram280_run : box27034_9_gram279_left.bind (run row27034Orientation.signs 14 0x429692b4b96492b3b96342b0b4606340b410b310b4966394b1606140) = box27034_9_gram280_run0 :=
  box27034_9_gram280_run0_eq

def box27034_9_gram280 : Tree 12 := .close 14 0x429692b4b96492b3b96342b0b4606340b410b310b4966394b1606140
private theorem box27034_9_gram280_checked : box27034_9_gram280.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram279_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram280_run (by decide +kernel)

private def box27034_9_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram279_right.bind (run row27034Orientation.signs 7 0x6420429692b3b96342b0b4606340))).map Grid.toRows)
private def box27034_9_gram281_run0 : Option (Grid 12) := box27034_9_gram281_run0Rows.map Grid.ofRows
private theorem box27034_9_gram281_run0_eq : (box27034_9_gram279_right.bind (run row27034Orientation.signs 7 0x6420429692b3b96342b0b4606340)) = box27034_9_gram281_run0 := by decide +kernel

private theorem box27034_9_gram281_run : box27034_9_gram279_right.bind (run row27034Orientation.signs 7 0x6420429692b3b96342b0b4606340) = box27034_9_gram281_run0 :=
  box27034_9_gram281_run0_eq

def box27034_9_gram281 : Tree 12 := .close 7 0x6420429692b3b96342b0b4606340
private theorem box27034_9_gram281_checked : box27034_9_gram281.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram279_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram281_run (by decide +kernel)

def box27034_9_gram279 : Tree 12 := .split 11 0xb410b3103210936421b0b1206310b260634061406120 4 6 (-138420428953119) box27034_9_gram280 box27034_9_gram281
private theorem box27034_9_gram279_checked : box27034_9_gram279.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram275_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram279_run box27034_9_gram279_left_eq box27034_9_gram279_right_eq box27034_9_gram280_checked box27034_9_gram281_checked

def box27034_9_gram275 : Tree 12 := .split 1 0xb130 0 6 (138420428953118) box27034_9_gram276 box27034_9_gram279
private theorem box27034_9_gram275_checked : box27034_9_gram275.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram267_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram275_run box27034_9_gram275_left_eq box27034_9_gram275_right_eq box27034_9_gram276_checked box27034_9_gram279_checked

def box27034_9_gram267 : Tree 12 := .split 0 0x0 0 11 (89995582244037) box27034_9_gram268 box27034_9_gram275
private theorem box27034_9_gram267_checked : box27034_9_gram267.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram253_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram267_run box27034_9_gram267_left_eq box27034_9_gram267_right_eq box27034_9_gram268_checked box27034_9_gram275_checked

def box27034_9_gram253 : Tree 12 := .split 0 0x0 4 6 (-161441033371360) box27034_9_gram254 box27034_9_gram267
private theorem box27034_9_gram253_checked : box27034_9_gram253.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram252_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram253_run box27034_9_gram253_left_eq box27034_9_gram253_right_eq box27034_9_gram254_checked box27034_9_gram267_checked

private def box27034_9_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram252_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_9_gram282_run0 : Option (Grid 12) := box27034_9_gram282_run0Rows.map Grid.ofRows
private theorem box27034_9_gram282_run0_eq : (box27034_9_gram252_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_9_gram282_run0 := by decide +kernel

private theorem box27034_9_gram282_run : box27034_9_gram252_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_9_gram282_run0 :=
  box27034_9_gram282_run0_eq

private def box27034_9_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram282_run0 0 0 4 6 (-161441033371360) false).map Grid.toRows)
private def box27034_9_gram282_left : Option (Grid 12) := box27034_9_gram282_leftRows.map Grid.ofRows
private theorem box27034_9_gram282_left_eq : splitChild? row27034Orientation.signs box27034_9_gram282_run0 0 0 4 6 (-161441033371360) false = box27034_9_gram282_left := by decide +kernel

private def box27034_9_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram282_run0 0 0 4 6 (-161441033371360) true).map Grid.toRows)
private def box27034_9_gram282_right : Option (Grid 12) := box27034_9_gram282_rightRows.map Grid.ofRows
private theorem box27034_9_gram282_right_eq : splitChild? row27034Orientation.signs box27034_9_gram282_run0 0 0 4 6 (-161441033371360) true = box27034_9_gram282_right := by decide +kernel

private def box27034_9_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram282_left.bind (run row27034Orientation.signs 32 0x324042303210429632966431423192b0b260216092b64296b963906390629231603121b0b2606140631032109364916464316031b1406310b496639421606140))).map Grid.toRows)
private def box27034_9_gram283_run0 : Option (Grid 12) := box27034_9_gram283_run0Rows.map Grid.ofRows
private theorem box27034_9_gram283_run0_eq : (box27034_9_gram282_left.bind (run row27034Orientation.signs 32 0x324042303210429632966431423192b0b260216092b64296b963906390629231603121b0b2606140631032109364916464316031b1406310b496639421606140)) = box27034_9_gram283_run0 := by decide +kernel

private theorem box27034_9_gram283_run : box27034_9_gram282_left.bind (run row27034Orientation.signs 32 0x324042303210429632966431423192b0b260216092b64296b963906390629231603121b0b2606140631032109364916464316031b1406310b496639421606140) = box27034_9_gram283_run0 :=
  box27034_9_gram283_run0_eq

def box27034_9_gram283 : Tree 12 := .close 32 0x324042303210429632966431423192b0b260216092b64296b963906390629231603121b0b2606140631032109364916464316031b1406310b496639421606140
private theorem box27034_9_gram283_checked : box27034_9_gram283.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram282_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram283_run (by decide +kernel)

private theorem box27034_9_gram284_run : box27034_9_gram282_right.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram282_right :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram282_right

private def box27034_9_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram282_right 0 0 0 11 (89995582244037) false).map Grid.toRows)
private def box27034_9_gram284_left : Option (Grid 12) := box27034_9_gram284_leftRows.map Grid.ofRows
private theorem box27034_9_gram284_left_eq : splitChild? row27034Orientation.signs box27034_9_gram282_right 0 0 0 11 (89995582244037) false = box27034_9_gram284_left := by decide +kernel

private def box27034_9_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram282_right 0 0 0 11 (89995582244037) true).map Grid.toRows)
private def box27034_9_gram284_right : Option (Grid 12) := box27034_9_gram284_rightRows.map Grid.ofRows
private theorem box27034_9_gram284_right_eq : splitChild? row27034Orientation.signs box27034_9_gram282_right 0 0 0 11 (89995582244037) true = box27034_9_gram284_right := by decide +kernel

private def box27034_9_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram284_left.bind (run row27034Orientation.signs 4 0x426121b0b260b140))).map Grid.toRows)
private def box27034_9_gram285_run0 : Option (Grid 12) := box27034_9_gram285_run0Rows.map Grid.ofRows
private theorem box27034_9_gram285_run0_eq : (box27034_9_gram284_left.bind (run row27034Orientation.signs 4 0x426121b0b260b140)) = box27034_9_gram285_run0 := by decide +kernel

private theorem box27034_9_gram285_run : box27034_9_gram284_left.bind (run row27034Orientation.signs 4 0x426121b0b260b140) = box27034_9_gram285_run0 :=
  box27034_9_gram285_run0_eq

private def box27034_9_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram285_run0 0 0 0 6 (184461637789600) false).map Grid.toRows)
private def box27034_9_gram285_left : Option (Grid 12) := box27034_9_gram285_leftRows.map Grid.ofRows
private theorem box27034_9_gram285_left_eq : splitChild? row27034Orientation.signs box27034_9_gram285_run0 0 0 0 6 (184461637789600) false = box27034_9_gram285_left := by decide +kernel

private def box27034_9_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram285_run0 0 0 0 6 (184461637789600) true).map Grid.toRows)
private def box27034_9_gram285_right : Option (Grid 12) := box27034_9_gram285_rightRows.map Grid.ofRows
private theorem box27034_9_gram285_right_eq : splitChild? row27034Orientation.signs box27034_9_gram285_run0 0 0 0 6 (184461637789600) true = box27034_9_gram285_right := by decide +kernel

private def box27034_9_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram285_left.bind (run row27034Orientation.signs 5 0x42b0b410b3103210b260))).map Grid.toRows)
private def box27034_9_gram286_run0 : Option (Grid 12) := box27034_9_gram286_run0Rows.map Grid.ofRows
private theorem box27034_9_gram286_run0_eq : (box27034_9_gram285_left.bind (run row27034Orientation.signs 5 0x42b0b410b3103210b260)) = box27034_9_gram286_run0 := by decide +kernel

private theorem box27034_9_gram286_run : box27034_9_gram285_left.bind (run row27034Orientation.signs 5 0x42b0b410b3103210b260) = box27034_9_gram286_run0 :=
  box27034_9_gram286_run0_eq

private def box27034_9_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram286_run0 0 0 4 6 (-138420428953119) false).map Grid.toRows)
private def box27034_9_gram286_left : Option (Grid 12) := box27034_9_gram286_leftRows.map Grid.ofRows
private theorem box27034_9_gram286_left_eq : splitChild? row27034Orientation.signs box27034_9_gram286_run0 0 0 4 6 (-138420428953119) false = box27034_9_gram286_left := by decide +kernel

private def box27034_9_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram286_run0 0 0 4 6 (-138420428953119) true).map Grid.toRows)
private def box27034_9_gram286_right : Option (Grid 12) := box27034_9_gram286_rightRows.map Grid.ofRows
private theorem box27034_9_gram286_right_eq : splitChild? row27034Orientation.signs box27034_9_gram286_run0 0 0 4 6 (-138420428953119) true = box27034_9_gram286_right := by decide +kernel

private def box27034_9_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram286_left.bind (run row27034Orientation.signs 11 0x429692b3b96342313210936421b0b1406394b4606340))).map Grid.toRows)
private def box27034_9_gram287_run0 : Option (Grid 12) := box27034_9_gram287_run0Rows.map Grid.ofRows
private theorem box27034_9_gram287_run0_eq : (box27034_9_gram286_left.bind (run row27034Orientation.signs 11 0x429692b3b96342313210936421b0b1406394b4606340)) = box27034_9_gram287_run0 := by decide +kernel

private theorem box27034_9_gram287_run : box27034_9_gram286_left.bind (run row27034Orientation.signs 11 0x429692b3b96342313210936421b0b1406394b4606340) = box27034_9_gram287_run0 :=
  box27034_9_gram287_run0_eq

def box27034_9_gram287 : Tree 12 := .close 11 0x429692b3b96342313210936421b0b1406394b4606340
private theorem box27034_9_gram287_checked : box27034_9_gram287.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram286_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram287_run (by decide +kernel)

private def box27034_9_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram286_right.bind (run row27034Orientation.signs 6 0x429692b3b963936442606340))).map Grid.toRows)
private def box27034_9_gram288_run0 : Option (Grid 12) := box27034_9_gram288_run0Rows.map Grid.ofRows
private theorem box27034_9_gram288_run0_eq : (box27034_9_gram286_right.bind (run row27034Orientation.signs 6 0x429692b3b963936442606340)) = box27034_9_gram288_run0 := by decide +kernel

private theorem box27034_9_gram288_run : box27034_9_gram286_right.bind (run row27034Orientation.signs 6 0x429692b3b963936442606340) = box27034_9_gram288_run0 :=
  box27034_9_gram288_run0_eq

def box27034_9_gram288 : Tree 12 := .close 6 0x429692b3b963936442606340
private theorem box27034_9_gram288_checked : box27034_9_gram288.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram286_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram288_run (by decide +kernel)

def box27034_9_gram286 : Tree 12 := .split 5 0x42b0b410b3103210b260 4 6 (-138420428953119) box27034_9_gram287 box27034_9_gram288
private theorem box27034_9_gram286_checked : box27034_9_gram286.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram285_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram286_run box27034_9_gram286_left_eq box27034_9_gram286_right_eq box27034_9_gram287_checked box27034_9_gram288_checked

private def box27034_9_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram285_right.bind (run row27034Orientation.signs 7 0x4231321021b0b260b140b4606120))).map Grid.toRows)
private def box27034_9_gram289_run0 : Option (Grid 12) := box27034_9_gram289_run0Rows.map Grid.ofRows
private theorem box27034_9_gram289_run0_eq : (box27034_9_gram285_right.bind (run row27034Orientation.signs 7 0x4231321021b0b260b140b4606120)) = box27034_9_gram289_run0 := by decide +kernel

private theorem box27034_9_gram289_run : box27034_9_gram285_right.bind (run row27034Orientation.signs 7 0x4231321021b0b260b140b4606120) = box27034_9_gram289_run0 :=
  box27034_9_gram289_run0_eq

private def box27034_9_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram289_run0 0 0 4 6 (-138420428953119) false).map Grid.toRows)
private def box27034_9_gram289_left : Option (Grid 12) := box27034_9_gram289_leftRows.map Grid.ofRows
private theorem box27034_9_gram289_left_eq : splitChild? row27034Orientation.signs box27034_9_gram289_run0 0 0 4 6 (-138420428953119) false = box27034_9_gram289_left := by decide +kernel

private def box27034_9_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram289_run0 0 0 4 6 (-138420428953119) true).map Grid.toRows)
private def box27034_9_gram289_right : Option (Grid 12) := box27034_9_gram289_rightRows.map Grid.ofRows
private theorem box27034_9_gram289_right_eq : splitChild? row27034Orientation.signs box27034_9_gram289_run0 0 0 4 6 (-138420428953119) true = box27034_9_gram289_right := by decide +kernel

private def box27034_9_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram289_left.bind (run row27034Orientation.signs 1 0x1064))).map Grid.toRows)
private def box27034_9_gram290_run0 : Option (Grid 12) := box27034_9_gram290_run0Rows.map Grid.ofRows
private theorem box27034_9_gram290_run0_eq : (box27034_9_gram289_left.bind (run row27034Orientation.signs 1 0x1064)) = box27034_9_gram290_run0 := by decide +kernel

private theorem box27034_9_gram290_run : box27034_9_gram289_left.bind (run row27034Orientation.signs 1 0x1064) = box27034_9_gram290_run0 :=
  box27034_9_gram290_run0_eq

def box27034_9_gram290 : Tree 12 := .close 1 0x1064
private theorem box27034_9_gram290_checked : box27034_9_gram290.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram289_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram290_run (by decide +kernel)

private def box27034_9_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram289_right.bind (run row27034Orientation.signs 5 0x42969231936491646340))).map Grid.toRows)
private def box27034_9_gram291_run0 : Option (Grid 12) := box27034_9_gram291_run0Rows.map Grid.ofRows
private theorem box27034_9_gram291_run0_eq : (box27034_9_gram289_right.bind (run row27034Orientation.signs 5 0x42969231936491646340)) = box27034_9_gram291_run0 := by decide +kernel

private theorem box27034_9_gram291_run : box27034_9_gram289_right.bind (run row27034Orientation.signs 5 0x42969231936491646340) = box27034_9_gram291_run0 :=
  box27034_9_gram291_run0_eq

def box27034_9_gram291 : Tree 12 := .close 5 0x42969231936491646340
private theorem box27034_9_gram291_checked : box27034_9_gram291.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram289_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram291_run (by decide +kernel)

def box27034_9_gram289 : Tree 12 := .split 7 0x4231321021b0b260b140b4606120 4 6 (-138420428953119) box27034_9_gram290 box27034_9_gram291
private theorem box27034_9_gram289_checked : box27034_9_gram289.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram285_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram289_run box27034_9_gram289_left_eq box27034_9_gram289_right_eq box27034_9_gram290_checked box27034_9_gram291_checked

def box27034_9_gram285 : Tree 12 := .split 4 0x426121b0b260b140 0 6 (184461637789600) box27034_9_gram286 box27034_9_gram289
private theorem box27034_9_gram285_checked : box27034_9_gram285.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram284_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram285_run box27034_9_gram285_left_eq box27034_9_gram285_right_eq box27034_9_gram286_checked box27034_9_gram289_checked

private def box27034_9_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram284_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_9_gram292_run0 : Option (Grid 12) := box27034_9_gram292_run0Rows.map Grid.ofRows
private theorem box27034_9_gram292_run0_eq : (box27034_9_gram284_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_9_gram292_run0 := by decide +kernel

private theorem box27034_9_gram292_run : box27034_9_gram284_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_9_gram292_run0 :=
  box27034_9_gram292_run0_eq

private def box27034_9_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram292_run0 0 0 0 6 (184461637789600) false).map Grid.toRows)
private def box27034_9_gram292_left : Option (Grid 12) := box27034_9_gram292_leftRows.map Grid.ofRows
private theorem box27034_9_gram292_left_eq : splitChild? row27034Orientation.signs box27034_9_gram292_run0 0 0 0 6 (184461637789600) false = box27034_9_gram292_left := by decide +kernel

private def box27034_9_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram292_run0 0 0 0 6 (184461637789600) true).map Grid.toRows)
private def box27034_9_gram292_right : Option (Grid 12) := box27034_9_gram292_rightRows.map Grid.ofRows
private theorem box27034_9_gram292_right_eq : splitChild? row27034Orientation.signs box27034_9_gram292_run0 0 0 0 6 (184461637789600) true = box27034_9_gram292_right := by decide +kernel

private def box27034_9_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram292_left.bind (run row27034Orientation.signs 6 0xb410b310321021b0b120b260))).map Grid.toRows)
private def box27034_9_gram293_run0 : Option (Grid 12) := box27034_9_gram293_run0Rows.map Grid.ofRows
private theorem box27034_9_gram293_run0_eq : (box27034_9_gram292_left.bind (run row27034Orientation.signs 6 0xb410b310321021b0b120b260)) = box27034_9_gram293_run0 := by decide +kernel

private theorem box27034_9_gram293_run : box27034_9_gram292_left.bind (run row27034Orientation.signs 6 0xb410b310321021b0b120b260) = box27034_9_gram293_run0 :=
  box27034_9_gram293_run0_eq

private def box27034_9_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram293_run0 0 0 4 6 (-138420428953119) false).map Grid.toRows)
private def box27034_9_gram293_left : Option (Grid 12) := box27034_9_gram293_leftRows.map Grid.ofRows
private theorem box27034_9_gram293_left_eq : splitChild? row27034Orientation.signs box27034_9_gram293_run0 0 0 4 6 (-138420428953119) false = box27034_9_gram293_left := by decide +kernel

private def box27034_9_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram293_run0 0 0 4 6 (-138420428953119) true).map Grid.toRows)
private def box27034_9_gram293_right : Option (Grid 12) := box27034_9_gram293_rightRows.map Grid.ofRows
private theorem box27034_9_gram293_right_eq : splitChild? row27034Orientation.signs box27034_9_gram293_run0 0 0 4 6 (-138420428953119) true = box27034_9_gram293_right := by decide +kernel

private def box27034_9_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram293_left.bind (run row27034Orientation.signs 13 0x432132403210429692b3b96342b021b0b140b496639493646340))).map Grid.toRows)
private def box27034_9_gram294_run0 : Option (Grid 12) := box27034_9_gram294_run0Rows.map Grid.ofRows
private theorem box27034_9_gram294_run0_eq : (box27034_9_gram293_left.bind (run row27034Orientation.signs 13 0x432132403210429692b3b96342b021b0b140b496639493646340)) = box27034_9_gram294_run0 := by decide +kernel

private theorem box27034_9_gram294_run : box27034_9_gram293_left.bind (run row27034Orientation.signs 13 0x432132403210429692b3b96342b021b0b140b496639493646340) = box27034_9_gram294_run0 :=
  box27034_9_gram294_run0_eq

def box27034_9_gram294 : Tree 12 := .close 13 0x432132403210429692b3b96342b021b0b140b496639493646340
private theorem box27034_9_gram294_checked : box27034_9_gram294.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram293_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram294_run (by decide +kernel)

private def box27034_9_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram293_right.bind (run row27034Orientation.signs 7 0x429692b342b0b4609364b4636340))).map Grid.toRows)
private def box27034_9_gram295_run0 : Option (Grid 12) := box27034_9_gram295_run0Rows.map Grid.ofRows
private theorem box27034_9_gram295_run0_eq : (box27034_9_gram293_right.bind (run row27034Orientation.signs 7 0x429692b342b0b4609364b4636340)) = box27034_9_gram295_run0 := by decide +kernel

private theorem box27034_9_gram295_run : box27034_9_gram293_right.bind (run row27034Orientation.signs 7 0x429692b342b0b4609364b4636340) = box27034_9_gram295_run0 :=
  box27034_9_gram295_run0_eq

def box27034_9_gram295 : Tree 12 := .close 7 0x429692b342b0b4609364b4636340
private theorem box27034_9_gram295_checked : box27034_9_gram295.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram293_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram295_run (by decide +kernel)

def box27034_9_gram293 : Tree 12 := .split 6 0xb410b310321021b0b120b260 4 6 (-138420428953119) box27034_9_gram294 box27034_9_gram295
private theorem box27034_9_gram293_checked : box27034_9_gram293.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram292_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram293_run box27034_9_gram293_left_eq box27034_9_gram293_right_eq box27034_9_gram294_checked box27034_9_gram295_checked

private def box27034_9_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram292_right.bind (run row27034Orientation.signs 10 0x42b0b410b310321021b0b140b120b460b2606120))).map Grid.toRows)
private def box27034_9_gram296_run0 : Option (Grid 12) := box27034_9_gram296_run0Rows.map Grid.ofRows
private theorem box27034_9_gram296_run0_eq : (box27034_9_gram292_right.bind (run row27034Orientation.signs 10 0x42b0b410b310321021b0b140b120b460b2606120)) = box27034_9_gram296_run0 := by decide +kernel

private theorem box27034_9_gram296_run : box27034_9_gram292_right.bind (run row27034Orientation.signs 10 0x42b0b410b310321021b0b140b120b460b2606120) = box27034_9_gram296_run0 :=
  box27034_9_gram296_run0_eq

private def box27034_9_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram296_run0 0 0 4 6 (-138420428953119) false).map Grid.toRows)
private def box27034_9_gram296_left : Option (Grid 12) := box27034_9_gram296_leftRows.map Grid.ofRows
private theorem box27034_9_gram296_left_eq : splitChild? row27034Orientation.signs box27034_9_gram296_run0 0 0 4 6 (-138420428953119) false = box27034_9_gram296_left := by decide +kernel

private def box27034_9_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram296_run0 0 0 4 6 (-138420428953119) true).map Grid.toRows)
private def box27034_9_gram296_right : Option (Grid 12) := box27034_9_gram296_rightRows.map Grid.ofRows
private theorem box27034_9_gram296_right_eq : splitChild? row27034Orientation.signs box27034_9_gram296_run0 0 0 4 6 (-138420428953119) true = box27034_9_gram296_right := by decide +kernel

private def box27034_9_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram296_left.bind (run row27034Orientation.signs 1 0x1064))).map Grid.toRows)
private def box27034_9_gram297_run0 : Option (Grid 12) := box27034_9_gram297_run0Rows.map Grid.ofRows
private theorem box27034_9_gram297_run0_eq : (box27034_9_gram296_left.bind (run row27034Orientation.signs 1 0x1064)) = box27034_9_gram297_run0 := by decide +kernel

private theorem box27034_9_gram297_run : box27034_9_gram296_left.bind (run row27034Orientation.signs 1 0x1064) = box27034_9_gram297_run0 :=
  box27034_9_gram297_run0_eq

def box27034_9_gram297 : Tree 12 := .close 1 0x1064
private theorem box27034_9_gram297_checked : box27034_9_gram297.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram296_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram297_run (by decide +kernel)

private def box27034_9_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram296_right.bind (run row27034Orientation.signs 6 0x429692b3b963423193646340))).map Grid.toRows)
private def box27034_9_gram298_run0 : Option (Grid 12) := box27034_9_gram298_run0Rows.map Grid.ofRows
private theorem box27034_9_gram298_run0_eq : (box27034_9_gram296_right.bind (run row27034Orientation.signs 6 0x429692b3b963423193646340)) = box27034_9_gram298_run0 := by decide +kernel

private theorem box27034_9_gram298_run : box27034_9_gram296_right.bind (run row27034Orientation.signs 6 0x429692b3b963423193646340) = box27034_9_gram298_run0 :=
  box27034_9_gram298_run0_eq

def box27034_9_gram298 : Tree 12 := .close 6 0x429692b3b963423193646340
private theorem box27034_9_gram298_checked : box27034_9_gram298.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram296_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram298_run (by decide +kernel)

def box27034_9_gram296 : Tree 12 := .split 10 0x42b0b410b310321021b0b140b120b460b2606120 4 6 (-138420428953119) box27034_9_gram297 box27034_9_gram298
private theorem box27034_9_gram296_checked : box27034_9_gram296.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram292_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram296_run box27034_9_gram296_left_eq box27034_9_gram296_right_eq box27034_9_gram297_checked box27034_9_gram298_checked

def box27034_9_gram292 : Tree 12 := .split 1 0xb130 0 6 (184461637789600) box27034_9_gram293 box27034_9_gram296
private theorem box27034_9_gram292_checked : box27034_9_gram292.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram284_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram292_run box27034_9_gram292_left_eq box27034_9_gram292_right_eq box27034_9_gram293_checked box27034_9_gram296_checked

def box27034_9_gram284 : Tree 12 := .split 0 0x0 0 11 (89995582244037) box27034_9_gram285 box27034_9_gram292
private theorem box27034_9_gram284_checked : box27034_9_gram284.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram282_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram284_run box27034_9_gram284_left_eq box27034_9_gram284_right_eq box27034_9_gram285_checked box27034_9_gram292_checked

def box27034_9_gram282 : Tree 12 := .split 1 0x6120 4 6 (-161441033371360) box27034_9_gram283 box27034_9_gram284
private theorem box27034_9_gram282_checked : box27034_9_gram282.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram252_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram282_run box27034_9_gram282_left_eq box27034_9_gram282_right_eq box27034_9_gram283_checked box27034_9_gram284_checked

def box27034_9_gram252 : Tree 12 := .split 1 0xb310 0 6 (161441033371359) box27034_9_gram253 box27034_9_gram282
private theorem box27034_9_gram252_checked : box27034_9_gram252.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram220_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram252_run box27034_9_gram252_left_eq box27034_9_gram252_right_eq box27034_9_gram253_checked box27034_9_gram282_checked

def box27034_9_gram220 : Tree 12 := .split 2 0xb4966394 0 11 (66498250251276) box27034_9_gram221 box27034_9_gram252
theorem box27034_9_gram220_checked : box27034_9_gram220.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram219_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram220_run box27034_9_gram220_left_eq box27034_9_gram220_right_eq box27034_9_gram221_checked box27034_9_gram252_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
