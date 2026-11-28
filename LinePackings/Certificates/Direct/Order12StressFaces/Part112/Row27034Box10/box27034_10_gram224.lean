module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box10.Bounds

/-! # Gram checks for row 27034 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_10_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram223_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_10_gram224_run0 : Option (Grid 12) := box27034_10_gram224_run0Rows.map Grid.ofRows
private theorem box27034_10_gram224_run0_eq : (box27034_10_gram223_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_10_gram224_run0 := by decide +kernel

private theorem box27034_10_gram224_run : box27034_10_gram223_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_10_gram224_run0 :=
  box27034_10_gram224_run0_eq

private def box27034_10_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram224_run0 0 0 0 11 (67181168561775) false).map Grid.toRows)
private def box27034_10_gram224_left : Option (Grid 12) := box27034_10_gram224_leftRows.map Grid.ofRows
private theorem box27034_10_gram224_left_eq : splitChild? row27034Orientation.signs box27034_10_gram224_run0 0 0 0 11 (67181168561775) false = box27034_10_gram224_left := by decide +kernel

private def box27034_10_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram224_run0 0 0 0 11 (67181168561775) true).map Grid.toRows)
private def box27034_10_gram224_right : Option (Grid 12) := box27034_10_gram224_rightRows.map Grid.ofRows
private theorem box27034_10_gram224_right_eq : splitChild? row27034Orientation.signs box27034_10_gram224_run0 0 0 0 11 (67181168561775) true = box27034_10_gram224_right := by decide +kernel

private theorem box27034_10_gram225_run : box27034_10_gram224_left.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram224_left :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram224_left

private def box27034_10_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram224_left 0 0 0 6 (161990188302143) false).map Grid.toRows)
private def box27034_10_gram225_left : Option (Grid 12) := box27034_10_gram225_leftRows.map Grid.ofRows
private theorem box27034_10_gram225_left_eq : splitChild? row27034Orientation.signs box27034_10_gram224_left 0 0 0 6 (161990188302143) false = box27034_10_gram225_left := by decide +kernel

private def box27034_10_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram224_left 0 0 0 6 (161990188302143) true).map Grid.toRows)
private def box27034_10_gram225_right : Option (Grid 12) := box27034_10_gram225_rightRows.map Grid.ofRows
private theorem box27034_10_gram225_right_eq : splitChild? row27034Orientation.signs box27034_10_gram224_left 0 0 0 6 (161990188302143) true = box27034_10_gram225_right := by decide +kernel

private def box27034_10_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram225_left.bind (run row27034Orientation.signs 1 0x9062))).map Grid.toRows)
private def box27034_10_gram226_run0 : Option (Grid 12) := box27034_10_gram226_run0Rows.map Grid.ofRows
private theorem box27034_10_gram226_run0_eq : (box27034_10_gram225_left.bind (run row27034Orientation.signs 1 0x9062)) = box27034_10_gram226_run0 := by decide +kernel

private theorem box27034_10_gram226_run : box27034_10_gram225_left.bind (run row27034Orientation.signs 1 0x9062) = box27034_10_gram226_run0 :=
  box27034_10_gram226_run0_eq

private def box27034_10_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram226_run0 0 0 4 6 (-161990188302143) false).map Grid.toRows)
private def box27034_10_gram226_left : Option (Grid 12) := box27034_10_gram226_leftRows.map Grid.ofRows
private theorem box27034_10_gram226_left_eq : splitChild? row27034Orientation.signs box27034_10_gram226_run0 0 0 4 6 (-161990188302143) false = box27034_10_gram226_left := by decide +kernel

private def box27034_10_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram226_run0 0 0 4 6 (-161990188302143) true).map Grid.toRows)
private def box27034_10_gram226_right : Option (Grid 12) := box27034_10_gram226_rightRows.map Grid.ofRows
private theorem box27034_10_gram226_right_eq : splitChild? row27034Orientation.signs box27034_10_gram226_run0 0 0 4 6 (-161990188302143) true = box27034_10_gram226_right := by decide +kernel

private def box27034_10_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram226_left.bind (run row27034Orientation.signs 4 0x9364b49663946340))).map Grid.toRows)
private def box27034_10_gram227_run0 : Option (Grid 12) := box27034_10_gram227_run0Rows.map Grid.ofRows
private theorem box27034_10_gram227_run0_eq : (box27034_10_gram226_left.bind (run row27034Orientation.signs 4 0x9364b49663946340)) = box27034_10_gram227_run0 := by decide +kernel

private theorem box27034_10_gram227_run : box27034_10_gram226_left.bind (run row27034Orientation.signs 4 0x9364b49663946340) = box27034_10_gram227_run0 :=
  box27034_10_gram227_run0_eq

private def box27034_10_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram227_run0 0 0 0 11 (43736083636275) false).map Grid.toRows)
private def box27034_10_gram227_left : Option (Grid 12) := box27034_10_gram227_leftRows.map Grid.ofRows
private theorem box27034_10_gram227_left_eq : splitChild? row27034Orientation.signs box27034_10_gram227_run0 0 0 0 11 (43736083636275) false = box27034_10_gram227_left := by decide +kernel

private def box27034_10_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram227_run0 0 0 0 11 (43736083636275) true).map Grid.toRows)
private def box27034_10_gram227_right : Option (Grid 12) := box27034_10_gram227_rightRows.map Grid.ofRows
private theorem box27034_10_gram227_right_eq : splitChild? row27034Orientation.signs box27034_10_gram227_run0 0 0 0 11 (43736083636275) true = box27034_10_gram227_right := by decide +kernel

private def box27034_10_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram227_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_10_gram228_run0 : Option (Grid 12) := box27034_10_gram228_run0Rows.map Grid.ofRows
private theorem box27034_10_gram228_run0_eq : (box27034_10_gram227_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_10_gram228_run0 := by decide +kernel

private theorem box27034_10_gram228_run : box27034_10_gram227_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_10_gram228_run0 :=
  box27034_10_gram228_run0_eq

private def box27034_10_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram228_run0 0 0 0 6 (139059443395827) false).map Grid.toRows)
private def box27034_10_gram228_left : Option (Grid 12) := box27034_10_gram228_leftRows.map Grid.ofRows
private theorem box27034_10_gram228_left_eq : splitChild? row27034Orientation.signs box27034_10_gram228_run0 0 0 0 6 (139059443395827) false = box27034_10_gram228_left := by decide +kernel

private def box27034_10_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram228_run0 0 0 0 6 (139059443395827) true).map Grid.toRows)
private def box27034_10_gram228_right : Option (Grid 12) := box27034_10_gram228_rightRows.map Grid.ofRows
private theorem box27034_10_gram228_right_eq : splitChild? row27034Orientation.signs box27034_10_gram228_run0 0 0 0 6 (139059443395827) true = box27034_10_gram228_right := by decide +kernel

private def box27034_10_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram228_left.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_10_gram229_run0 : Option (Grid 12) := box27034_10_gram229_run0Rows.map Grid.ofRows
private theorem box27034_10_gram229_run0_eq : (box27034_10_gram228_left.bind (run row27034Orientation.signs 1 0xb260)) = box27034_10_gram229_run0 := by decide +kernel

private theorem box27034_10_gram229_run : box27034_10_gram228_left.bind (run row27034Orientation.signs 1 0xb260) = box27034_10_gram229_run0 :=
  box27034_10_gram229_run0_eq

private def box27034_10_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram229_run0 0 0 4 6 (-184920933208459) false).map Grid.toRows)
private def box27034_10_gram229_left : Option (Grid 12) := box27034_10_gram229_leftRows.map Grid.ofRows
private theorem box27034_10_gram229_left_eq : splitChild? row27034Orientation.signs box27034_10_gram229_run0 0 0 4 6 (-184920933208459) false = box27034_10_gram229_left := by decide +kernel

private def box27034_10_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram229_run0 0 0 4 6 (-184920933208459) true).map Grid.toRows)
private def box27034_10_gram229_right : Option (Grid 12) := box27034_10_gram229_rightRows.map Grid.ofRows
private theorem box27034_10_gram229_right_eq : splitChild? row27034Orientation.signs box27034_10_gram229_run0 0 0 4 6 (-184920933208459) true = box27034_10_gram229_right := by decide +kernel

private def box27034_10_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram229_left.bind (run row27034Orientation.signs 5 0xb094906292b6b964b460))).map Grid.toRows)
private def box27034_10_gram230_run0 : Option (Grid 12) := box27034_10_gram230_run0Rows.map Grid.ofRows
private theorem box27034_10_gram230_run0_eq : (box27034_10_gram229_left.bind (run row27034Orientation.signs 5 0xb094906292b6b964b460)) = box27034_10_gram230_run0 := by decide +kernel

private theorem box27034_10_gram230_run : box27034_10_gram229_left.bind (run row27034Orientation.signs 5 0xb094906292b6b964b460) = box27034_10_gram230_run0 :=
  box27034_10_gram230_run0_eq

def box27034_10_gram230 : Tree 12 := .close 5 0xb094906292b6b964b460
private theorem box27034_10_gram230_checked : box27034_10_gram230.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram229_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram230_run (by decide +kernel)

private def box27034_10_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram229_right.bind (run row27034Orientation.signs 9 0x9064906292b092b690b4b9649063b4606340))).map Grid.toRows)
private def box27034_10_gram231_run0 : Option (Grid 12) := box27034_10_gram231_run0Rows.map Grid.ofRows
private theorem box27034_10_gram231_run0_eq : (box27034_10_gram229_right.bind (run row27034Orientation.signs 9 0x9064906292b092b690b4b9649063b4606340)) = box27034_10_gram231_run0 := by decide +kernel

private theorem box27034_10_gram231_run : box27034_10_gram229_right.bind (run row27034Orientation.signs 9 0x9064906292b092b690b4b9649063b4606340) = box27034_10_gram231_run0 :=
  box27034_10_gram231_run0_eq

def box27034_10_gram231 : Tree 12 := .close 9 0x9064906292b092b690b4b9649063b4606340
private theorem box27034_10_gram231_checked : box27034_10_gram231.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram229_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram231_run (by decide +kernel)

def box27034_10_gram229 : Tree 12 := .split 1 0xb260 4 6 (-184920933208459) box27034_10_gram230 box27034_10_gram231
private theorem box27034_10_gram229_checked : box27034_10_gram229.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram228_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram229_run box27034_10_gram229_left_eq box27034_10_gram229_right_eq box27034_10_gram230_checked box27034_10_gram231_checked

private def box27034_10_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram228_right.bind (run row27034Orientation.signs 10 0xb240429692b0906292b690b4b9649063b460b260))).map Grid.toRows)
private def box27034_10_gram232_run0 : Option (Grid 12) := box27034_10_gram232_run0Rows.map Grid.ofRows
private theorem box27034_10_gram232_run0_eq : (box27034_10_gram228_right.bind (run row27034Orientation.signs 10 0xb240429692b0906292b690b4b9649063b460b260)) = box27034_10_gram232_run0 := by decide +kernel

private theorem box27034_10_gram232_run : box27034_10_gram228_right.bind (run row27034Orientation.signs 10 0xb240429692b0906292b690b4b9649063b460b260) = box27034_10_gram232_run0 :=
  box27034_10_gram232_run0_eq

def box27034_10_gram232 : Tree 12 := .close 10 0xb240429692b0906292b690b4b9649063b460b260
private theorem box27034_10_gram232_checked : box27034_10_gram232.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram228_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram232_run (by decide +kernel)

def box27034_10_gram228 : Tree 12 := .split 1 0xb410 0 6 (139059443395827) box27034_10_gram229 box27034_10_gram232
private theorem box27034_10_gram228_checked : box27034_10_gram228.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram227_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram228_run box27034_10_gram228_left_eq box27034_10_gram228_right_eq box27034_10_gram229_checked box27034_10_gram232_checked

private def box27034_10_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram227_right.bind (run row27034Orientation.signs 3 0xb310b140b410))).map Grid.toRows)
private def box27034_10_gram233_run0 : Option (Grid 12) := box27034_10_gram233_run0Rows.map Grid.ofRows
private theorem box27034_10_gram233_run0_eq : (box27034_10_gram227_right.bind (run row27034Orientation.signs 3 0xb310b140b410)) = box27034_10_gram233_run0 := by decide +kernel

private theorem box27034_10_gram233_run : box27034_10_gram227_right.bind (run row27034Orientation.signs 3 0xb310b140b410) = box27034_10_gram233_run0 :=
  box27034_10_gram233_run0_eq

private def box27034_10_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram233_run0 0 0 0 6 (139059443395827) false).map Grid.toRows)
private def box27034_10_gram233_left : Option (Grid 12) := box27034_10_gram233_leftRows.map Grid.ofRows
private theorem box27034_10_gram233_left_eq : splitChild? row27034Orientation.signs box27034_10_gram233_run0 0 0 0 6 (139059443395827) false = box27034_10_gram233_left := by decide +kernel

private def box27034_10_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram233_run0 0 0 0 6 (139059443395827) true).map Grid.toRows)
private def box27034_10_gram233_right : Option (Grid 12) := box27034_10_gram233_rightRows.map Grid.ofRows
private theorem box27034_10_gram233_right_eq : splitChild? row27034Orientation.signs box27034_10_gram233_run0 0 0 0 6 (139059443395827) true = box27034_10_gram233_right := by decide +kernel

private def box27034_10_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram233_left.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_10_gram234_run0 : Option (Grid 12) := box27034_10_gram234_run0Rows.map Grid.ofRows
private theorem box27034_10_gram234_run0_eq : (box27034_10_gram233_left.bind (run row27034Orientation.signs 1 0xb260)) = box27034_10_gram234_run0 := by decide +kernel

private theorem box27034_10_gram234_run : box27034_10_gram233_left.bind (run row27034Orientation.signs 1 0xb260) = box27034_10_gram234_run0 :=
  box27034_10_gram234_run0_eq

private def box27034_10_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram234_run0 0 0 4 6 (-184920933208459) false).map Grid.toRows)
private def box27034_10_gram234_left : Option (Grid 12) := box27034_10_gram234_leftRows.map Grid.ofRows
private theorem box27034_10_gram234_left_eq : splitChild? row27034Orientation.signs box27034_10_gram234_run0 0 0 4 6 (-184920933208459) false = box27034_10_gram234_left := by decide +kernel

private def box27034_10_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram234_run0 0 0 4 6 (-184920933208459) true).map Grid.toRows)
private def box27034_10_gram234_right : Option (Grid 12) := box27034_10_gram234_rightRows.map Grid.ofRows
private theorem box27034_10_gram234_right_eq : splitChild? row27034Orientation.signs box27034_10_gram234_run0 0 0 4 6 (-184920933208459) true = box27034_10_gram234_right := by decide +kernel

private def box27034_10_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram234_left.bind (run row27034Orientation.signs 13 0x3194916292b090b4b9639063906221b0b140b496639463406140))).map Grid.toRows)
private def box27034_10_gram235_run0 : Option (Grid 12) := box27034_10_gram235_run0Rows.map Grid.ofRows
private theorem box27034_10_gram235_run0_eq : (box27034_10_gram234_left.bind (run row27034Orientation.signs 13 0x3194916292b090b4b9639063906221b0b140b496639463406140)) = box27034_10_gram235_run0 := by decide +kernel

private theorem box27034_10_gram235_run : box27034_10_gram234_left.bind (run row27034Orientation.signs 13 0x3194916292b090b4b9639063906221b0b140b496639463406140) = box27034_10_gram235_run0 :=
  box27034_10_gram235_run0_eq

def box27034_10_gram235 : Tree 12 := .close 13 0x3194916292b090b4b9639063906221b0b140b496639463406140
private theorem box27034_10_gram235_checked : box27034_10_gram235.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram234_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram235_run (by decide +kernel)

private def box27034_10_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram234_right.bind (run row27034Orientation.signs 8 0x9064906292b0b96090b4b9649063b460))).map Grid.toRows)
private def box27034_10_gram236_run0 : Option (Grid 12) := box27034_10_gram236_run0Rows.map Grid.ofRows
private theorem box27034_10_gram236_run0_eq : (box27034_10_gram234_right.bind (run row27034Orientation.signs 8 0x9064906292b0b96090b4b9649063b460)) = box27034_10_gram236_run0 := by decide +kernel

private theorem box27034_10_gram236_run : box27034_10_gram234_right.bind (run row27034Orientation.signs 8 0x9064906292b0b96090b4b9649063b460) = box27034_10_gram236_run0 :=
  box27034_10_gram236_run0_eq

def box27034_10_gram236 : Tree 12 := .close 8 0x9064906292b0b96090b4b9649063b460
private theorem box27034_10_gram236_checked : box27034_10_gram236.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram234_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram236_run (by decide +kernel)

def box27034_10_gram234 : Tree 12 := .split 1 0xb260 4 6 (-184920933208459) box27034_10_gram235 box27034_10_gram236
private theorem box27034_10_gram234_checked : box27034_10_gram234.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram233_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram234_run box27034_10_gram234_left_eq box27034_10_gram234_right_eq box27034_10_gram235_checked box27034_10_gram236_checked

private def box27034_10_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram233_right.bind (run row27034Orientation.signs 23 0x32403210429692b43241423121b0b490b140b4204296906292b03210b9639063906221b092b69364b963b2606340))).map Grid.toRows)
private def box27034_10_gram237_run0 : Option (Grid 12) := box27034_10_gram237_run0Rows.map Grid.ofRows
private theorem box27034_10_gram237_run0_eq : (box27034_10_gram233_right.bind (run row27034Orientation.signs 23 0x32403210429692b43241423121b0b490b140b4204296906292b03210b9639063906221b092b69364b963b2606340)) = box27034_10_gram237_run0 := by decide +kernel

private theorem box27034_10_gram237_run : box27034_10_gram233_right.bind (run row27034Orientation.signs 23 0x32403210429692b43241423121b0b490b140b4204296906292b03210b9639063906221b092b69364b963b2606340) = box27034_10_gram237_run0 :=
  box27034_10_gram237_run0_eq

def box27034_10_gram237 : Tree 12 := .close 23 0x32403210429692b43241423121b0b490b140b4204296906292b03210b9639063906221b092b69364b963b2606340
private theorem box27034_10_gram237_checked : box27034_10_gram237.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram233_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram237_run (by decide +kernel)

def box27034_10_gram233 : Tree 12 := .split 3 0xb310b140b410 0 6 (139059443395827) box27034_10_gram234 box27034_10_gram237
private theorem box27034_10_gram233_checked : box27034_10_gram233.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram227_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram233_run box27034_10_gram233_left_eq box27034_10_gram233_right_eq box27034_10_gram234_checked box27034_10_gram237_checked

def box27034_10_gram227 : Tree 12 := .split 4 0x9364b49663946340 0 11 (43736083636275) box27034_10_gram228 box27034_10_gram233
private theorem box27034_10_gram227_checked : box27034_10_gram227.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram226_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram227_run box27034_10_gram227_left_eq box27034_10_gram227_right_eq box27034_10_gram228_checked box27034_10_gram233_checked

private theorem box27034_10_gram238_run : box27034_10_gram226_right.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram226_right :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram226_right

private def box27034_10_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram226_right 0 0 0 11 (43736083636275) false).map Grid.toRows)
private def box27034_10_gram238_left : Option (Grid 12) := box27034_10_gram238_leftRows.map Grid.ofRows
private theorem box27034_10_gram238_left_eq : splitChild? row27034Orientation.signs box27034_10_gram226_right 0 0 0 11 (43736083636275) false = box27034_10_gram238_left := by decide +kernel

private def box27034_10_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram226_right 0 0 0 11 (43736083636275) true).map Grid.toRows)
private def box27034_10_gram238_right : Option (Grid 12) := box27034_10_gram238_rightRows.map Grid.ofRows
private theorem box27034_10_gram238_right_eq : splitChild? row27034Orientation.signs box27034_10_gram226_right 0 0 0 11 (43736083636275) true = box27034_10_gram238_right := by decide +kernel

private def box27034_10_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram238_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_10_gram239_run0 : Option (Grid 12) := box27034_10_gram239_run0Rows.map Grid.ofRows
private theorem box27034_10_gram239_run0_eq : (box27034_10_gram238_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_10_gram239_run0 := by decide +kernel

private theorem box27034_10_gram239_run : box27034_10_gram238_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_10_gram239_run0 :=
  box27034_10_gram239_run0_eq

private def box27034_10_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram239_run0 0 0 0 6 (139059443395827) false).map Grid.toRows)
private def box27034_10_gram239_left : Option (Grid 12) := box27034_10_gram239_leftRows.map Grid.ofRows
private theorem box27034_10_gram239_left_eq : splitChild? row27034Orientation.signs box27034_10_gram239_run0 0 0 0 6 (139059443395827) false = box27034_10_gram239_left := by decide +kernel

private def box27034_10_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram239_run0 0 0 0 6 (139059443395827) true).map Grid.toRows)
private def box27034_10_gram239_right : Option (Grid 12) := box27034_10_gram239_rightRows.map Grid.ofRows
private theorem box27034_10_gram239_right_eq : splitChild? row27034Orientation.signs box27034_10_gram239_run0 0 0 0 6 (139059443395827) true = box27034_10_gram239_right := by decide +kernel

private def box27034_10_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram239_left.bind (run row27034Orientation.signs 15 0x6420429692b3b96393646340631061b0b3403240b14042b0b460b2606140))).map Grid.toRows)
private def box27034_10_gram240_run0 : Option (Grid 12) := box27034_10_gram240_run0Rows.map Grid.ofRows
private theorem box27034_10_gram240_run0_eq : (box27034_10_gram239_left.bind (run row27034Orientation.signs 15 0x6420429692b3b96393646340631061b0b3403240b14042b0b460b2606140)) = box27034_10_gram240_run0 := by decide +kernel

private theorem box27034_10_gram240_run : box27034_10_gram239_left.bind (run row27034Orientation.signs 15 0x6420429692b3b96393646340631061b0b3403240b14042b0b460b2606140) = box27034_10_gram240_run0 :=
  box27034_10_gram240_run0_eq

def box27034_10_gram240 : Tree 12 := .close 15 0x6420429692b3b96393646340631061b0b3403240b14042b0b460b2606140
private theorem box27034_10_gram240_checked : box27034_10_gram240.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram239_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram240_run (by decide +kernel)

private def box27034_10_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram239_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_10_gram241_run0 : Option (Grid 12) := box27034_10_gram241_run0Rows.map Grid.ofRows
private theorem box27034_10_gram241_run0_eq : (box27034_10_gram239_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_10_gram241_run0 := by decide +kernel

private theorem box27034_10_gram241_run : box27034_10_gram239_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_10_gram241_run0 :=
  box27034_10_gram241_run0_eq

private def box27034_10_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram241_run0 0 0 4 6 (-139059443395828) false).map Grid.toRows)
private def box27034_10_gram241_left : Option (Grid 12) := box27034_10_gram241_leftRows.map Grid.ofRows
private theorem box27034_10_gram241_left_eq : splitChild? row27034Orientation.signs box27034_10_gram241_run0 0 0 4 6 (-139059443395828) false = box27034_10_gram241_left := by decide +kernel

private def box27034_10_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram241_run0 0 0 4 6 (-139059443395828) true).map Grid.toRows)
private def box27034_10_gram241_right : Option (Grid 12) := box27034_10_gram241_rightRows.map Grid.ofRows
private theorem box27034_10_gram241_right_eq : splitChild? row27034Orientation.signs box27034_10_gram241_run0 0 0 4 6 (-139059443395828) true = box27034_10_gram241_right := by decide +kernel

private def box27034_10_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram241_left.bind (run row27034Orientation.signs 7 0x429692b092b690b6b96442b0b460))).map Grid.toRows)
private def box27034_10_gram242_run0 : Option (Grid 12) := box27034_10_gram242_run0Rows.map Grid.ofRows
private theorem box27034_10_gram242_run0_eq : (box27034_10_gram241_left.bind (run row27034Orientation.signs 7 0x429692b092b690b6b96442b0b460)) = box27034_10_gram242_run0 := by decide +kernel

private theorem box27034_10_gram242_run : box27034_10_gram241_left.bind (run row27034Orientation.signs 7 0x429692b092b690b6b96442b0b460) = box27034_10_gram242_run0 :=
  box27034_10_gram242_run0_eq

def box27034_10_gram242 : Tree 12 := .close 7 0x429692b092b690b6b96442b0b460
private theorem box27034_10_gram242_checked : box27034_10_gram242.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram241_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram242_run (by decide +kernel)

private def box27034_10_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram241_right.bind (run row27034Orientation.signs 7 0x9064906292b690b4b9649064b460))).map Grid.toRows)
private def box27034_10_gram243_run0 : Option (Grid 12) := box27034_10_gram243_run0Rows.map Grid.ofRows
private theorem box27034_10_gram243_run0_eq : (box27034_10_gram241_right.bind (run row27034Orientation.signs 7 0x9064906292b690b4b9649064b460)) = box27034_10_gram243_run0 := by decide +kernel

private theorem box27034_10_gram243_run : box27034_10_gram241_right.bind (run row27034Orientation.signs 7 0x9064906292b690b4b9649064b460) = box27034_10_gram243_run0 :=
  box27034_10_gram243_run0_eq

def box27034_10_gram243 : Tree 12 := .close 7 0x9064906292b690b4b9649064b460
private theorem box27034_10_gram243_checked : box27034_10_gram243.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram241_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram243_run (by decide +kernel)

def box27034_10_gram241 : Tree 12 := .split 1 0xb260 4 6 (-139059443395828) box27034_10_gram242 box27034_10_gram243
private theorem box27034_10_gram241_checked : box27034_10_gram241.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram239_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram241_run box27034_10_gram241_left_eq box27034_10_gram241_right_eq box27034_10_gram242_checked box27034_10_gram243_checked

def box27034_10_gram239 : Tree 12 := .split 1 0xb410 0 6 (139059443395827) box27034_10_gram240 box27034_10_gram241
private theorem box27034_10_gram239_checked : box27034_10_gram239.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram238_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram239_run box27034_10_gram239_left_eq box27034_10_gram239_right_eq box27034_10_gram240_checked box27034_10_gram241_checked

private def box27034_10_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram238_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_10_gram244_run0 : Option (Grid 12) := box27034_10_gram244_run0Rows.map Grid.ofRows
private theorem box27034_10_gram244_run0_eq : (box27034_10_gram238_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_10_gram244_run0 := by decide +kernel

private theorem box27034_10_gram244_run : box27034_10_gram238_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_10_gram244_run0 :=
  box27034_10_gram244_run0_eq

private def box27034_10_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram244_run0 0 0 0 6 (139059443395827) false).map Grid.toRows)
private def box27034_10_gram244_left : Option (Grid 12) := box27034_10_gram244_leftRows.map Grid.ofRows
private theorem box27034_10_gram244_left_eq : splitChild? row27034Orientation.signs box27034_10_gram244_run0 0 0 0 6 (139059443395827) false = box27034_10_gram244_left := by decide +kernel

private def box27034_10_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram244_run0 0 0 0 6 (139059443395827) true).map Grid.toRows)
private def box27034_10_gram244_right : Option (Grid 12) := box27034_10_gram244_rightRows.map Grid.ofRows
private theorem box27034_10_gram244_right_eq : splitChild? row27034Orientation.signs box27034_10_gram244_run0 0 0 0 6 (139059443395827) true = box27034_10_gram244_right := by decide +kernel

private def box27034_10_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram244_left.bind (run row27034Orientation.signs 18 0x62406420429692b3b96363406310936461b0b3403240b140631042b0b460b26063406140))).map Grid.toRows)
private def box27034_10_gram245_run0 : Option (Grid 12) := box27034_10_gram245_run0Rows.map Grid.ofRows
private theorem box27034_10_gram245_run0_eq : (box27034_10_gram244_left.bind (run row27034Orientation.signs 18 0x62406420429692b3b96363406310936461b0b3403240b140631042b0b460b26063406140)) = box27034_10_gram245_run0 := by decide +kernel

private theorem box27034_10_gram245_run : box27034_10_gram244_left.bind (run row27034Orientation.signs 18 0x62406420429692b3b96363406310936461b0b3403240b140631042b0b460b26063406140) = box27034_10_gram245_run0 :=
  box27034_10_gram245_run0_eq

def box27034_10_gram245 : Tree 12 := .close 18 0x62406420429692b3b96363406310936461b0b3403240b140631042b0b460b26063406140
private theorem box27034_10_gram245_checked : box27034_10_gram245.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram244_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram245_run (by decide +kernel)

private def box27034_10_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram244_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_10_gram246_run0 : Option (Grid 12) := box27034_10_gram246_run0Rows.map Grid.ofRows
private theorem box27034_10_gram246_run0_eq : (box27034_10_gram244_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_10_gram246_run0 := by decide +kernel

private theorem box27034_10_gram246_run : box27034_10_gram244_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_10_gram246_run0 :=
  box27034_10_gram246_run0_eq

private def box27034_10_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram246_run0 0 0 4 6 (-139059443395828) false).map Grid.toRows)
private def box27034_10_gram246_left : Option (Grid 12) := box27034_10_gram246_leftRows.map Grid.ofRows
private theorem box27034_10_gram246_left_eq : splitChild? row27034Orientation.signs box27034_10_gram246_run0 0 0 4 6 (-139059443395828) false = box27034_10_gram246_left := by decide +kernel

private def box27034_10_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram246_run0 0 0 4 6 (-139059443395828) true).map Grid.toRows)
private def box27034_10_gram246_right : Option (Grid 12) := box27034_10_gram246_rightRows.map Grid.ofRows
private theorem box27034_10_gram246_right_eq : splitChild? row27034Orientation.signs box27034_10_gram246_run0 0 0 4 6 (-139059443395828) true = box27034_10_gram246_right := by decide +kernel

private def box27034_10_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram246_left.bind (run row27034Orientation.signs 6 0x6420429692b6b96442b0b460))).map Grid.toRows)
private def box27034_10_gram247_run0 : Option (Grid 12) := box27034_10_gram247_run0Rows.map Grid.ofRows
private theorem box27034_10_gram247_run0_eq : (box27034_10_gram246_left.bind (run row27034Orientation.signs 6 0x6420429692b6b96442b0b460)) = box27034_10_gram247_run0 := by decide +kernel

private theorem box27034_10_gram247_run : box27034_10_gram246_left.bind (run row27034Orientation.signs 6 0x6420429692b6b96442b0b460) = box27034_10_gram247_run0 :=
  box27034_10_gram247_run0_eq

def box27034_10_gram247 : Tree 12 := .close 6 0x6420429692b6b96442b0b460
private theorem box27034_10_gram247_checked : box27034_10_gram247.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram246_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram247_run (by decide +kernel)

private def box27034_10_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram246_right.bind (run row27034Orientation.signs 11 0x926492b3b963b340324042969364926442b0b4606340))).map Grid.toRows)
private def box27034_10_gram248_run0 : Option (Grid 12) := box27034_10_gram248_run0Rows.map Grid.ofRows
private theorem box27034_10_gram248_run0_eq : (box27034_10_gram246_right.bind (run row27034Orientation.signs 11 0x926492b3b963b340324042969364926442b0b4606340)) = box27034_10_gram248_run0 := by decide +kernel

private theorem box27034_10_gram248_run : box27034_10_gram246_right.bind (run row27034Orientation.signs 11 0x926492b3b963b340324042969364926442b0b4606340) = box27034_10_gram248_run0 :=
  box27034_10_gram248_run0_eq

def box27034_10_gram248 : Tree 12 := .close 11 0x926492b3b963b340324042969364926442b0b4606340
private theorem box27034_10_gram248_checked : box27034_10_gram248.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram246_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram248_run (by decide +kernel)

def box27034_10_gram246 : Tree 12 := .split 1 0xb260 4 6 (-139059443395828) box27034_10_gram247 box27034_10_gram248
private theorem box27034_10_gram246_checked : box27034_10_gram246.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram244_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram246_run box27034_10_gram246_left_eq box27034_10_gram246_right_eq box27034_10_gram247_checked box27034_10_gram248_checked

def box27034_10_gram244 : Tree 12 := .split 1 0xb410 0 6 (139059443395827) box27034_10_gram245 box27034_10_gram246
private theorem box27034_10_gram244_checked : box27034_10_gram244.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram238_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram244_run box27034_10_gram244_left_eq box27034_10_gram244_right_eq box27034_10_gram245_checked box27034_10_gram246_checked

def box27034_10_gram238 : Tree 12 := .split 0 0x0 0 11 (43736083636275) box27034_10_gram239 box27034_10_gram244
private theorem box27034_10_gram238_checked : box27034_10_gram238.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram226_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram238_run box27034_10_gram238_left_eq box27034_10_gram238_right_eq box27034_10_gram239_checked box27034_10_gram244_checked

def box27034_10_gram226 : Tree 12 := .split 1 0x9062 4 6 (-161990188302143) box27034_10_gram227 box27034_10_gram238
private theorem box27034_10_gram226_checked : box27034_10_gram226.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram225_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram226_run box27034_10_gram226_left_eq box27034_10_gram226_right_eq box27034_10_gram227_checked box27034_10_gram238_checked

private def box27034_10_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram225_right.bind (run row27034Orientation.signs 6 0xb14032104261216061406120))).map Grid.toRows)
private def box27034_10_gram249_run0 : Option (Grid 12) := box27034_10_gram249_run0Rows.map Grid.ofRows
private theorem box27034_10_gram249_run0_eq : (box27034_10_gram225_right.bind (run row27034Orientation.signs 6 0xb14032104261216061406120)) = box27034_10_gram249_run0 := by decide +kernel

private theorem box27034_10_gram249_run : box27034_10_gram225_right.bind (run row27034Orientation.signs 6 0xb14032104261216061406120) = box27034_10_gram249_run0 :=
  box27034_10_gram249_run0_eq

private def box27034_10_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram249_run0 0 0 4 6 (-161990188302143) false).map Grid.toRows)
private def box27034_10_gram249_left : Option (Grid 12) := box27034_10_gram249_leftRows.map Grid.ofRows
private theorem box27034_10_gram249_left_eq : splitChild? row27034Orientation.signs box27034_10_gram249_run0 0 0 4 6 (-161990188302143) false = box27034_10_gram249_left := by decide +kernel

private def box27034_10_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram249_run0 0 0 4 6 (-161990188302143) true).map Grid.toRows)
private def box27034_10_gram249_right : Option (Grid 12) := box27034_10_gram249_rightRows.map Grid.ofRows
private theorem box27034_10_gram249_right_eq : splitChild? row27034Orientation.signs box27034_10_gram249_run0 0 0 4 6 (-161990188302143) true = box27034_10_gram249_right := by decide +kernel

private def box27034_10_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram249_left.bind (run row27034Orientation.signs 31 0x4230321042963296936492b1b261643121b06340b1406140b964916460b2b062b2616431b4602160b1406140b4106310639460b2b062b261b46021606140))).map Grid.toRows)
private def box27034_10_gram250_run0 : Option (Grid 12) := box27034_10_gram250_run0Rows.map Grid.ofRows
private theorem box27034_10_gram250_run0_eq : (box27034_10_gram249_left.bind (run row27034Orientation.signs 31 0x4230321042963296936492b1b261643121b06340b1406140b964916460b2b062b2616431b4602160b1406140b4106310639460b2b062b261b46021606140)) = box27034_10_gram250_run0 := by decide +kernel

private theorem box27034_10_gram250_run : box27034_10_gram249_left.bind (run row27034Orientation.signs 31 0x4230321042963296936492b1b261643121b06340b1406140b964916460b2b062b2616431b4602160b1406140b4106310639460b2b062b261b46021606140) = box27034_10_gram250_run0 :=
  box27034_10_gram250_run0_eq

def box27034_10_gram250 : Tree 12 := .close 31 0x4230321042963296936492b1b261643121b06340b1406140b964916460b2b062b2616431b4602160b1406140b4106310639460b2b062b261b46021606140
private theorem box27034_10_gram250_checked : box27034_10_gram250.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram249_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram250_run (by decide +kernel)

private theorem box27034_10_gram251_run : box27034_10_gram249_right.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram249_right :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram249_right

private def box27034_10_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram249_right 0 0 0 6 (184920933208458) false).map Grid.toRows)
private def box27034_10_gram251_left : Option (Grid 12) := box27034_10_gram251_leftRows.map Grid.ofRows
private theorem box27034_10_gram251_left_eq : splitChild? row27034Orientation.signs box27034_10_gram249_right 0 0 0 6 (184920933208458) false = box27034_10_gram251_left := by decide +kernel

private def box27034_10_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram249_right 0 0 0 6 (184920933208458) true).map Grid.toRows)
private def box27034_10_gram251_right : Option (Grid 12) := box27034_10_gram251_rightRows.map Grid.ofRows
private theorem box27034_10_gram251_right_eq : splitChild? row27034Orientation.signs box27034_10_gram249_right 0 0 0 6 (184920933208458) true = box27034_10_gram251_right := by decide +kernel

private def box27034_10_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram251_left.bind (run row27034Orientation.signs 8 0xb260b410b06242b0b260b41042312160))).map Grid.toRows)
private def box27034_10_gram252_run0 : Option (Grid 12) := box27034_10_gram252_run0Rows.map Grid.ofRows
private theorem box27034_10_gram252_run0_eq : (box27034_10_gram251_left.bind (run row27034Orientation.signs 8 0xb260b410b06242b0b260b41042312160)) = box27034_10_gram252_run0 := by decide +kernel

private theorem box27034_10_gram252_run : box27034_10_gram251_left.bind (run row27034Orientation.signs 8 0xb260b410b06242b0b260b41042312160) = box27034_10_gram252_run0 :=
  box27034_10_gram252_run0_eq

private def box27034_10_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram252_run0 0 0 4 6 (-139059443395828) false).map Grid.toRows)
private def box27034_10_gram252_left : Option (Grid 12) := box27034_10_gram252_leftRows.map Grid.ofRows
private theorem box27034_10_gram252_left_eq : splitChild? row27034Orientation.signs box27034_10_gram252_run0 0 0 4 6 (-139059443395828) false = box27034_10_gram252_left := by decide +kernel

private def box27034_10_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram252_run0 0 0 4 6 (-139059443395828) true).map Grid.toRows)
private def box27034_10_gram252_right : Option (Grid 12) := box27034_10_gram252_rightRows.map Grid.ofRows
private theorem box27034_10_gram252_right_eq : splitChild? row27034Orientation.signs box27034_10_gram252_run0 0 0 4 6 (-139059443395828) true = box27034_10_gram252_right := by decide +kernel

private def box27034_10_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram252_left.bind (run row27034Orientation.signs 18 0x423032104296329692b4b261b1402140b4204296936492b66394b964b460216063406140))).map Grid.toRows)
private def box27034_10_gram253_run0 : Option (Grid 12) := box27034_10_gram253_run0Rows.map Grid.ofRows
private theorem box27034_10_gram253_run0_eq : (box27034_10_gram252_left.bind (run row27034Orientation.signs 18 0x423032104296329692b4b261b1402140b4204296936492b66394b964b460216063406140)) = box27034_10_gram253_run0 := by decide +kernel

private theorem box27034_10_gram253_run : box27034_10_gram252_left.bind (run row27034Orientation.signs 18 0x423032104296329692b4b261b1402140b4204296936492b66394b964b460216063406140) = box27034_10_gram253_run0 :=
  box27034_10_gram253_run0_eq

def box27034_10_gram253 : Tree 12 := .close 18 0x423032104296329692b4b261b1402140b4204296936492b66394b964b460216063406140
private theorem box27034_10_gram253_checked : box27034_10_gram253.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram252_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram253_run (by decide +kernel)

private def box27034_10_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram252_right.bind (run row27034Orientation.signs 9 0x429692319143321093644260216063406140))).map Grid.toRows)
private def box27034_10_gram254_run0 : Option (Grid 12) := box27034_10_gram254_run0Rows.map Grid.ofRows
private theorem box27034_10_gram254_run0_eq : (box27034_10_gram252_right.bind (run row27034Orientation.signs 9 0x429692319143321093644260216063406140)) = box27034_10_gram254_run0 := by decide +kernel

private theorem box27034_10_gram254_run : box27034_10_gram252_right.bind (run row27034Orientation.signs 9 0x429692319143321093644260216063406140) = box27034_10_gram254_run0 :=
  box27034_10_gram254_run0_eq

def box27034_10_gram254 : Tree 12 := .close 9 0x429692319143321093644260216063406140
private theorem box27034_10_gram254_checked : box27034_10_gram254.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram252_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram254_run (by decide +kernel)

def box27034_10_gram252 : Tree 12 := .split 8 0xb260b410b06242b0b260b41042312160 4 6 (-139059443395828) box27034_10_gram253 box27034_10_gram254
private theorem box27034_10_gram252_checked : box27034_10_gram252.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram251_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram252_run box27034_10_gram252_left_eq box27034_10_gram252_right_eq box27034_10_gram253_checked box27034_10_gram254_checked

private def box27034_10_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram251_right.bind (run row27034Orientation.signs 32 0x92646493926393629231423142b032b021b0b260b160b140631032109364916460b2b06221b0b460b260b340b1406140b4106410631060b2b062b261b460b160216061406120))).map Grid.toRows)
private def box27034_10_gram255_run0 : Option (Grid 12) := box27034_10_gram255_run0Rows.map Grid.ofRows
private theorem box27034_10_gram255_run0_eq : (box27034_10_gram251_right.bind (run row27034Orientation.signs 32 0x92646493926393629231423142b032b021b0b260b160b140631032109364916460b2b06221b0b460b260b340b1406140b4106410631060b2b062b261b460b160216061406120)) = box27034_10_gram255_run0 := by decide +kernel

private def box27034_10_gram255_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram255_run0.bind (run row27034Orientation.signs 3 0x926464939263))).map Grid.toRows)
private def box27034_10_gram255_run32 : Option (Grid 12) := box27034_10_gram255_run32Rows.map Grid.ofRows
private theorem box27034_10_gram255_run32_eq : (box27034_10_gram255_run0.bind (run row27034Orientation.signs 3 0x926464939263)) = box27034_10_gram255_run32 := by decide +kernel

private theorem box27034_10_gram255_run : box27034_10_gram251_right.bind (run row27034Orientation.signs 35 0x92646493926393629231423142b032b021b0b260b160b140631032109364916460b2b06221b0b460b260b340b1406140b4106410631060b2b062b261b460b160216061406120) = box27034_10_gram255_run32 :=
  run_from_eq row27034Orientation.signs 32 3 0x92646493926393629231423142b032b021b0b260b160b140631032109364916460b2b06221b0b460b260b340b1406140b4106410631060b2b062b261b460b160216061406120 box27034_10_gram255_run0_eq (box27034_10_gram255_run32_eq)

def box27034_10_gram255 : Tree 12 := .close 35 0x92646493926393629231423142b032b021b0b260b160b140631032109364916460b2b06221b0b460b260b340b1406140b4106410631060b2b062b261b460b160216061406120
private theorem box27034_10_gram255_checked : box27034_10_gram255.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram251_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram255_run (by decide +kernel)

def box27034_10_gram251 : Tree 12 := .split 0 0x0 0 6 (184920933208458) box27034_10_gram252 box27034_10_gram255
private theorem box27034_10_gram251_checked : box27034_10_gram251.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram249_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram251_run box27034_10_gram251_left_eq box27034_10_gram251_right_eq box27034_10_gram252_checked box27034_10_gram255_checked

def box27034_10_gram249 : Tree 12 := .split 6 0xb14032104261216061406120 4 6 (-161990188302143) box27034_10_gram250 box27034_10_gram251
private theorem box27034_10_gram249_checked : box27034_10_gram249.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram225_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram249_run box27034_10_gram249_left_eq box27034_10_gram249_right_eq box27034_10_gram250_checked box27034_10_gram251_checked

def box27034_10_gram225 : Tree 12 := .split 0 0x0 0 6 (161990188302143) box27034_10_gram226 box27034_10_gram249
private theorem box27034_10_gram225_checked : box27034_10_gram225.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram224_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram225_run box27034_10_gram225_left_eq box27034_10_gram225_right_eq box27034_10_gram226_checked box27034_10_gram249_checked

private def box27034_10_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram224_right.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_10_gram256_run0 : Option (Grid 12) := box27034_10_gram256_run0Rows.map Grid.ofRows
private theorem box27034_10_gram256_run0_eq : (box27034_10_gram224_right.bind (run row27034Orientation.signs 1 0xb310)) = box27034_10_gram256_run0 := by decide +kernel

private theorem box27034_10_gram256_run : box27034_10_gram224_right.bind (run row27034Orientation.signs 1 0xb310) = box27034_10_gram256_run0 :=
  box27034_10_gram256_run0_eq

private def box27034_10_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram256_run0 0 0 0 6 (161990188302143) false).map Grid.toRows)
private def box27034_10_gram256_left : Option (Grid 12) := box27034_10_gram256_leftRows.map Grid.ofRows
private theorem box27034_10_gram256_left_eq : splitChild? row27034Orientation.signs box27034_10_gram256_run0 0 0 0 6 (161990188302143) false = box27034_10_gram256_left := by decide +kernel

private def box27034_10_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram256_run0 0 0 0 6 (161990188302143) true).map Grid.toRows)
private def box27034_10_gram256_right : Option (Grid 12) := box27034_10_gram256_rightRows.map Grid.ofRows
private theorem box27034_10_gram256_right_eq : splitChild? row27034Orientation.signs box27034_10_gram256_run0 0 0 0 6 (161990188302143) true = box27034_10_gram256_right := by decide +kernel

private theorem box27034_10_gram257_run : box27034_10_gram256_left.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram256_left :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram256_left

private def box27034_10_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram256_left 0 0 4 6 (-161990188302143) false).map Grid.toRows)
private def box27034_10_gram257_left : Option (Grid 12) := box27034_10_gram257_leftRows.map Grid.ofRows
private theorem box27034_10_gram257_left_eq : splitChild? row27034Orientation.signs box27034_10_gram256_left 0 0 4 6 (-161990188302143) false = box27034_10_gram257_left := by decide +kernel

private def box27034_10_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram256_left 0 0 4 6 (-161990188302143) true).map Grid.toRows)
private def box27034_10_gram257_right : Option (Grid 12) := box27034_10_gram257_rightRows.map Grid.ofRows
private theorem box27034_10_gram257_right_eq : splitChild? row27034Orientation.signs box27034_10_gram256_left 0 0 4 6 (-161990188302143) true = box27034_10_gram257_right := by decide +kernel

private def box27034_10_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram257_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_10_gram258_run0 : Option (Grid 12) := box27034_10_gram258_run0Rows.map Grid.ofRows
private theorem box27034_10_gram258_run0_eq : (box27034_10_gram257_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_10_gram258_run0 := by decide +kernel

private theorem box27034_10_gram258_run : box27034_10_gram257_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_10_gram258_run0 :=
  box27034_10_gram258_run0_eq

private def box27034_10_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram258_run0 0 0 0 11 (90626253487275) false).map Grid.toRows)
private def box27034_10_gram258_left : Option (Grid 12) := box27034_10_gram258_leftRows.map Grid.ofRows
private theorem box27034_10_gram258_left_eq : splitChild? row27034Orientation.signs box27034_10_gram258_run0 0 0 0 11 (90626253487275) false = box27034_10_gram258_left := by decide +kernel

private def box27034_10_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram258_run0 0 0 0 11 (90626253487275) true).map Grid.toRows)
private def box27034_10_gram258_right : Option (Grid 12) := box27034_10_gram258_rightRows.map Grid.ofRows
private theorem box27034_10_gram258_right_eq : splitChild? row27034Orientation.signs box27034_10_gram258_run0 0 0 0 11 (90626253487275) true = box27034_10_gram258_right := by decide +kernel

private def box27034_10_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram258_left.bind (run row27034Orientation.signs 2 0xb140b310))).map Grid.toRows)
private def box27034_10_gram259_run0 : Option (Grid 12) := box27034_10_gram259_run0Rows.map Grid.ofRows
private theorem box27034_10_gram259_run0_eq : (box27034_10_gram258_left.bind (run row27034Orientation.signs 2 0xb140b310)) = box27034_10_gram259_run0 := by decide +kernel

private theorem box27034_10_gram259_run : box27034_10_gram258_left.bind (run row27034Orientation.signs 2 0xb140b310) = box27034_10_gram259_run0 :=
  box27034_10_gram259_run0_eq

private def box27034_10_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram259_run0 0 0 0 6 (139059443395827) false).map Grid.toRows)
private def box27034_10_gram259_left : Option (Grid 12) := box27034_10_gram259_leftRows.map Grid.ofRows
private theorem box27034_10_gram259_left_eq : splitChild? row27034Orientation.signs box27034_10_gram259_run0 0 0 0 6 (139059443395827) false = box27034_10_gram259_left := by decide +kernel

private def box27034_10_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram259_run0 0 0 0 6 (139059443395827) true).map Grid.toRows)
private def box27034_10_gram259_right : Option (Grid 12) := box27034_10_gram259_rightRows.map Grid.ofRows
private theorem box27034_10_gram259_right_eq : splitChild? row27034Orientation.signs box27034_10_gram259_run0 0 0 0 6 (139059443395827) true = box27034_10_gram259_right := by decide +kernel

private def box27034_10_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram259_left.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_10_gram260_run0 : Option (Grid 12) := box27034_10_gram260_run0Rows.map Grid.ofRows
private theorem box27034_10_gram260_run0_eq : (box27034_10_gram259_left.bind (run row27034Orientation.signs 1 0xb260)) = box27034_10_gram260_run0 := by decide +kernel

private theorem box27034_10_gram260_run : box27034_10_gram259_left.bind (run row27034Orientation.signs 1 0xb260) = box27034_10_gram260_run0 :=
  box27034_10_gram260_run0_eq

private def box27034_10_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram260_run0 0 0 4 6 (-184920933208459) false).map Grid.toRows)
private def box27034_10_gram260_left : Option (Grid 12) := box27034_10_gram260_leftRows.map Grid.ofRows
private theorem box27034_10_gram260_left_eq : splitChild? row27034Orientation.signs box27034_10_gram260_run0 0 0 4 6 (-184920933208459) false = box27034_10_gram260_left := by decide +kernel

private def box27034_10_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram260_run0 0 0 4 6 (-184920933208459) true).map Grid.toRows)
private def box27034_10_gram260_right : Option (Grid 12) := box27034_10_gram260_rightRows.map Grid.ofRows
private theorem box27034_10_gram260_right_eq : splitChild? row27034Orientation.signs box27034_10_gram260_run0 0 0 4 6 (-184920933208459) true = box27034_10_gram260_right := by decide +kernel

private def box27034_10_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram260_left.bind (run row27034Orientation.signs 13 0x32404296329692b3b96342313210936421b0b140b49663946340))).map Grid.toRows)
private def box27034_10_gram261_run0 : Option (Grid 12) := box27034_10_gram261_run0Rows.map Grid.ofRows
private theorem box27034_10_gram261_run0_eq : (box27034_10_gram260_left.bind (run row27034Orientation.signs 13 0x32404296329692b3b96342313210936421b0b140b49663946340)) = box27034_10_gram261_run0 := by decide +kernel

private theorem box27034_10_gram261_run : box27034_10_gram260_left.bind (run row27034Orientation.signs 13 0x32404296329692b3b96342313210936421b0b140b49663946340) = box27034_10_gram261_run0 :=
  box27034_10_gram261_run0_eq

def box27034_10_gram261 : Tree 12 := .close 13 0x32404296329692b3b96342313210936421b0b140b49663946340
private theorem box27034_10_gram261_checked : box27034_10_gram261.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram260_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram261_run (by decide +kernel)

private def box27034_10_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram260_right.bind (run row27034Orientation.signs 11 0x429692b492b3b96342b0b460b4109364b16063406140))).map Grid.toRows)
private def box27034_10_gram262_run0 : Option (Grid 12) := box27034_10_gram262_run0Rows.map Grid.ofRows
private theorem box27034_10_gram262_run0_eq : (box27034_10_gram260_right.bind (run row27034Orientation.signs 11 0x429692b492b3b96342b0b460b4109364b16063406140)) = box27034_10_gram262_run0 := by decide +kernel

private theorem box27034_10_gram262_run : box27034_10_gram260_right.bind (run row27034Orientation.signs 11 0x429692b492b3b96342b0b460b4109364b16063406140) = box27034_10_gram262_run0 :=
  box27034_10_gram262_run0_eq

def box27034_10_gram262 : Tree 12 := .close 11 0x429692b492b3b96342b0b460b4109364b16063406140
private theorem box27034_10_gram262_checked : box27034_10_gram262.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram260_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram262_run (by decide +kernel)

def box27034_10_gram260 : Tree 12 := .split 1 0xb260 4 6 (-184920933208459) box27034_10_gram261 box27034_10_gram262
private theorem box27034_10_gram260_checked : box27034_10_gram260.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram259_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram260_run box27034_10_gram260_left_eq box27034_10_gram260_right_eq box27034_10_gram261_checked box27034_10_gram262_checked

private def box27034_10_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram259_right.bind (run row27034Orientation.signs 8 0x92b6b96342313210936421b0b2606340))).map Grid.toRows)
private def box27034_10_gram263_run0 : Option (Grid 12) := box27034_10_gram263_run0Rows.map Grid.ofRows
private theorem box27034_10_gram263_run0_eq : (box27034_10_gram259_right.bind (run row27034Orientation.signs 8 0x92b6b96342313210936421b0b2606340)) = box27034_10_gram263_run0 := by decide +kernel

private theorem box27034_10_gram263_run : box27034_10_gram259_right.bind (run row27034Orientation.signs 8 0x92b6b96342313210936421b0b2606340) = box27034_10_gram263_run0 :=
  box27034_10_gram263_run0_eq

private def box27034_10_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram263_run0 0 0 4 6 (-184920933208459) false).map Grid.toRows)
private def box27034_10_gram263_left : Option (Grid 12) := box27034_10_gram263_leftRows.map Grid.ofRows
private theorem box27034_10_gram263_left_eq : splitChild? row27034Orientation.signs box27034_10_gram263_run0 0 0 4 6 (-184920933208459) false = box27034_10_gram263_left := by decide +kernel

private def box27034_10_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram263_run0 0 0 4 6 (-184920933208459) true).map Grid.toRows)
private def box27034_10_gram263_right : Option (Grid 12) := box27034_10_gram263_rightRows.map Grid.ofRows
private theorem box27034_10_gram263_right_eq : splitChild? row27034Orientation.signs box27034_10_gram263_run0 0 0 4 6 (-184920933208459) true = box27034_10_gram263_right := by decide +kernel

private def box27034_10_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram263_left.bind (run row27034Orientation.signs 2 0x61306394))).map Grid.toRows)
private def box27034_10_gram264_run0 : Option (Grid 12) := box27034_10_gram264_run0Rows.map Grid.ofRows
private theorem box27034_10_gram264_run0_eq : (box27034_10_gram263_left.bind (run row27034Orientation.signs 2 0x61306394)) = box27034_10_gram264_run0 := by decide +kernel

private theorem box27034_10_gram264_run : box27034_10_gram263_left.bind (run row27034Orientation.signs 2 0x61306394) = box27034_10_gram264_run0 :=
  box27034_10_gram264_run0_eq

def box27034_10_gram264 : Tree 12 := .close 2 0x61306394
private theorem box27034_10_gram264_checked : box27034_10_gram264.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram263_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram264_run (by decide +kernel)

private def box27034_10_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram263_right.bind (run row27034Orientation.signs 7 0x429692b3b9634231214042969364))).map Grid.toRows)
private def box27034_10_gram265_run0 : Option (Grid 12) := box27034_10_gram265_run0Rows.map Grid.ofRows
private theorem box27034_10_gram265_run0_eq : (box27034_10_gram263_right.bind (run row27034Orientation.signs 7 0x429692b3b9634231214042969364)) = box27034_10_gram265_run0 := by decide +kernel

private theorem box27034_10_gram265_run : box27034_10_gram263_right.bind (run row27034Orientation.signs 7 0x429692b3b9634231214042969364) = box27034_10_gram265_run0 :=
  box27034_10_gram265_run0_eq

def box27034_10_gram265 : Tree 12 := .close 7 0x429692b3b9634231214042969364
private theorem box27034_10_gram265_checked : box27034_10_gram265.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram263_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram265_run (by decide +kernel)

def box27034_10_gram263 : Tree 12 := .split 8 0x92b6b96342313210936421b0b2606340 4 6 (-184920933208459) box27034_10_gram264 box27034_10_gram265
private theorem box27034_10_gram263_checked : box27034_10_gram263.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram259_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram263_run box27034_10_gram263_left_eq box27034_10_gram263_right_eq box27034_10_gram264_checked box27034_10_gram265_checked

def box27034_10_gram259 : Tree 12 := .split 2 0xb140b310 0 6 (139059443395827) box27034_10_gram260 box27034_10_gram263
private theorem box27034_10_gram259_checked : box27034_10_gram259.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram258_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram259_run box27034_10_gram259_left_eq box27034_10_gram259_right_eq box27034_10_gram260_checked box27034_10_gram263_checked

private def box27034_10_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram258_right.bind (run row27034Orientation.signs 1 0xb140))).map Grid.toRows)
private def box27034_10_gram266_run0 : Option (Grid 12) := box27034_10_gram266_run0Rows.map Grid.ofRows
private theorem box27034_10_gram266_run0_eq : (box27034_10_gram258_right.bind (run row27034Orientation.signs 1 0xb140)) = box27034_10_gram266_run0 := by decide +kernel

private theorem box27034_10_gram266_run : box27034_10_gram258_right.bind (run row27034Orientation.signs 1 0xb140) = box27034_10_gram266_run0 :=
  box27034_10_gram266_run0_eq

private def box27034_10_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram266_run0 0 0 0 6 (139059443395827) false).map Grid.toRows)
private def box27034_10_gram266_left : Option (Grid 12) := box27034_10_gram266_leftRows.map Grid.ofRows
private theorem box27034_10_gram266_left_eq : splitChild? row27034Orientation.signs box27034_10_gram266_run0 0 0 0 6 (139059443395827) false = box27034_10_gram266_left := by decide +kernel

private def box27034_10_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram266_run0 0 0 0 6 (139059443395827) true).map Grid.toRows)
private def box27034_10_gram266_right : Option (Grid 12) := box27034_10_gram266_rightRows.map Grid.ofRows
private theorem box27034_10_gram266_right_eq : splitChild? row27034Orientation.signs box27034_10_gram266_run0 0 0 0 6 (139059443395827) true = box27034_10_gram266_right := by decide +kernel

private def box27034_10_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram266_left.bind (run row27034Orientation.signs 7 0xb3103210b120936421b0b2606340))).map Grid.toRows)
private def box27034_10_gram267_run0 : Option (Grid 12) := box27034_10_gram267_run0Rows.map Grid.ofRows
private theorem box27034_10_gram267_run0_eq : (box27034_10_gram266_left.bind (run row27034Orientation.signs 7 0xb3103210b120936421b0b2606340)) = box27034_10_gram267_run0 := by decide +kernel

private theorem box27034_10_gram267_run : box27034_10_gram266_left.bind (run row27034Orientation.signs 7 0xb3103210b120936421b0b2606340) = box27034_10_gram267_run0 :=
  box27034_10_gram267_run0_eq

private def box27034_10_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram267_run0 0 0 4 6 (-184920933208459) false).map Grid.toRows)
private def box27034_10_gram267_left : Option (Grid 12) := box27034_10_gram267_leftRows.map Grid.ofRows
private theorem box27034_10_gram267_left_eq : splitChild? row27034Orientation.signs box27034_10_gram267_run0 0 0 4 6 (-184920933208459) false = box27034_10_gram267_left := by decide +kernel

private def box27034_10_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram267_run0 0 0 4 6 (-184920933208459) true).map Grid.toRows)
private def box27034_10_gram267_right : Option (Grid 12) := box27034_10_gram267_rightRows.map Grid.ofRows
private theorem box27034_10_gram267_right_eq : splitChild? row27034Orientation.signs box27034_10_gram267_run0 0 0 4 6 (-184920933208459) true = box27034_10_gram267_right := by decide +kernel

private def box27034_10_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram267_left.bind (run row27034Orientation.signs 19 0x319491622140429692b492b3b963b463423121b0b140b49642966394936492b3b96363406140))).map Grid.toRows)
private def box27034_10_gram268_run0 : Option (Grid 12) := box27034_10_gram268_run0Rows.map Grid.ofRows
private theorem box27034_10_gram268_run0_eq : (box27034_10_gram267_left.bind (run row27034Orientation.signs 19 0x319491622140429692b492b3b963b463423121b0b140b49642966394936492b3b96363406140)) = box27034_10_gram268_run0 := by decide +kernel

private theorem box27034_10_gram268_run : box27034_10_gram267_left.bind (run row27034Orientation.signs 19 0x319491622140429692b492b3b963b463423121b0b140b49642966394936492b3b96363406140) = box27034_10_gram268_run0 :=
  box27034_10_gram268_run0_eq

def box27034_10_gram268 : Tree 12 := .close 19 0x319491622140429692b492b3b963b463423121b0b140b49642966394936492b3b96363406140
private theorem box27034_10_gram268_checked : box27034_10_gram268.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram267_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram268_run (by decide +kernel)

private def box27034_10_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram267_right.bind (run row27034Orientation.signs 15 0x209690b492b3b96390639062b460b410b31092b69364b963b16063406140))).map Grid.toRows)
private def box27034_10_gram269_run0 : Option (Grid 12) := box27034_10_gram269_run0Rows.map Grid.ofRows
private theorem box27034_10_gram269_run0_eq : (box27034_10_gram267_right.bind (run row27034Orientation.signs 15 0x209690b492b3b96390639062b460b410b31092b69364b963b16063406140)) = box27034_10_gram269_run0 := by decide +kernel

private theorem box27034_10_gram269_run : box27034_10_gram267_right.bind (run row27034Orientation.signs 15 0x209690b492b3b96390639062b460b410b31092b69364b963b16063406140) = box27034_10_gram269_run0 :=
  box27034_10_gram269_run0_eq

def box27034_10_gram269 : Tree 12 := .close 15 0x209690b492b3b96390639062b460b410b31092b69364b963b16063406140
private theorem box27034_10_gram269_checked : box27034_10_gram269.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram267_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram269_run (by decide +kernel)

def box27034_10_gram267 : Tree 12 := .split 7 0xb3103210b120936421b0b2606340 4 6 (-184920933208459) box27034_10_gram268 box27034_10_gram269
private theorem box27034_10_gram267_checked : box27034_10_gram267.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram266_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram267_run box27034_10_gram267_left_eq box27034_10_gram267_right_eq box27034_10_gram268_checked box27034_10_gram269_checked

private def box27034_10_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram266_right.bind (run row27034Orientation.signs 19 0x32403210429692b432412140429692b3b9634231b410b31032104296936421b0b120b2606340))).map Grid.toRows)
private def box27034_10_gram270_run0 : Option (Grid 12) := box27034_10_gram270_run0Rows.map Grid.ofRows
private theorem box27034_10_gram270_run0_eq : (box27034_10_gram266_right.bind (run row27034Orientation.signs 19 0x32403210429692b432412140429692b3b9634231b410b31032104296936421b0b120b2606340)) = box27034_10_gram270_run0 := by decide +kernel

private theorem box27034_10_gram270_run : box27034_10_gram266_right.bind (run row27034Orientation.signs 19 0x32403210429692b432412140429692b3b9634231b410b31032104296936421b0b120b2606340) = box27034_10_gram270_run0 :=
  box27034_10_gram270_run0_eq

def box27034_10_gram270 : Tree 12 := .close 19 0x32403210429692b432412140429692b3b9634231b410b31032104296936421b0b120b2606340
private theorem box27034_10_gram270_checked : box27034_10_gram270.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram266_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram270_run (by decide +kernel)

def box27034_10_gram266 : Tree 12 := .split 1 0xb140 0 6 (139059443395827) box27034_10_gram267 box27034_10_gram270
private theorem box27034_10_gram266_checked : box27034_10_gram266.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram258_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram266_run box27034_10_gram266_left_eq box27034_10_gram266_right_eq box27034_10_gram267_checked box27034_10_gram270_checked

def box27034_10_gram258 : Tree 12 := .split 2 0xb4966394 0 11 (90626253487275) box27034_10_gram259 box27034_10_gram266
private theorem box27034_10_gram258_checked : box27034_10_gram258.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram257_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram258_run box27034_10_gram258_left_eq box27034_10_gram258_right_eq box27034_10_gram259_checked box27034_10_gram266_checked

private theorem box27034_10_gram271_run : box27034_10_gram257_right.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram257_right :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram257_right

private def box27034_10_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram257_right 0 0 0 11 (90626253487275) false).map Grid.toRows)
private def box27034_10_gram271_left : Option (Grid 12) := box27034_10_gram271_leftRows.map Grid.ofRows
private theorem box27034_10_gram271_left_eq : splitChild? row27034Orientation.signs box27034_10_gram257_right 0 0 0 11 (90626253487275) false = box27034_10_gram271_left := by decide +kernel

private def box27034_10_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram257_right 0 0 0 11 (90626253487275) true).map Grid.toRows)
private def box27034_10_gram271_right : Option (Grid 12) := box27034_10_gram271_rightRows.map Grid.ofRows
private theorem box27034_10_gram271_right_eq : splitChild? row27034Orientation.signs box27034_10_gram257_right 0 0 0 11 (90626253487275) true = box27034_10_gram271_right := by decide +kernel

private def box27034_10_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram271_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_10_gram272_run0 : Option (Grid 12) := box27034_10_gram272_run0Rows.map Grid.ofRows
private theorem box27034_10_gram272_run0_eq : (box27034_10_gram271_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_10_gram272_run0 := by decide +kernel

private theorem box27034_10_gram272_run : box27034_10_gram271_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_10_gram272_run0 :=
  box27034_10_gram272_run0_eq

private def box27034_10_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram272_run0 0 0 0 6 (139059443395827) false).map Grid.toRows)
private def box27034_10_gram272_left : Option (Grid 12) := box27034_10_gram272_leftRows.map Grid.ofRows
private theorem box27034_10_gram272_left_eq : splitChild? row27034Orientation.signs box27034_10_gram272_run0 0 0 0 6 (139059443395827) false = box27034_10_gram272_left := by decide +kernel

private def box27034_10_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram272_run0 0 0 0 6 (139059443395827) true).map Grid.toRows)
private def box27034_10_gram272_right : Option (Grid 12) := box27034_10_gram272_rightRows.map Grid.ofRows
private theorem box27034_10_gram272_right_eq : splitChild? row27034Orientation.signs box27034_10_gram272_run0 0 0 0 6 (139059443395827) true = box27034_10_gram272_right := by decide +kernel

private def box27034_10_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram272_left.bind (run row27034Orientation.signs 3 0x6310b2606140))).map Grid.toRows)
private def box27034_10_gram273_run0 : Option (Grid 12) := box27034_10_gram273_run0Rows.map Grid.ofRows
private theorem box27034_10_gram273_run0_eq : (box27034_10_gram272_left.bind (run row27034Orientation.signs 3 0x6310b2606140)) = box27034_10_gram273_run0 := by decide +kernel

private theorem box27034_10_gram273_run : box27034_10_gram272_left.bind (run row27034Orientation.signs 3 0x6310b2606140) = box27034_10_gram273_run0 :=
  box27034_10_gram273_run0_eq

private def box27034_10_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram273_run0 0 0 4 6 (-139059443395828) false).map Grid.toRows)
private def box27034_10_gram273_left : Option (Grid 12) := box27034_10_gram273_leftRows.map Grid.ofRows
private theorem box27034_10_gram273_left_eq : splitChild? row27034Orientation.signs box27034_10_gram273_run0 0 0 4 6 (-139059443395828) false = box27034_10_gram273_left := by decide +kernel

private def box27034_10_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram273_run0 0 0 4 6 (-139059443395828) true).map Grid.toRows)
private def box27034_10_gram273_right : Option (Grid 12) := box27034_10_gram273_rightRows.map Grid.ofRows
private theorem box27034_10_gram273_right_eq : splitChild? row27034Orientation.signs box27034_10_gram273_run0 0 0 4 6 (-139059443395828) true = box27034_10_gram273_right := by decide +kernel

private def box27034_10_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram273_left.bind (run row27034Orientation.signs 12 0xb294b96492b3b963b34063403240b4966394936442b0b460))).map Grid.toRows)
private def box27034_10_gram274_run0 : Option (Grid 12) := box27034_10_gram274_run0Rows.map Grid.ofRows
private theorem box27034_10_gram274_run0_eq : (box27034_10_gram273_left.bind (run row27034Orientation.signs 12 0xb294b96492b3b963b34063403240b4966394936442b0b460)) = box27034_10_gram274_run0 := by decide +kernel

private theorem box27034_10_gram274_run : box27034_10_gram273_left.bind (run row27034Orientation.signs 12 0xb294b96492b3b963b34063403240b4966394936442b0b460) = box27034_10_gram274_run0 :=
  box27034_10_gram274_run0_eq

def box27034_10_gram274 : Tree 12 := .close 12 0xb294b96492b3b963b34063403240b4966394936442b0b460
private theorem box27034_10_gram274_checked : box27034_10_gram274.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram273_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram274_run (by decide +kernel)

private def box27034_10_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram273_right.bind (run row27034Orientation.signs 4 0x4296926442b0b460))).map Grid.toRows)
private def box27034_10_gram275_run0 : Option (Grid 12) := box27034_10_gram275_run0Rows.map Grid.ofRows
private theorem box27034_10_gram275_run0_eq : (box27034_10_gram273_right.bind (run row27034Orientation.signs 4 0x4296926442b0b460)) = box27034_10_gram275_run0 := by decide +kernel

private theorem box27034_10_gram275_run : box27034_10_gram273_right.bind (run row27034Orientation.signs 4 0x4296926442b0b460) = box27034_10_gram275_run0 :=
  box27034_10_gram275_run0_eq

def box27034_10_gram275 : Tree 12 := .close 4 0x4296926442b0b460
private theorem box27034_10_gram275_checked : box27034_10_gram275.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram273_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram275_run (by decide +kernel)

def box27034_10_gram273 : Tree 12 := .split 3 0x6310b2606140 4 6 (-139059443395828) box27034_10_gram274 box27034_10_gram275
private theorem box27034_10_gram273_checked : box27034_10_gram273.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram272_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram273_run box27034_10_gram273_left_eq box27034_10_gram273_right_eq box27034_10_gram274_checked box27034_10_gram275_checked

private def box27034_10_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram272_right.bind (run row27034Orientation.signs 5 0x631090b6b26061406120))).map Grid.toRows)
private def box27034_10_gram276_run0 : Option (Grid 12) := box27034_10_gram276_run0Rows.map Grid.ofRows
private theorem box27034_10_gram276_run0_eq : (box27034_10_gram272_right.bind (run row27034Orientation.signs 5 0x631090b6b26061406120)) = box27034_10_gram276_run0 := by decide +kernel

private theorem box27034_10_gram276_run : box27034_10_gram272_right.bind (run row27034Orientation.signs 5 0x631090b6b26061406120) = box27034_10_gram276_run0 :=
  box27034_10_gram276_run0_eq

private def box27034_10_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram276_run0 0 0 4 6 (-139059443395828) false).map Grid.toRows)
private def box27034_10_gram276_left : Option (Grid 12) := box27034_10_gram276_leftRows.map Grid.ofRows
private theorem box27034_10_gram276_left_eq : splitChild? row27034Orientation.signs box27034_10_gram276_run0 0 0 4 6 (-139059443395828) false = box27034_10_gram276_left := by decide +kernel

private def box27034_10_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram276_run0 0 0 4 6 (-139059443395828) true).map Grid.toRows)
private def box27034_10_gram276_right : Option (Grid 12) := box27034_10_gram276_rightRows.map Grid.ofRows
private theorem box27034_10_gram276_right_eq : splitChild? row27034Orientation.signs box27034_10_gram276_run0 0 0 4 6 (-139059443395828) true = box27034_10_gram276_right := by decide +kernel

private def box27034_10_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram276_left.bind (run row27034Orientation.signs 16 0x9064906292b092b690b4b9649063b4606340b410b49663949364b16063406140))).map Grid.toRows)
private def box27034_10_gram277_run0 : Option (Grid 12) := box27034_10_gram277_run0Rows.map Grid.ofRows
private theorem box27034_10_gram277_run0_eq : (box27034_10_gram276_left.bind (run row27034Orientation.signs 16 0x9064906292b092b690b4b9649063b4606340b410b49663949364b16063406140)) = box27034_10_gram277_run0 := by decide +kernel

private theorem box27034_10_gram277_run : box27034_10_gram276_left.bind (run row27034Orientation.signs 16 0x9064906292b092b690b4b9649063b4606340b410b49663949364b16063406140) = box27034_10_gram277_run0 :=
  box27034_10_gram277_run0_eq

def box27034_10_gram277 : Tree 12 := .close 16 0x9064906292b092b690b4b9649063b4606340b410b49663949364b16063406140
private theorem box27034_10_gram277_checked : box27034_10_gram277.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram276_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram277_run (by decide +kernel)

private def box27034_10_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram276_right.bind (run row27034Orientation.signs 15 0xb094b963906390629231b460b410b310321093649164b160216063406140))).map Grid.toRows)
private def box27034_10_gram278_run0 : Option (Grid 12) := box27034_10_gram278_run0Rows.map Grid.ofRows
private theorem box27034_10_gram278_run0_eq : (box27034_10_gram276_right.bind (run row27034Orientation.signs 15 0xb094b963906390629231b460b410b310321093649164b160216063406140)) = box27034_10_gram278_run0 := by decide +kernel

private theorem box27034_10_gram278_run : box27034_10_gram276_right.bind (run row27034Orientation.signs 15 0xb094b963906390629231b460b410b310321093649164b160216063406140) = box27034_10_gram278_run0 :=
  box27034_10_gram278_run0_eq

def box27034_10_gram278 : Tree 12 := .close 15 0xb094b963906390629231b460b410b310321093649164b160216063406140
private theorem box27034_10_gram278_checked : box27034_10_gram278.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram276_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram278_run (by decide +kernel)

def box27034_10_gram276 : Tree 12 := .split 5 0x631090b6b26061406120 4 6 (-139059443395828) box27034_10_gram277 box27034_10_gram278
private theorem box27034_10_gram276_checked : box27034_10_gram276.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram272_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram276_run box27034_10_gram276_left_eq box27034_10_gram276_right_eq box27034_10_gram277_checked box27034_10_gram278_checked

def box27034_10_gram272 : Tree 12 := .split 1 0xb410 0 6 (139059443395827) box27034_10_gram273 box27034_10_gram276
private theorem box27034_10_gram272_checked : box27034_10_gram272.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram271_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram272_run box27034_10_gram272_left_eq box27034_10_gram272_right_eq box27034_10_gram273_checked box27034_10_gram276_checked

private def box27034_10_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram271_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_10_gram279_run0 : Option (Grid 12) := box27034_10_gram279_run0Rows.map Grid.ofRows
private theorem box27034_10_gram279_run0_eq : (box27034_10_gram271_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_10_gram279_run0 := by decide +kernel

private theorem box27034_10_gram279_run : box27034_10_gram271_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_10_gram279_run0 :=
  box27034_10_gram279_run0_eq

private def box27034_10_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram279_run0 0 0 0 6 (139059443395827) false).map Grid.toRows)
private def box27034_10_gram279_left : Option (Grid 12) := box27034_10_gram279_leftRows.map Grid.ofRows
private theorem box27034_10_gram279_left_eq : splitChild? row27034Orientation.signs box27034_10_gram279_run0 0 0 0 6 (139059443395827) false = box27034_10_gram279_left := by decide +kernel

private def box27034_10_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram279_run0 0 0 0 6 (139059443395827) true).map Grid.toRows)
private def box27034_10_gram279_right : Option (Grid 12) := box27034_10_gram279_rightRows.map Grid.ofRows
private theorem box27034_10_gram279_right_eq : splitChild? row27034Orientation.signs box27034_10_gram279_run0 0 0 0 6 (139059443395827) true = box27034_10_gram279_right := by decide +kernel

private def box27034_10_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram279_left.bind (run row27034Orientation.signs 6 0xb4109364b1206310b2606140))).map Grid.toRows)
private def box27034_10_gram280_run0 : Option (Grid 12) := box27034_10_gram280_run0Rows.map Grid.ofRows
private theorem box27034_10_gram280_run0_eq : (box27034_10_gram279_left.bind (run row27034Orientation.signs 6 0xb4109364b1206310b2606140)) = box27034_10_gram280_run0 := by decide +kernel

private theorem box27034_10_gram280_run : box27034_10_gram279_left.bind (run row27034Orientation.signs 6 0xb4109364b1206310b2606140) = box27034_10_gram280_run0 :=
  box27034_10_gram280_run0_eq

private def box27034_10_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram280_run0 0 0 4 6 (-139059443395828) false).map Grid.toRows)
private def box27034_10_gram280_left : Option (Grid 12) := box27034_10_gram280_leftRows.map Grid.ofRows
private theorem box27034_10_gram280_left_eq : splitChild? row27034Orientation.signs box27034_10_gram280_run0 0 0 4 6 (-139059443395828) false = box27034_10_gram280_left := by decide +kernel

private def box27034_10_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram280_run0 0 0 4 6 (-139059443395828) true).map Grid.toRows)
private def box27034_10_gram280_right : Option (Grid 12) := box27034_10_gram280_rightRows.map Grid.ofRows
private theorem box27034_10_gram280_right_eq : splitChild? row27034Orientation.signs box27034_10_gram280_run0 0 0 4 6 (-139059443395828) true = box27034_10_gram280_right := by decide +kernel

private def box27034_10_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram280_left.bind (run row27034Orientation.signs 16 0xb294b96492b3b96342b0b460b410b31063103210b4969364b160216063406140))).map Grid.toRows)
private def box27034_10_gram281_run0 : Option (Grid 12) := box27034_10_gram281_run0Rows.map Grid.ofRows
private theorem box27034_10_gram281_run0_eq : (box27034_10_gram280_left.bind (run row27034Orientation.signs 16 0xb294b96492b3b96342b0b460b410b31063103210b4969364b160216063406140)) = box27034_10_gram281_run0 := by decide +kernel

private theorem box27034_10_gram281_run : box27034_10_gram280_left.bind (run row27034Orientation.signs 16 0xb294b96492b3b96342b0b460b410b31063103210b4969364b160216063406140) = box27034_10_gram281_run0 :=
  box27034_10_gram281_run0_eq

def box27034_10_gram281 : Tree 12 := .close 16 0xb294b96492b3b96342b0b460b410b31063103210b4969364b160216063406140
private theorem box27034_10_gram281_checked : box27034_10_gram281.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram280_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram281_run (by decide +kernel)

private def box27034_10_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram280_right.bind (run row27034Orientation.signs 9 0x209692b490b4b9649264906342b0b4606340))).map Grid.toRows)
private def box27034_10_gram282_run0 : Option (Grid 12) := box27034_10_gram282_run0Rows.map Grid.ofRows
private theorem box27034_10_gram282_run0_eq : (box27034_10_gram280_right.bind (run row27034Orientation.signs 9 0x209692b490b4b9649264906342b0b4606340)) = box27034_10_gram282_run0 := by decide +kernel

private theorem box27034_10_gram282_run : box27034_10_gram280_right.bind (run row27034Orientation.signs 9 0x209692b490b4b9649264906342b0b4606340) = box27034_10_gram282_run0 :=
  box27034_10_gram282_run0_eq

def box27034_10_gram282 : Tree 12 := .close 9 0x209692b490b4b9649264906342b0b4606340
private theorem box27034_10_gram282_checked : box27034_10_gram282.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram280_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram282_run (by decide +kernel)

def box27034_10_gram280 : Tree 12 := .split 6 0xb4109364b1206310b2606140 4 6 (-139059443395828) box27034_10_gram281 box27034_10_gram282
private theorem box27034_10_gram280_checked : box27034_10_gram280.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram279_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram280_run box27034_10_gram280_left_eq box27034_10_gram280_right_eq box27034_10_gram281_checked box27034_10_gram282_checked

private def box27034_10_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram279_right.bind (run row27034Orientation.signs 11 0xb410b3103210936421b0b1206310b260634061406120))).map Grid.toRows)
private def box27034_10_gram283_run0 : Option (Grid 12) := box27034_10_gram283_run0Rows.map Grid.ofRows
private theorem box27034_10_gram283_run0_eq : (box27034_10_gram279_right.bind (run row27034Orientation.signs 11 0xb410b3103210936421b0b1206310b260634061406120)) = box27034_10_gram283_run0 := by decide +kernel

private theorem box27034_10_gram283_run : box27034_10_gram279_right.bind (run row27034Orientation.signs 11 0xb410b3103210936421b0b1206310b260634061406120) = box27034_10_gram283_run0 :=
  box27034_10_gram283_run0_eq

private def box27034_10_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram283_run0 0 0 4 6 (-139059443395828) false).map Grid.toRows)
private def box27034_10_gram283_left : Option (Grid 12) := box27034_10_gram283_leftRows.map Grid.ofRows
private theorem box27034_10_gram283_left_eq : splitChild? row27034Orientation.signs box27034_10_gram283_run0 0 0 4 6 (-139059443395828) false = box27034_10_gram283_left := by decide +kernel

private def box27034_10_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram283_run0 0 0 4 6 (-139059443395828) true).map Grid.toRows)
private def box27034_10_gram283_right : Option (Grid 12) := box27034_10_gram283_rightRows.map Grid.ofRows
private theorem box27034_10_gram283_right_eq : splitChild? row27034Orientation.signs box27034_10_gram283_run0 0 0 4 6 (-139059443395828) true = box27034_10_gram283_right := by decide +kernel

private def box27034_10_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram283_left.bind (run row27034Orientation.signs 14 0x429692b4b96492b3b96342b0b4606340b410b49663949364b1606140))).map Grid.toRows)
private def box27034_10_gram284_run0 : Option (Grid 12) := box27034_10_gram284_run0Rows.map Grid.ofRows
private theorem box27034_10_gram284_run0_eq : (box27034_10_gram283_left.bind (run row27034Orientation.signs 14 0x429692b4b96492b3b96342b0b4606340b410b49663949364b1606140)) = box27034_10_gram284_run0 := by decide +kernel

private theorem box27034_10_gram284_run : box27034_10_gram283_left.bind (run row27034Orientation.signs 14 0x429692b4b96492b3b96342b0b4606340b410b49663949364b1606140) = box27034_10_gram284_run0 :=
  box27034_10_gram284_run0_eq

def box27034_10_gram284 : Tree 12 := .close 14 0x429692b4b96492b3b96342b0b4606340b410b49663949364b1606140
private theorem box27034_10_gram284_checked : box27034_10_gram284.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram283_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram284_run (by decide +kernel)

private def box27034_10_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram283_right.bind (run row27034Orientation.signs 7 0x6420429692b3b96342b0b4606340))).map Grid.toRows)
private def box27034_10_gram285_run0 : Option (Grid 12) := box27034_10_gram285_run0Rows.map Grid.ofRows
private theorem box27034_10_gram285_run0_eq : (box27034_10_gram283_right.bind (run row27034Orientation.signs 7 0x6420429692b3b96342b0b4606340)) = box27034_10_gram285_run0 := by decide +kernel

private theorem box27034_10_gram285_run : box27034_10_gram283_right.bind (run row27034Orientation.signs 7 0x6420429692b3b96342b0b4606340) = box27034_10_gram285_run0 :=
  box27034_10_gram285_run0_eq

def box27034_10_gram285 : Tree 12 := .close 7 0x6420429692b3b96342b0b4606340
private theorem box27034_10_gram285_checked : box27034_10_gram285.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram283_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram285_run (by decide +kernel)

def box27034_10_gram283 : Tree 12 := .split 11 0xb410b3103210936421b0b1206310b260634061406120 4 6 (-139059443395828) box27034_10_gram284 box27034_10_gram285
private theorem box27034_10_gram283_checked : box27034_10_gram283.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram279_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram283_run box27034_10_gram283_left_eq box27034_10_gram283_right_eq box27034_10_gram284_checked box27034_10_gram285_checked

def box27034_10_gram279 : Tree 12 := .split 1 0xb130 0 6 (139059443395827) box27034_10_gram280 box27034_10_gram283
private theorem box27034_10_gram279_checked : box27034_10_gram279.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram271_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram279_run box27034_10_gram279_left_eq box27034_10_gram279_right_eq box27034_10_gram280_checked box27034_10_gram283_checked

def box27034_10_gram271 : Tree 12 := .split 0 0x0 0 11 (90626253487275) box27034_10_gram272 box27034_10_gram279
private theorem box27034_10_gram271_checked : box27034_10_gram271.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram257_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram271_run box27034_10_gram271_left_eq box27034_10_gram271_right_eq box27034_10_gram272_checked box27034_10_gram279_checked

def box27034_10_gram257 : Tree 12 := .split 0 0x0 4 6 (-161990188302143) box27034_10_gram258 box27034_10_gram271
private theorem box27034_10_gram257_checked : box27034_10_gram257.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram256_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram257_run box27034_10_gram257_left_eq box27034_10_gram257_right_eq box27034_10_gram258_checked box27034_10_gram271_checked

private def box27034_10_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram256_right.bind (run row27034Orientation.signs 2 0xb2606120))).map Grid.toRows)
private def box27034_10_gram286_run0 : Option (Grid 12) := box27034_10_gram286_run0Rows.map Grid.ofRows
private theorem box27034_10_gram286_run0_eq : (box27034_10_gram256_right.bind (run row27034Orientation.signs 2 0xb2606120)) = box27034_10_gram286_run0 := by decide +kernel

private theorem box27034_10_gram286_run : box27034_10_gram256_right.bind (run row27034Orientation.signs 2 0xb2606120) = box27034_10_gram286_run0 :=
  box27034_10_gram286_run0_eq

private def box27034_10_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram286_run0 0 0 4 6 (-161990188302143) false).map Grid.toRows)
private def box27034_10_gram286_left : Option (Grid 12) := box27034_10_gram286_leftRows.map Grid.ofRows
private theorem box27034_10_gram286_left_eq : splitChild? row27034Orientation.signs box27034_10_gram286_run0 0 0 4 6 (-161990188302143) false = box27034_10_gram286_left := by decide +kernel

private def box27034_10_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram286_run0 0 0 4 6 (-161990188302143) true).map Grid.toRows)
private def box27034_10_gram286_right : Option (Grid 12) := box27034_10_gram286_rightRows.map Grid.ofRows
private theorem box27034_10_gram286_right_eq : splitChild? row27034Orientation.signs box27034_10_gram286_run0 0 0 4 6 (-161990188302143) true = box27034_10_gram286_right := by decide +kernel

private def box27034_10_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram286_left.bind (run row27034Orientation.signs 32 0x32103296219661949162926192b061402140423032104296329693649164b96391639063614390624261643192316031b2602160634061403210936491646431603121b06340b140b4966394643163406140))).map Grid.toRows)
private def box27034_10_gram287_run0 : Option (Grid 12) := box27034_10_gram287_run0Rows.map Grid.ofRows
private theorem box27034_10_gram287_run0_eq : (box27034_10_gram286_left.bind (run row27034Orientation.signs 32 0x32103296219661949162926192b061402140423032104296329693649164b96391639063614390624261643192316031b2602160634061403210936491646431603121b06340b140b4966394643163406140)) = box27034_10_gram287_run0 := by decide +kernel

private def box27034_10_gram287_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram287_run0.bind (run row27034Orientation.signs 9 0x32103296219661949162926192b061402140))).map Grid.toRows)
private def box27034_10_gram287_run32 : Option (Grid 12) := box27034_10_gram287_run32Rows.map Grid.ofRows
private theorem box27034_10_gram287_run32_eq : (box27034_10_gram287_run0.bind (run row27034Orientation.signs 9 0x32103296219661949162926192b061402140)) = box27034_10_gram287_run32 := by decide +kernel

private theorem box27034_10_gram287_run : box27034_10_gram286_left.bind (run row27034Orientation.signs 41 0x32103296219661949162926192b061402140423032104296329693649164b96391639063614390624261643192316031b2602160634061403210936491646431603121b06340b140b4966394643163406140) = box27034_10_gram287_run32 :=
  run_from_eq row27034Orientation.signs 32 9 0x32103296219661949162926192b061402140423032104296329693649164b96391639063614390624261643192316031b2602160634061403210936491646431603121b06340b140b4966394643163406140 box27034_10_gram287_run0_eq (box27034_10_gram287_run32_eq)

def box27034_10_gram287 : Tree 12 := .close 41 0x32103296219661949162926192b061402140423032104296329693649164b96391639063614390624261643192316031b2602160634061403210936491646431603121b06340b140b4966394643163406140
private theorem box27034_10_gram287_checked : box27034_10_gram287.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram286_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram287_run (by decide +kernel)

private theorem box27034_10_gram288_run : box27034_10_gram286_right.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram286_right :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram286_right

private def box27034_10_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram286_right 0 0 0 11 (90626253487275) false).map Grid.toRows)
private def box27034_10_gram288_left : Option (Grid 12) := box27034_10_gram288_leftRows.map Grid.ofRows
private theorem box27034_10_gram288_left_eq : splitChild? row27034Orientation.signs box27034_10_gram286_right 0 0 0 11 (90626253487275) false = box27034_10_gram288_left := by decide +kernel

private def box27034_10_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram286_right 0 0 0 11 (90626253487275) true).map Grid.toRows)
private def box27034_10_gram288_right : Option (Grid 12) := box27034_10_gram288_rightRows.map Grid.ofRows
private theorem box27034_10_gram288_right_eq : splitChild? row27034Orientation.signs box27034_10_gram286_right 0 0 0 11 (90626253487275) true = box27034_10_gram288_right := by decide +kernel

private def box27034_10_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram288_left.bind (run row27034Orientation.signs 4 0x426121b0b260b140))).map Grid.toRows)
private def box27034_10_gram289_run0 : Option (Grid 12) := box27034_10_gram289_run0Rows.map Grid.ofRows
private theorem box27034_10_gram289_run0_eq : (box27034_10_gram288_left.bind (run row27034Orientation.signs 4 0x426121b0b260b140)) = box27034_10_gram289_run0 := by decide +kernel

private theorem box27034_10_gram289_run : box27034_10_gram288_left.bind (run row27034Orientation.signs 4 0x426121b0b260b140) = box27034_10_gram289_run0 :=
  box27034_10_gram289_run0_eq

private def box27034_10_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram289_run0 0 0 0 6 (184920933208458) false).map Grid.toRows)
private def box27034_10_gram289_left : Option (Grid 12) := box27034_10_gram289_leftRows.map Grid.ofRows
private theorem box27034_10_gram289_left_eq : splitChild? row27034Orientation.signs box27034_10_gram289_run0 0 0 0 6 (184920933208458) false = box27034_10_gram289_left := by decide +kernel

private def box27034_10_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram289_run0 0 0 0 6 (184920933208458) true).map Grid.toRows)
private def box27034_10_gram289_right : Option (Grid 12) := box27034_10_gram289_rightRows.map Grid.ofRows
private theorem box27034_10_gram289_right_eq : splitChild? row27034Orientation.signs box27034_10_gram289_run0 0 0 0 6 (184920933208458) true = box27034_10_gram289_right := by decide +kernel

private def box27034_10_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram289_left.bind (run row27034Orientation.signs 5 0x42b0b410b3103210b260))).map Grid.toRows)
private def box27034_10_gram290_run0 : Option (Grid 12) := box27034_10_gram290_run0Rows.map Grid.ofRows
private theorem box27034_10_gram290_run0_eq : (box27034_10_gram289_left.bind (run row27034Orientation.signs 5 0x42b0b410b3103210b260)) = box27034_10_gram290_run0 := by decide +kernel

private theorem box27034_10_gram290_run : box27034_10_gram289_left.bind (run row27034Orientation.signs 5 0x42b0b410b3103210b260) = box27034_10_gram290_run0 :=
  box27034_10_gram290_run0_eq

private def box27034_10_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram290_run0 0 0 4 6 (-139059443395828) false).map Grid.toRows)
private def box27034_10_gram290_left : Option (Grid 12) := box27034_10_gram290_leftRows.map Grid.ofRows
private theorem box27034_10_gram290_left_eq : splitChild? row27034Orientation.signs box27034_10_gram290_run0 0 0 4 6 (-139059443395828) false = box27034_10_gram290_left := by decide +kernel

private def box27034_10_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram290_run0 0 0 4 6 (-139059443395828) true).map Grid.toRows)
private def box27034_10_gram290_right : Option (Grid 12) := box27034_10_gram290_rightRows.map Grid.ofRows
private theorem box27034_10_gram290_right_eq : splitChild? row27034Orientation.signs box27034_10_gram290_run0 0 0 4 6 (-139059443395828) true = box27034_10_gram290_right := by decide +kernel

private def box27034_10_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram290_left.bind (run row27034Orientation.signs 11 0x429692b3b96342313210936421b0b1406394b4606340))).map Grid.toRows)
private def box27034_10_gram291_run0 : Option (Grid 12) := box27034_10_gram291_run0Rows.map Grid.ofRows
private theorem box27034_10_gram291_run0_eq : (box27034_10_gram290_left.bind (run row27034Orientation.signs 11 0x429692b3b96342313210936421b0b1406394b4606340)) = box27034_10_gram291_run0 := by decide +kernel

private theorem box27034_10_gram291_run : box27034_10_gram290_left.bind (run row27034Orientation.signs 11 0x429692b3b96342313210936421b0b1406394b4606340) = box27034_10_gram291_run0 :=
  box27034_10_gram291_run0_eq

def box27034_10_gram291 : Tree 12 := .close 11 0x429692b3b96342313210936421b0b1406394b4606340
private theorem box27034_10_gram291_checked : box27034_10_gram291.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram290_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram291_run (by decide +kernel)

private def box27034_10_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram290_right.bind (run row27034Orientation.signs 9 0x429692b3b963b31093644260b16063406140))).map Grid.toRows)
private def box27034_10_gram292_run0 : Option (Grid 12) := box27034_10_gram292_run0Rows.map Grid.ofRows
private theorem box27034_10_gram292_run0_eq : (box27034_10_gram290_right.bind (run row27034Orientation.signs 9 0x429692b3b963b31093644260b16063406140)) = box27034_10_gram292_run0 := by decide +kernel

private theorem box27034_10_gram292_run : box27034_10_gram290_right.bind (run row27034Orientation.signs 9 0x429692b3b963b31093644260b16063406140) = box27034_10_gram292_run0 :=
  box27034_10_gram292_run0_eq

def box27034_10_gram292 : Tree 12 := .close 9 0x429692b3b963b31093644260b16063406140
private theorem box27034_10_gram292_checked : box27034_10_gram292.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram290_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram292_run (by decide +kernel)

def box27034_10_gram290 : Tree 12 := .split 5 0x42b0b410b3103210b260 4 6 (-139059443395828) box27034_10_gram291 box27034_10_gram292
private theorem box27034_10_gram290_checked : box27034_10_gram290.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram289_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram290_run box27034_10_gram290_left_eq box27034_10_gram290_right_eq box27034_10_gram291_checked box27034_10_gram292_checked

private def box27034_10_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram289_right.bind (run row27034Orientation.signs 10 0x3210423121b0b1403210b460b260216061406120))).map Grid.toRows)
private def box27034_10_gram293_run0 : Option (Grid 12) := box27034_10_gram293_run0Rows.map Grid.ofRows
private theorem box27034_10_gram293_run0_eq : (box27034_10_gram289_right.bind (run row27034Orientation.signs 10 0x3210423121b0b1403210b460b260216061406120)) = box27034_10_gram293_run0 := by decide +kernel

private theorem box27034_10_gram293_run : box27034_10_gram289_right.bind (run row27034Orientation.signs 10 0x3210423121b0b1403210b460b260216061406120) = box27034_10_gram293_run0 :=
  box27034_10_gram293_run0_eq

private def box27034_10_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram293_run0 0 0 4 6 (-139059443395828) false).map Grid.toRows)
private def box27034_10_gram293_left : Option (Grid 12) := box27034_10_gram293_leftRows.map Grid.ofRows
private theorem box27034_10_gram293_left_eq : splitChild? row27034Orientation.signs box27034_10_gram293_run0 0 0 4 6 (-139059443395828) false = box27034_10_gram293_left := by decide +kernel

private def box27034_10_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram293_run0 0 0 4 6 (-139059443395828) true).map Grid.toRows)
private def box27034_10_gram293_right : Option (Grid 12) := box27034_10_gram293_rightRows.map Grid.ofRows
private theorem box27034_10_gram293_right_eq : splitChild? row27034Orientation.signs box27034_10_gram293_run0 0 0 4 6 (-139059443395828) true = box27034_10_gram293_right := by decide +kernel

private def box27034_10_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram293_left.bind (run row27034Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27034_10_gram294_run0 : Option (Grid 12) := box27034_10_gram294_run0Rows.map Grid.ofRows
private theorem box27034_10_gram294_run0_eq : (box27034_10_gram293_left.bind (run row27034Orientation.signs 1 0x6041)) = box27034_10_gram294_run0 := by decide +kernel

private theorem box27034_10_gram294_run : box27034_10_gram293_left.bind (run row27034Orientation.signs 1 0x6041) = box27034_10_gram294_run0 :=
  box27034_10_gram294_run0_eq

def box27034_10_gram294 : Tree 12 := .close 1 0x6041
private theorem box27034_10_gram294_checked : box27034_10_gram294.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram293_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram294_run (by decide +kernel)

private def box27034_10_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram293_right.bind (run row27034Orientation.signs 5 0x42969231936491646340))).map Grid.toRows)
private def box27034_10_gram295_run0 : Option (Grid 12) := box27034_10_gram295_run0Rows.map Grid.ofRows
private theorem box27034_10_gram295_run0_eq : (box27034_10_gram293_right.bind (run row27034Orientation.signs 5 0x42969231936491646340)) = box27034_10_gram295_run0 := by decide +kernel

private theorem box27034_10_gram295_run : box27034_10_gram293_right.bind (run row27034Orientation.signs 5 0x42969231936491646340) = box27034_10_gram295_run0 :=
  box27034_10_gram295_run0_eq

def box27034_10_gram295 : Tree 12 := .close 5 0x42969231936491646340
private theorem box27034_10_gram295_checked : box27034_10_gram295.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram293_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram295_run (by decide +kernel)

def box27034_10_gram293 : Tree 12 := .split 10 0x3210423121b0b1403210b460b260216061406120 4 6 (-139059443395828) box27034_10_gram294 box27034_10_gram295
private theorem box27034_10_gram293_checked : box27034_10_gram293.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram289_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram293_run box27034_10_gram293_left_eq box27034_10_gram293_right_eq box27034_10_gram294_checked box27034_10_gram295_checked

def box27034_10_gram289 : Tree 12 := .split 4 0x426121b0b260b140 0 6 (184920933208458) box27034_10_gram290 box27034_10_gram293
private theorem box27034_10_gram289_checked : box27034_10_gram289.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram288_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram289_run box27034_10_gram289_left_eq box27034_10_gram289_right_eq box27034_10_gram290_checked box27034_10_gram293_checked

private def box27034_10_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram288_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_10_gram296_run0 : Option (Grid 12) := box27034_10_gram296_run0Rows.map Grid.ofRows
private theorem box27034_10_gram296_run0_eq : (box27034_10_gram288_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_10_gram296_run0 := by decide +kernel

private theorem box27034_10_gram296_run : box27034_10_gram288_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_10_gram296_run0 :=
  box27034_10_gram296_run0_eq

private def box27034_10_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram296_run0 0 0 0 6 (184920933208458) false).map Grid.toRows)
private def box27034_10_gram296_left : Option (Grid 12) := box27034_10_gram296_leftRows.map Grid.ofRows
private theorem box27034_10_gram296_left_eq : splitChild? row27034Orientation.signs box27034_10_gram296_run0 0 0 0 6 (184920933208458) false = box27034_10_gram296_left := by decide +kernel

private def box27034_10_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram296_run0 0 0 0 6 (184920933208458) true).map Grid.toRows)
private def box27034_10_gram296_right : Option (Grid 12) := box27034_10_gram296_rightRows.map Grid.ofRows
private theorem box27034_10_gram296_right_eq : splitChild? row27034Orientation.signs box27034_10_gram296_run0 0 0 0 6 (184920933208458) true = box27034_10_gram296_right := by decide +kernel

private def box27034_10_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram296_left.bind (run row27034Orientation.signs 6 0xb410b310321021b0b120b260))).map Grid.toRows)
private def box27034_10_gram297_run0 : Option (Grid 12) := box27034_10_gram297_run0Rows.map Grid.ofRows
private theorem box27034_10_gram297_run0_eq : (box27034_10_gram296_left.bind (run row27034Orientation.signs 6 0xb410b310321021b0b120b260)) = box27034_10_gram297_run0 := by decide +kernel

private theorem box27034_10_gram297_run : box27034_10_gram296_left.bind (run row27034Orientation.signs 6 0xb410b310321021b0b120b260) = box27034_10_gram297_run0 :=
  box27034_10_gram297_run0_eq

private def box27034_10_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram297_run0 0 0 4 6 (-139059443395828) false).map Grid.toRows)
private def box27034_10_gram297_left : Option (Grid 12) := box27034_10_gram297_leftRows.map Grid.ofRows
private theorem box27034_10_gram297_left_eq : splitChild? row27034Orientation.signs box27034_10_gram297_run0 0 0 4 6 (-139059443395828) false = box27034_10_gram297_left := by decide +kernel

private def box27034_10_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram297_run0 0 0 4 6 (-139059443395828) true).map Grid.toRows)
private def box27034_10_gram297_right : Option (Grid 12) := box27034_10_gram297_rightRows.map Grid.ofRows
private theorem box27034_10_gram297_right_eq : splitChild? row27034Orientation.signs box27034_10_gram297_run0 0 0 4 6 (-139059443395828) true = box27034_10_gram297_right := by decide +kernel

private def box27034_10_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram297_left.bind (run row27034Orientation.signs 13 0x432132403210429692b3b96342b021b0b140b496639493646340))).map Grid.toRows)
private def box27034_10_gram298_run0 : Option (Grid 12) := box27034_10_gram298_run0Rows.map Grid.ofRows
private theorem box27034_10_gram298_run0_eq : (box27034_10_gram297_left.bind (run row27034Orientation.signs 13 0x432132403210429692b3b96342b021b0b140b496639493646340)) = box27034_10_gram298_run0 := by decide +kernel

private theorem box27034_10_gram298_run : box27034_10_gram297_left.bind (run row27034Orientation.signs 13 0x432132403210429692b3b96342b021b0b140b496639493646340) = box27034_10_gram298_run0 :=
  box27034_10_gram298_run0_eq

def box27034_10_gram298 : Tree 12 := .close 13 0x432132403210429692b3b96342b021b0b140b496639493646340
private theorem box27034_10_gram298_checked : box27034_10_gram298.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram297_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram298_run (by decide +kernel)

private def box27034_10_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram297_right.bind (run row27034Orientation.signs 7 0x429692b342b0b4609364b4636340))).map Grid.toRows)
private def box27034_10_gram299_run0 : Option (Grid 12) := box27034_10_gram299_run0Rows.map Grid.ofRows
private theorem box27034_10_gram299_run0_eq : (box27034_10_gram297_right.bind (run row27034Orientation.signs 7 0x429692b342b0b4609364b4636340)) = box27034_10_gram299_run0 := by decide +kernel

private theorem box27034_10_gram299_run : box27034_10_gram297_right.bind (run row27034Orientation.signs 7 0x429692b342b0b4609364b4636340) = box27034_10_gram299_run0 :=
  box27034_10_gram299_run0_eq

def box27034_10_gram299 : Tree 12 := .close 7 0x429692b342b0b4609364b4636340
private theorem box27034_10_gram299_checked : box27034_10_gram299.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram297_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram299_run (by decide +kernel)

def box27034_10_gram297 : Tree 12 := .split 6 0xb410b310321021b0b120b260 4 6 (-139059443395828) box27034_10_gram298 box27034_10_gram299
private theorem box27034_10_gram297_checked : box27034_10_gram297.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram296_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram297_run box27034_10_gram297_left_eq box27034_10_gram297_right_eq box27034_10_gram298_checked box27034_10_gram299_checked

private def box27034_10_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram296_right.bind (run row27034Orientation.signs 10 0x42b0b410b310321021b0b140b120b460b2606120))).map Grid.toRows)
private def box27034_10_gram300_run0 : Option (Grid 12) := box27034_10_gram300_run0Rows.map Grid.ofRows
private theorem box27034_10_gram300_run0_eq : (box27034_10_gram296_right.bind (run row27034Orientation.signs 10 0x42b0b410b310321021b0b140b120b460b2606120)) = box27034_10_gram300_run0 := by decide +kernel

private theorem box27034_10_gram300_run : box27034_10_gram296_right.bind (run row27034Orientation.signs 10 0x42b0b410b310321021b0b140b120b460b2606120) = box27034_10_gram300_run0 :=
  box27034_10_gram300_run0_eq

private def box27034_10_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram300_run0 0 0 4 6 (-139059443395828) false).map Grid.toRows)
private def box27034_10_gram300_left : Option (Grid 12) := box27034_10_gram300_leftRows.map Grid.ofRows
private theorem box27034_10_gram300_left_eq : splitChild? row27034Orientation.signs box27034_10_gram300_run0 0 0 4 6 (-139059443395828) false = box27034_10_gram300_left := by decide +kernel

private def box27034_10_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram300_run0 0 0 4 6 (-139059443395828) true).map Grid.toRows)
private def box27034_10_gram300_right : Option (Grid 12) := box27034_10_gram300_rightRows.map Grid.ofRows
private theorem box27034_10_gram300_right_eq : splitChild? row27034Orientation.signs box27034_10_gram300_run0 0 0 4 6 (-139059443395828) true = box27034_10_gram300_right := by decide +kernel

private def box27034_10_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram300_left.bind (run row27034Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27034_10_gram301_run0 : Option (Grid 12) := box27034_10_gram301_run0Rows.map Grid.ofRows
private theorem box27034_10_gram301_run0_eq : (box27034_10_gram300_left.bind (run row27034Orientation.signs 1 0x6041)) = box27034_10_gram301_run0 := by decide +kernel

private theorem box27034_10_gram301_run : box27034_10_gram300_left.bind (run row27034Orientation.signs 1 0x6041) = box27034_10_gram301_run0 :=
  box27034_10_gram301_run0_eq

def box27034_10_gram301 : Tree 12 := .close 1 0x6041
private theorem box27034_10_gram301_checked : box27034_10_gram301.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram300_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram301_run (by decide +kernel)

private def box27034_10_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram300_right.bind (run row27034Orientation.signs 6 0x429692b3b963423193646340))).map Grid.toRows)
private def box27034_10_gram302_run0 : Option (Grid 12) := box27034_10_gram302_run0Rows.map Grid.ofRows
private theorem box27034_10_gram302_run0_eq : (box27034_10_gram300_right.bind (run row27034Orientation.signs 6 0x429692b3b963423193646340)) = box27034_10_gram302_run0 := by decide +kernel

private theorem box27034_10_gram302_run : box27034_10_gram300_right.bind (run row27034Orientation.signs 6 0x429692b3b963423193646340) = box27034_10_gram302_run0 :=
  box27034_10_gram302_run0_eq

def box27034_10_gram302 : Tree 12 := .close 6 0x429692b3b963423193646340
private theorem box27034_10_gram302_checked : box27034_10_gram302.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram300_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram302_run (by decide +kernel)

def box27034_10_gram300 : Tree 12 := .split 10 0x42b0b410b310321021b0b140b120b460b2606120 4 6 (-139059443395828) box27034_10_gram301 box27034_10_gram302
private theorem box27034_10_gram300_checked : box27034_10_gram300.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram296_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram300_run box27034_10_gram300_left_eq box27034_10_gram300_right_eq box27034_10_gram301_checked box27034_10_gram302_checked

def box27034_10_gram296 : Tree 12 := .split 1 0xb130 0 6 (184920933208458) box27034_10_gram297 box27034_10_gram300
private theorem box27034_10_gram296_checked : box27034_10_gram296.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram288_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram296_run box27034_10_gram296_left_eq box27034_10_gram296_right_eq box27034_10_gram297_checked box27034_10_gram300_checked

def box27034_10_gram288 : Tree 12 := .split 0 0x0 0 11 (90626253487275) box27034_10_gram289 box27034_10_gram296
private theorem box27034_10_gram288_checked : box27034_10_gram288.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram286_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram288_run box27034_10_gram288_left_eq box27034_10_gram288_right_eq box27034_10_gram289_checked box27034_10_gram296_checked

def box27034_10_gram286 : Tree 12 := .split 2 0xb2606120 4 6 (-161990188302143) box27034_10_gram287 box27034_10_gram288
private theorem box27034_10_gram286_checked : box27034_10_gram286.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram256_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram286_run box27034_10_gram286_left_eq box27034_10_gram286_right_eq box27034_10_gram287_checked box27034_10_gram288_checked

def box27034_10_gram256 : Tree 12 := .split 1 0xb310 0 6 (161990188302143) box27034_10_gram257 box27034_10_gram286
private theorem box27034_10_gram256_checked : box27034_10_gram256.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram224_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram256_run box27034_10_gram256_left_eq box27034_10_gram256_right_eq box27034_10_gram257_checked box27034_10_gram286_checked

def box27034_10_gram224 : Tree 12 := .split 2 0xb4966394 0 11 (67181168561775) box27034_10_gram225 box27034_10_gram256
theorem box27034_10_gram224_checked : box27034_10_gram224.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram223_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram224_run box27034_10_gram224_left_eq box27034_10_gram224_right_eq box27034_10_gram225_checked box27034_10_gram256_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
