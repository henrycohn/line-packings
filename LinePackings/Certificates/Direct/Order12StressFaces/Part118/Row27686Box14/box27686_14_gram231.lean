module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

/-! # Gram checks for row 27686 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_14_gram231_run : box27686_14_gram230_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram230_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram230_left

private def box27686_14_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram230_left 0 0 1 10 (67499614214712) false).map Grid.toRows)
private def box27686_14_gram231_left : Option (Grid 12) := box27686_14_gram231_leftRows.map Grid.ofRows
private theorem box27686_14_gram231_left_eq : splitChild? row27686Orientation.signs box27686_14_gram230_left 0 0 1 10 (67499614214712) false = box27686_14_gram231_left := by decide +kernel

private def box27686_14_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram230_left 0 0 1 10 (67499614214712) true).map Grid.toRows)
private def box27686_14_gram231_right : Option (Grid 12) := box27686_14_gram231_rightRows.map Grid.ofRows
private theorem box27686_14_gram231_right_eq : splitChild? row27686Orientation.signs box27686_14_gram230_left 0 0 1 10 (67499614214712) true = box27686_14_gram231_right := by decide +kernel

private theorem box27686_14_gram232_run : box27686_14_gram231_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram231_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram231_left

private def box27686_14_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram231_left 0 0 3 7 (-8825760515265) false).map Grid.toRows)
private def box27686_14_gram232_left : Option (Grid 12) := box27686_14_gram232_leftRows.map Grid.ofRows
private theorem box27686_14_gram232_left_eq : splitChild? row27686Orientation.signs box27686_14_gram231_left 0 0 3 7 (-8825760515265) false = box27686_14_gram232_left := by decide +kernel

private def box27686_14_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram231_left 0 0 3 7 (-8825760515265) true).map Grid.toRows)
private def box27686_14_gram232_right : Option (Grid 12) := box27686_14_gram232_rightRows.map Grid.ofRows
private theorem box27686_14_gram232_right_eq : splitChild? row27686Orientation.signs box27686_14_gram231_left 0 0 3 7 (-8825760515265) true = box27686_14_gram232_right := by decide +kernel

private theorem box27686_14_gram233_run : box27686_14_gram232_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram232_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram232_left

private def box27686_14_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram232_left 0 0 1 7 (-90676120585679) false).map Grid.toRows)
private def box27686_14_gram233_left : Option (Grid 12) := box27686_14_gram233_leftRows.map Grid.ofRows
private theorem box27686_14_gram233_left_eq : splitChild? row27686Orientation.signs box27686_14_gram232_left 0 0 1 7 (-90676120585679) false = box27686_14_gram233_left := by decide +kernel

private def box27686_14_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram232_left 0 0 1 7 (-90676120585679) true).map Grid.toRows)
private def box27686_14_gram233_right : Option (Grid 12) := box27686_14_gram233_rightRows.map Grid.ofRows
private theorem box27686_14_gram233_right_eq : splitChild? row27686Orientation.signs box27686_14_gram232_left 0 0 1 7 (-90676120585679) true = box27686_14_gram233_right := by decide +kernel

private def box27686_14_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram233_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_14_gram234_run0 : Option (Grid 12) := box27686_14_gram234_run0Rows.map Grid.ofRows
private theorem box27686_14_gram234_run0_eq : (box27686_14_gram233_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_14_gram234_run0 := by decide +kernel

private theorem box27686_14_gram234_run : box27686_14_gram233_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_14_gram234_run0 :=
  box27686_14_gram234_run0_eq

private def box27686_14_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram234_run0 0 0 1 10 (44323107843746) false).map Grid.toRows)
private def box27686_14_gram234_left : Option (Grid 12) := box27686_14_gram234_leftRows.map Grid.ofRows
private theorem box27686_14_gram234_left_eq : splitChild? row27686Orientation.signs box27686_14_gram234_run0 0 0 1 10 (44323107843746) false = box27686_14_gram234_left := by decide +kernel

private def box27686_14_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram234_run0 0 0 1 10 (44323107843746) true).map Grid.toRows)
private def box27686_14_gram234_right : Option (Grid 12) := box27686_14_gram234_rightRows.map Grid.ofRows
private theorem box27686_14_gram234_right_eq : splitChild? row27686Orientation.signs box27686_14_gram234_run0 0 0 1 10 (44323107843746) true = box27686_14_gram234_right := by decide +kernel

private def box27686_14_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram234_left.bind (run row27686Orientation.signs 14 0x874184909810917487a18471978084a78173807387a187a3a471a371))).map Grid.toRows)
private def box27686_14_gram235_run0 : Option (Grid 12) := box27686_14_gram235_run0Rows.map Grid.ofRows
private theorem box27686_14_gram235_run0_eq : (box27686_14_gram234_left.bind (run row27686Orientation.signs 14 0x874184909810917487a18471978084a78173807387a187a3a471a371)) = box27686_14_gram235_run0 := by decide +kernel

private theorem box27686_14_gram235_run : box27686_14_gram234_left.bind (run row27686Orientation.signs 14 0x874184909810917487a18471978084a78173807387a187a3a471a371) = box27686_14_gram235_run0 :=
  box27686_14_gram235_run0_eq

def box27686_14_gram235 : Tree 12 := .close 14 0x874184909810917487a18471978084a78173807387a187a3a471a371
private theorem box27686_14_gram235_checked : box27686_14_gram235.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram234_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram235_run (by decide +kernel)

private def box27686_14_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram234_right.bind (run row27686Orientation.signs 13 0x8174849398108073914387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_14_gram236_run0 : Option (Grid 12) := box27686_14_gram236_run0Rows.map Grid.ofRows
private theorem box27686_14_gram236_run0_eq : (box27686_14_gram234_right.bind (run row27686Orientation.signs 13 0x8174849398108073914387a14371437587a375a154a1a471a371)) = box27686_14_gram236_run0 := by decide +kernel

private theorem box27686_14_gram236_run : box27686_14_gram234_right.bind (run row27686Orientation.signs 13 0x8174849398108073914387a14371437587a375a154a1a471a371) = box27686_14_gram236_run0 :=
  box27686_14_gram236_run0_eq

def box27686_14_gram236 : Tree 12 := .close 13 0x8174849398108073914387a14371437587a375a154a1a471a371
private theorem box27686_14_gram236_checked : box27686_14_gram236.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram234_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram236_run (by decide +kernel)

def box27686_14_gram234 : Tree 12 := .split 1 0x7031 1 10 (44323107843746) box27686_14_gram235 box27686_14_gram236
private theorem box27686_14_gram234_checked : box27686_14_gram234.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram233_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram234_run box27686_14_gram234_left_eq box27686_14_gram234_right_eq box27686_14_gram235_checked box27686_14_gram236_checked

private def box27686_14_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram233_right.bind (run row27686Orientation.signs 21 0xa87187417184817484934371984098308073703287a14381847184a7817387a1327087a3a471a3717031))).map Grid.toRows)
private def box27686_14_gram237_run0 : Option (Grid 12) := box27686_14_gram237_run0Rows.map Grid.ofRows
private theorem box27686_14_gram237_run0_eq : (box27686_14_gram233_right.bind (run row27686Orientation.signs 21 0xa87187417184817484934371984098308073703287a14381847184a7817387a1327087a3a471a3717031)) = box27686_14_gram237_run0 := by decide +kernel

private theorem box27686_14_gram237_run : box27686_14_gram233_right.bind (run row27686Orientation.signs 21 0xa87187417184817484934371984098308073703287a14381847184a7817387a1327087a3a471a3717031) = box27686_14_gram237_run0 :=
  box27686_14_gram237_run0_eq

def box27686_14_gram237 : Tree 12 := .close 21 0xa87187417184817484934371984098308073703287a14381847184a7817387a1327087a3a471a3717031
private theorem box27686_14_gram237_checked : box27686_14_gram237.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram233_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram237_run (by decide +kernel)

def box27686_14_gram233 : Tree 12 := .split 0 0x0 1 7 (-90676120585679) box27686_14_gram234 box27686_14_gram237
private theorem box27686_14_gram233_checked : box27686_14_gram233.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram232_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram233_run box27686_14_gram233_left_eq box27686_14_gram233_right_eq box27686_14_gram234_checked box27686_14_gram237_checked

private theorem box27686_14_gram238_run : box27686_14_gram232_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram232_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram232_right

private def box27686_14_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram232_right 0 0 1 7 (-90676120585679) false).map Grid.toRows)
private def box27686_14_gram238_left : Option (Grid 12) := box27686_14_gram238_leftRows.map Grid.ofRows
private theorem box27686_14_gram238_left_eq : splitChild? row27686Orientation.signs box27686_14_gram232_right 0 0 1 7 (-90676120585679) false = box27686_14_gram238_left := by decide +kernel

private def box27686_14_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram232_right 0 0 1 7 (-90676120585679) true).map Grid.toRows)
private def box27686_14_gram238_right : Option (Grid 12) := box27686_14_gram238_rightRows.map Grid.ofRows
private theorem box27686_14_gram238_right_eq : splitChild? row27686Orientation.signs box27686_14_gram232_right 0 0 1 7 (-90676120585679) true = box27686_14_gram238_right := by decide +kernel

private def box27686_14_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram238_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_14_gram239_run0 : Option (Grid 12) := box27686_14_gram239_run0Rows.map Grid.ofRows
private theorem box27686_14_gram239_run0_eq : (box27686_14_gram238_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_14_gram239_run0 := by decide +kernel

private theorem box27686_14_gram239_run : box27686_14_gram238_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_14_gram239_run0 :=
  box27686_14_gram239_run0_eq

private def box27686_14_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram239_run0 0 0 1 10 (44323107843746) false).map Grid.toRows)
private def box27686_14_gram239_left : Option (Grid 12) := box27686_14_gram239_leftRows.map Grid.ofRows
private theorem box27686_14_gram239_left_eq : splitChild? row27686Orientation.signs box27686_14_gram239_run0 0 0 1 10 (44323107843746) false = box27686_14_gram239_left := by decide +kernel

private def box27686_14_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram239_run0 0 0 1 10 (44323107843746) true).map Grid.toRows)
private def box27686_14_gram239_right : Option (Grid 12) := box27686_14_gram239_rightRows.map Grid.ofRows
private theorem box27686_14_gram239_right_eq : splitChild? row27686Orientation.signs box27686_14_gram239_run0 0 0 1 10 (44323107843746) true = box27686_14_gram239_right := by decide +kernel

private def box27686_14_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram239_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_14_gram240_run0 : Option (Grid 12) := box27686_14_gram240_run0Rows.map Grid.ofRows
private theorem box27686_14_gram240_run0_eq : (box27686_14_gram239_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_14_gram240_run0 := by decide +kernel

private theorem box27686_14_gram240_run : box27686_14_gram239_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_14_gram240_run0 :=
  box27686_14_gram240_run0_eq

private def box27686_14_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram240_run0 0 0 3 7 (3140040204500) false).map Grid.toRows)
private def box27686_14_gram240_left : Option (Grid 12) := box27686_14_gram240_leftRows.map Grid.ofRows
private theorem box27686_14_gram240_left_eq : splitChild? row27686Orientation.signs box27686_14_gram240_run0 0 0 3 7 (3140040204500) false = box27686_14_gram240_left := by decide +kernel

private def box27686_14_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram240_run0 0 0 3 7 (3140040204500) true).map Grid.toRows)
private def box27686_14_gram240_right : Option (Grid 12) := box27686_14_gram240_rightRows.map Grid.ofRows
private theorem box27686_14_gram240_right_eq : splitChild? row27686Orientation.signs box27686_14_gram240_run0 0 0 3 7 (3140040204500) true = box27686_14_gram240_right := by decide +kernel

private def box27686_14_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram240_left.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_14_gram241_run0 : Option (Grid 12) := box27686_14_gram241_run0Rows.map Grid.ofRows
private theorem box27686_14_gram241_run0_eq : (box27686_14_gram240_left.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031)) = box27686_14_gram241_run0 := by decide +kernel

private theorem box27686_14_gram241_run : box27686_14_gram240_left.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031) = box27686_14_gram241_run0 :=
  box27686_14_gram241_run0_eq

def box27686_14_gram241 : Tree 12 := .close 10 0x874184909840983084a7807387a187a3a3717031
private theorem box27686_14_gram241_checked : box27686_14_gram241.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram240_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram241_run (by decide +kernel)

private def box27686_14_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram240_right.bind (run row27686Orientation.signs 9 0x874184909840983084a7807387a187a3a371))).map Grid.toRows)
private def box27686_14_gram242_run0 : Option (Grid 12) := box27686_14_gram242_run0Rows.map Grid.ofRows
private theorem box27686_14_gram242_run0_eq : (box27686_14_gram240_right.bind (run row27686Orientation.signs 9 0x874184909840983084a7807387a187a3a371)) = box27686_14_gram242_run0 := by decide +kernel

private theorem box27686_14_gram242_run : box27686_14_gram240_right.bind (run row27686Orientation.signs 9 0x874184909840983084a7807387a187a3a371) = box27686_14_gram242_run0 :=
  box27686_14_gram242_run0_eq

def box27686_14_gram242 : Tree 12 := .close 9 0x874184909840983084a7807387a187a3a371
private theorem box27686_14_gram242_checked : box27686_14_gram242.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram240_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram242_run (by decide +kernel)

def box27686_14_gram240 : Tree 12 := .split 1 0xa471 3 7 (3140040204500) box27686_14_gram241 box27686_14_gram242
private theorem box27686_14_gram240_checked : box27686_14_gram240.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram239_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram240_run box27686_14_gram240_left_eq box27686_14_gram240_right_eq box27686_14_gram241_checked box27686_14_gram242_checked

private def box27686_14_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram239_right.bind (run row27686Orientation.signs 14 0x87418490984084a78493807387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_14_gram243_run0 : Option (Grid 12) := box27686_14_gram243_run0Rows.map Grid.ofRows
private theorem box27686_14_gram243_run0_eq : (box27686_14_gram239_right.bind (run row27686Orientation.signs 14 0x87418490984084a78493807387a14371437587a375a154a1a471a371)) = box27686_14_gram243_run0 := by decide +kernel

private theorem box27686_14_gram243_run : box27686_14_gram239_right.bind (run row27686Orientation.signs 14 0x87418490984084a78493807387a14371437587a375a154a1a471a371) = box27686_14_gram243_run0 :=
  box27686_14_gram243_run0_eq

def box27686_14_gram243 : Tree 12 := .close 14 0x87418490984084a78493807387a14371437587a375a154a1a471a371
private theorem box27686_14_gram243_checked : box27686_14_gram243.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram239_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram243_run (by decide +kernel)

def box27686_14_gram239 : Tree 12 := .split 2 0x84717031 1 10 (44323107843746) box27686_14_gram240 box27686_14_gram243
private theorem box27686_14_gram239_checked : box27686_14_gram239.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram238_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram239_run box27686_14_gram239_left_eq box27686_14_gram239_right_eq box27686_14_gram240_checked box27686_14_gram243_checked

private def box27686_14_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram238_right.bind (run row27686Orientation.signs 21 0x917497839873917387a1973191749783817387a19840983084a78173807387a187a3a4718471a3717031))).map Grid.toRows)
private def box27686_14_gram244_run0 : Option (Grid 12) := box27686_14_gram244_run0Rows.map Grid.ofRows
private theorem box27686_14_gram244_run0_eq : (box27686_14_gram238_right.bind (run row27686Orientation.signs 21 0x917497839873917387a1973191749783817387a19840983084a78173807387a187a3a4718471a3717031)) = box27686_14_gram244_run0 := by decide +kernel

private theorem box27686_14_gram244_run : box27686_14_gram238_right.bind (run row27686Orientation.signs 21 0x917497839873917387a1973191749783817387a19840983084a78173807387a187a3a4718471a3717031) = box27686_14_gram244_run0 :=
  box27686_14_gram244_run0_eq

def box27686_14_gram244 : Tree 12 := .close 21 0x917497839873917387a1973191749783817387a19840983084a78173807387a187a3a4718471a3717031
private theorem box27686_14_gram244_checked : box27686_14_gram244.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram238_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram244_run (by decide +kernel)

def box27686_14_gram238 : Tree 12 := .split 0 0x0 1 7 (-90676120585679) box27686_14_gram239 box27686_14_gram244
private theorem box27686_14_gram238_checked : box27686_14_gram238.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram232_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram238_run box27686_14_gram238_left_eq box27686_14_gram238_right_eq box27686_14_gram239_checked box27686_14_gram244_checked

def box27686_14_gram232 : Tree 12 := .split 0 0x0 3 7 (-8825760515265) box27686_14_gram233 box27686_14_gram238
private theorem box27686_14_gram232_checked : box27686_14_gram232.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram231_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram232_run box27686_14_gram232_left_eq box27686_14_gram232_right_eq box27686_14_gram233_checked box27686_14_gram238_checked

private def box27686_14_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram231_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_14_gram245_run0 : Option (Grid 12) := box27686_14_gram245_run0Rows.map Grid.ofRows
private theorem box27686_14_gram245_run0_eq : (box27686_14_gram231_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_14_gram245_run0 := by decide +kernel

private theorem box27686_14_gram245_run : box27686_14_gram231_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_14_gram245_run0 :=
  box27686_14_gram245_run0_eq

private def box27686_14_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram245_run0 0 0 3 7 (-8825760515265) false).map Grid.toRows)
private def box27686_14_gram245_left : Option (Grid 12) := box27686_14_gram245_leftRows.map Grid.ofRows
private theorem box27686_14_gram245_left_eq : splitChild? row27686Orientation.signs box27686_14_gram245_run0 0 0 3 7 (-8825760515265) false = box27686_14_gram245_left := by decide +kernel

private def box27686_14_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram245_run0 0 0 3 7 (-8825760515265) true).map Grid.toRows)
private def box27686_14_gram245_right : Option (Grid 12) := box27686_14_gram245_rightRows.map Grid.ofRows
private theorem box27686_14_gram245_right_eq : splitChild? row27686Orientation.signs box27686_14_gram245_run0 0 0 3 7 (-8825760515265) true = box27686_14_gram245_right := by decide +kernel

private theorem box27686_14_gram246_run : box27686_14_gram245_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram245_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram245_left

private def box27686_14_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram245_left 0 0 1 7 (-90676120585679) false).map Grid.toRows)
private def box27686_14_gram246_left : Option (Grid 12) := box27686_14_gram246_leftRows.map Grid.ofRows
private theorem box27686_14_gram246_left_eq : splitChild? row27686Orientation.signs box27686_14_gram245_left 0 0 1 7 (-90676120585679) false = box27686_14_gram246_left := by decide +kernel

private def box27686_14_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram245_left 0 0 1 7 (-90676120585679) true).map Grid.toRows)
private def box27686_14_gram246_right : Option (Grid 12) := box27686_14_gram246_rightRows.map Grid.ofRows
private theorem box27686_14_gram246_right_eq : splitChild? row27686Orientation.signs box27686_14_gram245_left 0 0 1 7 (-90676120585679) true = box27686_14_gram246_right := by decide +kernel

private def box27686_14_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram246_left.bind (run row27686Orientation.signs 13 0x8493974198319140403191434371437587a375a1a4715471a371))).map Grid.toRows)
private def box27686_14_gram247_run0 : Option (Grid 12) := box27686_14_gram247_run0Rows.map Grid.ofRows
private theorem box27686_14_gram247_run0_eq : (box27686_14_gram246_left.bind (run row27686Orientation.signs 13 0x8493974198319140403191434371437587a375a1a4715471a371)) = box27686_14_gram247_run0 := by decide +kernel

private theorem box27686_14_gram247_run : box27686_14_gram246_left.bind (run row27686Orientation.signs 13 0x8493974198319140403191434371437587a375a1a4715471a371) = box27686_14_gram247_run0 :=
  box27686_14_gram247_run0_eq

private def box27686_14_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram247_run0 0 0 1 10 (90676120585678) false).map Grid.toRows)
private def box27686_14_gram247_left : Option (Grid 12) := box27686_14_gram247_leftRows.map Grid.ofRows
private theorem box27686_14_gram247_left_eq : splitChild? row27686Orientation.signs box27686_14_gram247_run0 0 0 1 10 (90676120585678) false = box27686_14_gram247_left := by decide +kernel

private def box27686_14_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram247_run0 0 0 1 10 (90676120585678) true).map Grid.toRows)
private def box27686_14_gram247_right : Option (Grid 12) := box27686_14_gram247_rightRows.map Grid.ofRows
private theorem box27686_14_gram247_right_eq : splitChild? row27686Orientation.signs box27686_14_gram247_run0 0 0 1 10 (90676120585678) true = box27686_14_gram247_right := by decide +kernel

private def box27686_14_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram247_left.bind (run row27686Orientation.signs 7 0x81748493984084a7807387a1a471))).map Grid.toRows)
private def box27686_14_gram248_run0 : Option (Grid 12) := box27686_14_gram248_run0Rows.map Grid.ofRows
private theorem box27686_14_gram248_run0_eq : (box27686_14_gram247_left.bind (run row27686Orientation.signs 7 0x81748493984084a7807387a1a471)) = box27686_14_gram248_run0 := by decide +kernel

private theorem box27686_14_gram248_run : box27686_14_gram247_left.bind (run row27686Orientation.signs 7 0x81748493984084a7807387a1a471) = box27686_14_gram248_run0 :=
  box27686_14_gram248_run0_eq

def box27686_14_gram248 : Tree 12 := .close 7 0x81748493984084a7807387a1a471
private theorem box27686_14_gram248_checked : box27686_14_gram248.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram247_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram248_run (by decide +kernel)

private def box27686_14_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram247_right.bind (run row27686Orientation.signs 17 0x71a8817487a18741849381738741984084939871847184a7807387a187a3a371a341))).map Grid.toRows)
private def box27686_14_gram249_run0 : Option (Grid 12) := box27686_14_gram249_run0Rows.map Grid.ofRows
private theorem box27686_14_gram249_run0_eq : (box27686_14_gram247_right.bind (run row27686Orientation.signs 17 0x71a8817487a18741849381738741984084939871847184a7807387a187a3a371a341)) = box27686_14_gram249_run0 := by decide +kernel

private theorem box27686_14_gram249_run : box27686_14_gram247_right.bind (run row27686Orientation.signs 17 0x71a8817487a18741849381738741984084939871847184a7807387a187a3a371a341) = box27686_14_gram249_run0 :=
  box27686_14_gram249_run0_eq

def box27686_14_gram249 : Tree 12 := .close 17 0x71a8817487a18741849381738741984084939871847184a7807387a187a3a371a341
private theorem box27686_14_gram249_checked : box27686_14_gram249.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram247_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram249_run (by decide +kernel)

def box27686_14_gram247 : Tree 12 := .split 13 0x8493974198319140403191434371437587a375a1a4715471a371 1 10 (90676120585678) box27686_14_gram248 box27686_14_gram249
private theorem box27686_14_gram247_checked : box27686_14_gram247.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram246_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram247_run box27686_14_gram247_left_eq box27686_14_gram247_right_eq box27686_14_gram248_checked box27686_14_gram249_checked

private def box27686_14_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram246_right.bind (run row27686Orientation.signs 4 0x327087a3a3717031))).map Grid.toRows)
private def box27686_14_gram250_run0 : Option (Grid 12) := box27686_14_gram250_run0Rows.map Grid.ofRows
private theorem box27686_14_gram250_run0_eq : (box27686_14_gram246_right.bind (run row27686Orientation.signs 4 0x327087a3a3717031)) = box27686_14_gram250_run0 := by decide +kernel

private theorem box27686_14_gram250_run : box27686_14_gram246_right.bind (run row27686Orientation.signs 4 0x327087a3a3717031) = box27686_14_gram250_run0 :=
  box27686_14_gram250_run0_eq

private def box27686_14_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram250_run0 0 0 1 10 (90676120585678) false).map Grid.toRows)
private def box27686_14_gram250_left : Option (Grid 12) := box27686_14_gram250_leftRows.map Grid.ofRows
private theorem box27686_14_gram250_left_eq : splitChild? row27686Orientation.signs box27686_14_gram250_run0 0 0 1 10 (90676120585678) false = box27686_14_gram250_left := by decide +kernel

private def box27686_14_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram250_run0 0 0 1 10 (90676120585678) true).map Grid.toRows)
private def box27686_14_gram250_right : Option (Grid 12) := box27686_14_gram250_rightRows.map Grid.ofRows
private theorem box27686_14_gram250_right_eq : splitChild? row27686Orientation.signs box27686_14_gram250_run0 0 0 1 10 (90676120585678) true = box27686_14_gram250_right := by decide +kernel

private def box27686_14_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram250_left.bind (run row27686Orientation.signs 19 0x87a1874171848174849387a19810817380739143703287a143714375817387a175a154a1a471))).map Grid.toRows)
private def box27686_14_gram251_run0 : Option (Grid 12) := box27686_14_gram251_run0Rows.map Grid.ofRows
private theorem box27686_14_gram251_run0_eq : (box27686_14_gram250_left.bind (run row27686Orientation.signs 19 0x87a1874171848174849387a19810817380739143703287a143714375817387a175a154a1a471)) = box27686_14_gram251_run0 := by decide +kernel

private theorem box27686_14_gram251_run : box27686_14_gram250_left.bind (run row27686Orientation.signs 19 0x87a1874171848174849387a19810817380739143703287a143714375817387a175a154a1a471) = box27686_14_gram251_run0 :=
  box27686_14_gram251_run0_eq

def box27686_14_gram251 : Tree 12 := .close 19 0x87a1874171848174849387a19810817380739143703287a143714375817387a175a154a1a471
private theorem box27686_14_gram251_checked : box27686_14_gram251.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram250_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram251_run (by decide +kernel)

private def box27686_14_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram250_right.bind (run row27686Orientation.signs 17 0x703232108493987197419140213050414031914343714375217387a175a154a1a471))).map Grid.toRows)
private def box27686_14_gram252_run0 : Option (Grid 12) := box27686_14_gram252_run0Rows.map Grid.ofRows
private theorem box27686_14_gram252_run0_eq : (box27686_14_gram250_right.bind (run row27686Orientation.signs 17 0x703232108493987197419140213050414031914343714375217387a175a154a1a471)) = box27686_14_gram252_run0 := by decide +kernel

private theorem box27686_14_gram252_run : box27686_14_gram250_right.bind (run row27686Orientation.signs 17 0x703232108493987197419140213050414031914343714375217387a175a154a1a471) = box27686_14_gram252_run0 :=
  box27686_14_gram252_run0_eq

private def box27686_14_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram252_run0 0 0 3 7 (-20791561235030) false).map Grid.toRows)
private def box27686_14_gram252_left : Option (Grid 12) := box27686_14_gram252_leftRows.map Grid.ofRows
private theorem box27686_14_gram252_left_eq : splitChild? row27686Orientation.signs box27686_14_gram252_run0 0 0 3 7 (-20791561235030) false = box27686_14_gram252_left := by decide +kernel

private def box27686_14_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram252_run0 0 0 3 7 (-20791561235030) true).map Grid.toRows)
private def box27686_14_gram252_right : Option (Grid 12) := box27686_14_gram252_rightRows.map Grid.ofRows
private theorem box27686_14_gram252_right_eq : splitChild? row27686Orientation.signs box27686_14_gram252_run0 0 0 3 7 (-20791561235030) true = box27686_14_gram252_right := by decide +kernel

private def box27686_14_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram252_left.bind (run row27686Orientation.signs 32 0x7632769196816190967097409140632086b963b961a996b8b39860977094917497839083987381738073769296726152605287a18091a981a97187418621974096b87094917497839283908398738273527381732173807350736152703287a18091a9819741874186219140213032107094917497839083987382735273817321738073615287a187418041213032108173217387a18471974187412130321091748493978352738173217387a18471984091402130321081732173807387a18471537140312130321075a3847381732173a3714371))).map Grid.toRows)
private def box27686_14_gram253_run0 : Option (Grid 12) := box27686_14_gram253_run0Rows.map Grid.ofRows
private theorem box27686_14_gram253_run0_eq : (box27686_14_gram252_left.bind (run row27686Orientation.signs 32 0x7632769196816190967097409140632086b963b961a996b8b39860977094917497839083987381738073769296726152605287a18091a981a97187418621974096b87094917497839283908398738273527381732173807350736152703287a18091a9819741874186219140213032107094917497839083987382735273817321738073615287a187418041213032108173217387a18471974187412130321091748493978352738173217387a18471984091402130321081732173807387a18471537140312130321075a3847381732173a3714371)) = box27686_14_gram253_run0 := by decide +kernel

private def box27686_14_gram253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram253_run0.bind (run row27686Orientation.signs 32 0x7632769196816190967097409140632086b963b961a996b8b39860977094917497839083987381738073769296726152605287a18091a981a97187418621974096b87094917497839283908398738273527381732173807350736152703287a18091a9819741874186219140213032107094917497839083987382735273817321738073615287a187418041213032108173217387a1))).map Grid.toRows)
private def box27686_14_gram253_run32 : Option (Grid 12) := box27686_14_gram253_run32Rows.map Grid.ofRows
private theorem box27686_14_gram253_run32_eq : (box27686_14_gram253_run0.bind (run row27686Orientation.signs 32 0x7632769196816190967097409140632086b963b961a996b8b39860977094917497839083987381738073769296726152605287a18091a981a97187418621974096b87094917497839283908398738273527381732173807350736152703287a18091a9819741874186219140213032107094917497839083987382735273817321738073615287a187418041213032108173217387a1)) = box27686_14_gram253_run32 := by decide +kernel

private def box27686_14_gram253_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram253_run32.bind (run row27686Orientation.signs 32 0x7632769196816190967097409140632086b963b961a996b8b39860977094917497839083987381738073769296726152605287a18091a981a97187418621974096b87094917497839283908398738273527381732173))).map Grid.toRows)
private def box27686_14_gram253_run64 : Option (Grid 12) := box27686_14_gram253_run64Rows.map Grid.ofRows
private theorem box27686_14_gram253_run64_eq : (box27686_14_gram253_run32.bind (run row27686Orientation.signs 32 0x7632769196816190967097409140632086b963b961a996b8b39860977094917497839083987381738073769296726152605287a18091a981a97187418621974096b87094917497839283908398738273527381732173)) = box27686_14_gram253_run64 := by decide +kernel

private def box27686_14_gram253_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram253_run64.bind (run row27686Orientation.signs 11 0x7632769196816190967097409140632086b963b961a9))).map Grid.toRows)
private def box27686_14_gram253_run96 : Option (Grid 12) := box27686_14_gram253_run96Rows.map Grid.ofRows
private theorem box27686_14_gram253_run96_eq : (box27686_14_gram253_run64.bind (run row27686Orientation.signs 11 0x7632769196816190967097409140632086b963b961a9)) = box27686_14_gram253_run96 := by decide +kernel

private theorem box27686_14_gram253_run : box27686_14_gram252_left.bind (run row27686Orientation.signs 107 0x7632769196816190967097409140632086b963b961a996b8b39860977094917497839083987381738073769296726152605287a18091a981a97187418621974096b87094917497839283908398738273527381732173807350736152703287a18091a9819741874186219140213032107094917497839083987382735273817321738073615287a187418041213032108173217387a18471974187412130321091748493978352738173217387a18471984091402130321081732173807387a18471537140312130321075a3847381732173a3714371) = box27686_14_gram253_run96 :=
  run_from_eq row27686Orientation.signs 32 75 0x7632769196816190967097409140632086b963b961a996b8b39860977094917497839083987381738073769296726152605287a18091a981a97187418621974096b87094917497839283908398738273527381732173807350736152703287a18091a9819741874186219140213032107094917497839083987382735273817321738073615287a187418041213032108173217387a18471974187412130321091748493978352738173217387a18471984091402130321081732173807387a18471537140312130321075a3847381732173a3714371 box27686_14_gram253_run0_eq (run_from_eq row27686Orientation.signs 32 43 0x7632769196816190967097409140632086b963b961a996b8b39860977094917497839083987381738073769296726152605287a18091a981a97187418621974096b87094917497839283908398738273527381732173807350736152703287a18091a9819741874186219140213032107094917497839083987382735273817321738073615287a187418041213032108173217387a1 box27686_14_gram253_run32_eq (run_from_eq row27686Orientation.signs 32 11 0x7632769196816190967097409140632086b963b961a996b8b39860977094917497839083987381738073769296726152605287a18091a981a97187418621974096b87094917497839283908398738273527381732173 box27686_14_gram253_run64_eq (box27686_14_gram253_run96_eq)))

def box27686_14_gram253 : Tree 12 := .close 107 0x7632769196816190967097409140632086b963b961a996b8b39860977094917497839083987381738073769296726152605287a18091a981a97187418621974096b87094917497839283908398738273527381732173807350736152703287a18091a9819741874186219140213032107094917497839083987382735273817321738073615287a187418041213032108173217387a18471974187412130321091748493978352738173217387a18471984091402130321081732173807387a18471537140312130321075a3847381732173a3714371
private theorem box27686_14_gram253_checked : box27686_14_gram253.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram252_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram253_run (by decide +kernel)

private def box27686_14_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram252_right.bind (run row27686Orientation.signs 32 0x7052502152b67094b2849783b573b2738273527387a1b781b481428184718741823021303210b398b19842a7b794b1849174b193978390839873a27382738173217387a18091a48184718741973121303210b3989174978391738173217387a1874198402130321084939783817321738073703287a18471874198402130321084938173217387a18471537198402130321075a38473817321738073a3717031))).map Grid.toRows)
private def box27686_14_gram254_run0 : Option (Grid 12) := box27686_14_gram254_run0Rows.map Grid.ofRows
private theorem box27686_14_gram254_run0_eq : (box27686_14_gram252_right.bind (run row27686Orientation.signs 32 0x7052502152b67094b2849783b573b2738273527387a1b781b481428184718741823021303210b398b19842a7b794b1849174b193978390839873a27382738173217387a18091a48184718741973121303210b3989174978391738173217387a1874198402130321084939783817321738073703287a18471874198402130321084938173217387a18471537198402130321075a38473817321738073a3717031)) = box27686_14_gram254_run0 := by decide +kernel

private def box27686_14_gram254_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram254_run0.bind (run row27686Orientation.signs 32 0x7052502152b67094b2849783b573b2738273527387a1b781b481428184718741823021303210b398b19842a7b794b1849174b193978390839873a27382738173217387a18091a48184718741973121303210b3989174978391738173217387a1))).map Grid.toRows)
private def box27686_14_gram254_run32 : Option (Grid 12) := box27686_14_gram254_run32Rows.map Grid.ofRows
private theorem box27686_14_gram254_run32_eq : (box27686_14_gram254_run0.bind (run row27686Orientation.signs 32 0x7052502152b67094b2849783b573b2738273527387a1b781b481428184718741823021303210b398b19842a7b794b1849174b193978390839873a27382738173217387a18091a48184718741973121303210b3989174978391738173217387a1)) = box27686_14_gram254_run32 := by decide +kernel

private def box27686_14_gram254_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram254_run32.bind (run row27686Orientation.signs 16 0x7052502152b67094b2849783b573b2738273527387a1b781b481428184718741))).map Grid.toRows)
private def box27686_14_gram254_run64 : Option (Grid 12) := box27686_14_gram254_run64Rows.map Grid.ofRows
private theorem box27686_14_gram254_run64_eq : (box27686_14_gram254_run32.bind (run row27686Orientation.signs 16 0x7052502152b67094b2849783b573b2738273527387a1b781b481428184718741)) = box27686_14_gram254_run64 := by decide +kernel

private theorem box27686_14_gram254_run : box27686_14_gram252_right.bind (run row27686Orientation.signs 80 0x7052502152b67094b2849783b573b2738273527387a1b781b481428184718741823021303210b398b19842a7b794b1849174b193978390839873a27382738173217387a18091a48184718741973121303210b3989174978391738173217387a1874198402130321084939783817321738073703287a18471874198402130321084938173217387a18471537198402130321075a38473817321738073a3717031) = box27686_14_gram254_run64 :=
  run_from_eq row27686Orientation.signs 32 48 0x7052502152b67094b2849783b573b2738273527387a1b781b481428184718741823021303210b398b19842a7b794b1849174b193978390839873a27382738173217387a18091a48184718741973121303210b3989174978391738173217387a1874198402130321084939783817321738073703287a18471874198402130321084938173217387a18471537198402130321075a38473817321738073a3717031 box27686_14_gram254_run0_eq (run_from_eq row27686Orientation.signs 32 16 0x7052502152b67094b2849783b573b2738273527387a1b781b481428184718741823021303210b398b19842a7b794b1849174b193978390839873a27382738173217387a18091a48184718741973121303210b3989174978391738173217387a1 box27686_14_gram254_run32_eq (box27686_14_gram254_run64_eq))

def box27686_14_gram254 : Tree 12 := .close 80 0x7052502152b67094b2849783b573b2738273527387a1b781b481428184718741823021303210b398b19842a7b794b1849174b193978390839873a27382738173217387a18091a48184718741973121303210b3989174978391738173217387a1874198402130321084939783817321738073703287a18471874198402130321084938173217387a18471537198402130321075a38473817321738073a3717031
private theorem box27686_14_gram254_checked : box27686_14_gram254.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram252_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram254_run (by decide +kernel)

def box27686_14_gram252 : Tree 12 := .split 17 0x703232108493987197419140213050414031914343714375217387a175a154a1a471 3 7 (-20791561235030) box27686_14_gram253 box27686_14_gram254
private theorem box27686_14_gram252_checked : box27686_14_gram252.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram250_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram252_run box27686_14_gram252_left_eq box27686_14_gram252_right_eq box27686_14_gram253_checked box27686_14_gram254_checked

def box27686_14_gram250 : Tree 12 := .split 4 0x327087a3a3717031 1 10 (90676120585678) box27686_14_gram251 box27686_14_gram252
private theorem box27686_14_gram250_checked : box27686_14_gram250.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram246_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram250_run box27686_14_gram250_left_eq box27686_14_gram250_right_eq box27686_14_gram251_checked box27686_14_gram252_checked

def box27686_14_gram246 : Tree 12 := .split 0 0x0 1 7 (-90676120585679) box27686_14_gram247 box27686_14_gram250
private theorem box27686_14_gram246_checked : box27686_14_gram246.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram245_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram246_run box27686_14_gram246_left_eq box27686_14_gram246_right_eq box27686_14_gram247_checked box27686_14_gram250_checked

private theorem box27686_14_gram255_run : box27686_14_gram245_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram245_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram245_right

private def box27686_14_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram245_right 0 0 1 7 (-90676120585679) false).map Grid.toRows)
private def box27686_14_gram255_left : Option (Grid 12) := box27686_14_gram255_leftRows.map Grid.ofRows
private theorem box27686_14_gram255_left_eq : splitChild? row27686Orientation.signs box27686_14_gram245_right 0 0 1 7 (-90676120585679) false = box27686_14_gram255_left := by decide +kernel

private def box27686_14_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram245_right 0 0 1 7 (-90676120585679) true).map Grid.toRows)
private def box27686_14_gram255_right : Option (Grid 12) := box27686_14_gram255_rightRows.map Grid.ofRows
private theorem box27686_14_gram255_right_eq : splitChild? row27686Orientation.signs box27686_14_gram245_right 0 0 1 7 (-90676120585679) true = box27686_14_gram255_right := by decide +kernel

private def box27686_14_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram255_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_14_gram256_run0 : Option (Grid 12) := box27686_14_gram256_run0Rows.map Grid.ofRows
private theorem box27686_14_gram256_run0_eq : (box27686_14_gram255_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_14_gram256_run0 := by decide +kernel

private theorem box27686_14_gram256_run : box27686_14_gram255_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_14_gram256_run0 :=
  box27686_14_gram256_run0_eq

private def box27686_14_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram256_run0 0 0 1 10 (90676120585678) false).map Grid.toRows)
private def box27686_14_gram256_left : Option (Grid 12) := box27686_14_gram256_leftRows.map Grid.ofRows
private theorem box27686_14_gram256_left_eq : splitChild? row27686Orientation.signs box27686_14_gram256_run0 0 0 1 10 (90676120585678) false = box27686_14_gram256_left := by decide +kernel

private def box27686_14_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram256_run0 0 0 1 10 (90676120585678) true).map Grid.toRows)
private def box27686_14_gram256_right : Option (Grid 12) := box27686_14_gram256_rightRows.map Grid.ofRows
private theorem box27686_14_gram256_right_eq : splitChild? row27686Orientation.signs box27686_14_gram256_run0 0 0 1 10 (90676120585678) true = box27686_14_gram256_right := by decide +kernel

private def box27686_14_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram256_left.bind (run row27686Orientation.signs 17 0x8174849387a198719741918081738073914387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_14_gram257_run0 : Option (Grid 12) := box27686_14_gram257_run0Rows.map Grid.ofRows
private theorem box27686_14_gram257_run0_eq : (box27686_14_gram256_left.bind (run row27686Orientation.signs 17 0x8174849387a198719741918081738073914387a14371437587a375a154a1a471a371)) = box27686_14_gram257_run0 := by decide +kernel

private theorem box27686_14_gram257_run : box27686_14_gram256_left.bind (run row27686Orientation.signs 17 0x8174849387a198719741918081738073914387a14371437587a375a154a1a471a371) = box27686_14_gram257_run0 :=
  box27686_14_gram257_run0_eq

def box27686_14_gram257 : Tree 12 := .close 17 0x8174849387a198719741918081738073914387a14371437587a375a154a1a471a371
private theorem box27686_14_gram257_checked : box27686_14_gram257.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram256_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram257_run (by decide +kernel)

private def box27686_14_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram256_right.bind (run row27686Orientation.signs 5 0x91434371437554a1a471))).map Grid.toRows)
private def box27686_14_gram258_run0 : Option (Grid 12) := box27686_14_gram258_run0Rows.map Grid.ofRows
private theorem box27686_14_gram258_run0_eq : (box27686_14_gram256_right.bind (run row27686Orientation.signs 5 0x91434371437554a1a471)) = box27686_14_gram258_run0 := by decide +kernel

private theorem box27686_14_gram258_run : box27686_14_gram256_right.bind (run row27686Orientation.signs 5 0x91434371437554a1a471) = box27686_14_gram258_run0 :=
  box27686_14_gram258_run0_eq

private def box27686_14_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram258_run0 0 0 3 7 (3140040204500) false).map Grid.toRows)
private def box27686_14_gram258_left : Option (Grid 12) := box27686_14_gram258_leftRows.map Grid.ofRows
private theorem box27686_14_gram258_left_eq : splitChild? row27686Orientation.signs box27686_14_gram258_run0 0 0 3 7 (3140040204500) false = box27686_14_gram258_left := by decide +kernel

private def box27686_14_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram258_run0 0 0 3 7 (3140040204500) true).map Grid.toRows)
private def box27686_14_gram258_right : Option (Grid 12) := box27686_14_gram258_rightRows.map Grid.ofRows
private theorem box27686_14_gram258_right_eq : splitChild? row27686Orientation.signs box27686_14_gram258_run0 0 0 3 7 (3140040204500) true = box27686_14_gram258_right := by decide +kernel

private def box27686_14_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram258_left.bind (run row27686Orientation.signs 19 0xa981a971973181909180981091749783807387a198108173807387a187a39143a37143717031))).map Grid.toRows)
private def box27686_14_gram259_run0 : Option (Grid 12) := box27686_14_gram259_run0Rows.map Grid.ofRows
private theorem box27686_14_gram259_run0_eq : (box27686_14_gram258_left.bind (run row27686Orientation.signs 19 0xa981a971973181909180981091749783807387a198108173807387a187a39143a37143717031)) = box27686_14_gram259_run0 := by decide +kernel

private theorem box27686_14_gram259_run : box27686_14_gram258_left.bind (run row27686Orientation.signs 19 0xa981a971973181909180981091749783807387a198108173807387a187a39143a37143717031) = box27686_14_gram259_run0 :=
  box27686_14_gram259_run0_eq

def box27686_14_gram259 : Tree 12 := .close 19 0xa981a971973181909180981091749783807387a198108173807387a187a39143a37143717031
private theorem box27686_14_gram259_checked : box27686_14_gram259.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram258_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram259_run (by decide +kernel)

private def box27686_14_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram258_right.bind (run row27686Orientation.signs 11 0x97319174978387a198108173807387a187a3a3717031))).map Grid.toRows)
private def box27686_14_gram260_run0 : Option (Grid 12) := box27686_14_gram260_run0Rows.map Grid.ofRows
private theorem box27686_14_gram260_run0_eq : (box27686_14_gram258_right.bind (run row27686Orientation.signs 11 0x97319174978387a198108173807387a187a3a3717031)) = box27686_14_gram260_run0 := by decide +kernel

private theorem box27686_14_gram260_run : box27686_14_gram258_right.bind (run row27686Orientation.signs 11 0x97319174978387a198108173807387a187a3a3717031) = box27686_14_gram260_run0 :=
  box27686_14_gram260_run0_eq

def box27686_14_gram260 : Tree 12 := .close 11 0x97319174978387a198108173807387a187a3a3717031
private theorem box27686_14_gram260_checked : box27686_14_gram260.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram258_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram260_run (by decide +kernel)

def box27686_14_gram258 : Tree 12 := .split 5 0x91434371437554a1a471 3 7 (3140040204500) box27686_14_gram259 box27686_14_gram260
private theorem box27686_14_gram258_checked : box27686_14_gram258.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram256_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram258_run box27686_14_gram258_left_eq box27686_14_gram258_right_eq box27686_14_gram259_checked box27686_14_gram260_checked

def box27686_14_gram256 : Tree 12 := .split 1 0x7031 1 10 (90676120585678) box27686_14_gram257 box27686_14_gram258
private theorem box27686_14_gram256_checked : box27686_14_gram256.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram255_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram256_run box27686_14_gram256_left_eq box27686_14_gram256_right_eq box27686_14_gram257_checked box27686_14_gram258_checked

private def box27686_14_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram255_right.bind (run row27686Orientation.signs 3 0x87a3a3717031))).map Grid.toRows)
private def box27686_14_gram261_run0 : Option (Grid 12) := box27686_14_gram261_run0Rows.map Grid.ofRows
private theorem box27686_14_gram261_run0_eq : (box27686_14_gram255_right.bind (run row27686Orientation.signs 3 0x87a3a3717031)) = box27686_14_gram261_run0 := by decide +kernel

private theorem box27686_14_gram261_run : box27686_14_gram255_right.bind (run row27686Orientation.signs 3 0x87a3a3717031) = box27686_14_gram261_run0 :=
  box27686_14_gram261_run0_eq

private def box27686_14_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram261_run0 0 0 1 10 (90676120585678) false).map Grid.toRows)
private def box27686_14_gram261_left : Option (Grid 12) := box27686_14_gram261_leftRows.map Grid.ofRows
private theorem box27686_14_gram261_left_eq : splitChild? row27686Orientation.signs box27686_14_gram261_run0 0 0 1 10 (90676120585678) false = box27686_14_gram261_left := by decide +kernel

private def box27686_14_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram261_run0 0 0 1 10 (90676120585678) true).map Grid.toRows)
private def box27686_14_gram261_right : Option (Grid 12) := box27686_14_gram261_rightRows.map Grid.ofRows
private theorem box27686_14_gram261_right_eq : splitChild? row27686Orientation.signs box27686_14_gram261_run0 0 0 1 10 (90676120585678) true = box27686_14_gram261_right := by decide +kernel

private def box27686_14_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram261_left.bind (run row27686Orientation.signs 30 0x87a18791973181909180981080947184917484939783807387a1847197419180984081738073914387a18471437184a74375817387a175a154a1a471))).map Grid.toRows)
private def box27686_14_gram262_run0 : Option (Grid 12) := box27686_14_gram262_run0Rows.map Grid.ofRows
private theorem box27686_14_gram262_run0_eq : (box27686_14_gram261_left.bind (run row27686Orientation.signs 30 0x87a18791973181909180981080947184917484939783807387a1847197419180984081738073914387a18471437184a74375817387a175a154a1a471)) = box27686_14_gram262_run0 := by decide +kernel

private theorem box27686_14_gram262_run : box27686_14_gram261_left.bind (run row27686Orientation.signs 30 0x87a18791973181909180981080947184917484939783807387a1847197419180984081738073914387a18471437184a74375817387a175a154a1a471) = box27686_14_gram262_run0 :=
  box27686_14_gram262_run0_eq

def box27686_14_gram262 : Tree 12 := .close 30 0x87a18791973181909180981080947184917484939783807387a1847197419180984081738073914387a18471437184a74375817387a175a154a1a471
private theorem box27686_14_gram262_checked : box27686_14_gram262.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram261_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram262_run (by decide +kernel)

private def box27686_14_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram261_right.bind (run row27686Orientation.signs 32 0xb39891749783817387a18741817387a1874198408173807387a1809187419173817387a1874184939783817387a1847198109174978384738173807387a180919810917497838173807387a19840849384738173807387a1984084938173807387a1984084938473817380739853954387a19541403185738173914387a153714371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_14_gram263_run0 : Option (Grid 12) := box27686_14_gram263_run0Rows.map Grid.ofRows
private theorem box27686_14_gram263_run0_eq : (box27686_14_gram261_right.bind (run row27686Orientation.signs 32 0xb39891749783817387a18741817387a1874198408173807387a1809187419173817387a1874184939783817387a1847198109174978384738173807387a180919810917497838173807387a19840849384738173807387a1984084938173807387a1984084938473817380739853954387a19541403185738173914387a153714371437587a375a154a1a471a371)) = box27686_14_gram263_run0 := by decide +kernel

private def box27686_14_gram263_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram263_run0.bind (run row27686Orientation.signs 32 0xb39891749783817387a18741817387a1874198408173807387a1809187419173817387a1874184939783817387a1847198109174978384738173807387a180919810917497838173807387a19840))).map Grid.toRows)
private def box27686_14_gram263_run32 : Option (Grid 12) := box27686_14_gram263_run32Rows.map Grid.ofRows
private theorem box27686_14_gram263_run32_eq : (box27686_14_gram263_run0.bind (run row27686Orientation.signs 32 0xb39891749783817387a18741817387a1874198408173807387a1809187419173817387a1874184939783817387a1847198109174978384738173807387a180919810917497838173807387a19840)) = box27686_14_gram263_run32 := by decide +kernel

private def box27686_14_gram263_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram263_run32.bind (run row27686Orientation.signs 7 0xb39891749783817387a187418173))).map Grid.toRows)
private def box27686_14_gram263_run64 : Option (Grid 12) := box27686_14_gram263_run64Rows.map Grid.ofRows
private theorem box27686_14_gram263_run64_eq : (box27686_14_gram263_run32.bind (run row27686Orientation.signs 7 0xb39891749783817387a187418173)) = box27686_14_gram263_run64 := by decide +kernel

private theorem box27686_14_gram263_run : box27686_14_gram261_right.bind (run row27686Orientation.signs 71 0xb39891749783817387a18741817387a1874198408173807387a1809187419173817387a1874184939783817387a1847198109174978384738173807387a180919810917497838173807387a19840849384738173807387a1984084938173807387a1984084938473817380739853954387a19541403185738173914387a153714371437587a375a154a1a471a371) = box27686_14_gram263_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0xb39891749783817387a18741817387a1874198408173807387a1809187419173817387a1874184939783817387a1847198109174978384738173807387a180919810917497838173807387a19840849384738173807387a1984084938173807387a1984084938473817380739853954387a19541403185738173914387a153714371437587a375a154a1a471a371 box27686_14_gram263_run0_eq (run_from_eq row27686Orientation.signs 32 7 0xb39891749783817387a18741817387a1874198408173807387a1809187419173817387a1874184939783817387a1847198109174978384738173807387a180919810917497838173807387a19840 box27686_14_gram263_run32_eq (box27686_14_gram263_run64_eq))

private def box27686_14_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram263_run64 0 0 3 7 (3140040204500) false).map Grid.toRows)
private def box27686_14_gram263_left : Option (Grid 12) := box27686_14_gram263_leftRows.map Grid.ofRows
private theorem box27686_14_gram263_left_eq : splitChild? row27686Orientation.signs box27686_14_gram263_run64 0 0 3 7 (3140040204500) false = box27686_14_gram263_left := by decide +kernel

private def box27686_14_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram263_run64 0 0 3 7 (3140040204500) true).map Grid.toRows)
private def box27686_14_gram263_right : Option (Grid 12) := box27686_14_gram263_rightRows.map Grid.ofRows
private theorem box27686_14_gram263_right_eq : splitChild? row27686Orientation.signs box27686_14_gram263_run64 0 0 3 7 (3140040204500) true = box27686_14_gram263_right := by decide +kernel

private def box27686_14_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram263_left.bind (run row27686Orientation.signs 28 0x52b6b573b2735273b75375a1b781537187413210b398b198b794719491749783987391738173217387a1973132709174b1939783817387a1))).map Grid.toRows)
private def box27686_14_gram264_run0 : Option (Grid 12) := box27686_14_gram264_run0Rows.map Grid.ofRows
private theorem box27686_14_gram264_run0_eq : (box27686_14_gram263_left.bind (run row27686Orientation.signs 28 0x52b6b573b2735273b75375a1b781537187413210b398b198b794719491749783987391738173217387a1973132709174b1939783817387a1)) = box27686_14_gram264_run0 := by decide +kernel

private theorem box27686_14_gram264_run : box27686_14_gram263_left.bind (run row27686Orientation.signs 28 0x52b6b573b2735273b75375a1b781537187413210b398b198b794719491749783987391738173217387a1973132709174b1939783817387a1) = box27686_14_gram264_run0 :=
  box27686_14_gram264_run0_eq

def box27686_14_gram264 : Tree 12 := .close 28 0x52b6b573b2735273b75375a1b781537187413210b398b198b794719491749783987391738173217387a1973132709174b1939783817387a1
private theorem box27686_14_gram264_checked : box27686_14_gram264.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram263_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram264_run (by decide +kernel)

private def box27686_14_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram263_right.bind (run row27686Orientation.signs 32 0xb2535372b562b53275a153713270b39852b6b2657194978370839873b573b27352739173b75387a175a18091b781537187419731849032709810b398b198b794719470949174b19397839083987391738173807387a18091874197317031))).map Grid.toRows)
private def box27686_14_gram265_run0 : Option (Grid 12) := box27686_14_gram265_run0Rows.map Grid.ofRows
private theorem box27686_14_gram265_run0_eq : (box27686_14_gram263_right.bind (run row27686Orientation.signs 32 0xb2535372b562b53275a153713270b39852b6b2657194978370839873b573b27352739173b75387a175a18091b781537187419731849032709810b398b198b794719470949174b19397839083987391738173807387a18091874197317031)) = box27686_14_gram265_run0 := by decide +kernel

private def box27686_14_gram265_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram265_run0.bind (run row27686Orientation.signs 15 0xb2535372b562b53275a153713270b39852b6b2657194978370839873b573))).map Grid.toRows)
private def box27686_14_gram265_run32 : Option (Grid 12) := box27686_14_gram265_run32Rows.map Grid.ofRows
private theorem box27686_14_gram265_run32_eq : (box27686_14_gram265_run0.bind (run row27686Orientation.signs 15 0xb2535372b562b53275a153713270b39852b6b2657194978370839873b573)) = box27686_14_gram265_run32 := by decide +kernel

private theorem box27686_14_gram265_run : box27686_14_gram263_right.bind (run row27686Orientation.signs 47 0xb2535372b562b53275a153713270b39852b6b2657194978370839873b573b27352739173b75387a175a18091b781537187419731849032709810b398b198b794719470949174b19397839083987391738173807387a18091874197317031) = box27686_14_gram265_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0xb2535372b562b53275a153713270b39852b6b2657194978370839873b573b27352739173b75387a175a18091b781537187419731849032709810b398b198b794719470949174b19397839083987391738173807387a18091874197317031 box27686_14_gram265_run0_eq (box27686_14_gram265_run32_eq)

def box27686_14_gram265 : Tree 12 := .close 47 0xb2535372b562b53275a153713270b39852b6b2657194978370839873b573b27352739173b75387a175a18091b781537187419731849032709810b398b198b794719470949174b19397839083987391738173807387a18091874197317031
private theorem box27686_14_gram265_checked : box27686_14_gram265.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram263_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram265_run (by decide +kernel)

def box27686_14_gram263 : Tree 12 := .split 71 0xb39891749783817387a18741817387a1874198408173807387a1809187419173817387a1874184939783817387a1847198109174978384738173807387a180919810917497838173807387a19840849384738173807387a1984084938173807387a1984084938473817380739853954387a19541403185738173914387a153714371437587a375a154a1a471a371 3 7 (3140040204500) box27686_14_gram264 box27686_14_gram265
private theorem box27686_14_gram263_checked : box27686_14_gram263.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram261_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram263_run box27686_14_gram263_left_eq box27686_14_gram263_right_eq box27686_14_gram264_checked box27686_14_gram265_checked

def box27686_14_gram261 : Tree 12 := .split 3 0x87a3a3717031 1 10 (90676120585678) box27686_14_gram262 box27686_14_gram263
private theorem box27686_14_gram261_checked : box27686_14_gram261.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram255_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram261_run box27686_14_gram261_left_eq box27686_14_gram261_right_eq box27686_14_gram262_checked box27686_14_gram263_checked

def box27686_14_gram255 : Tree 12 := .split 0 0x0 1 7 (-90676120585679) box27686_14_gram256 box27686_14_gram261
private theorem box27686_14_gram255_checked : box27686_14_gram255.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram245_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram255_run box27686_14_gram255_left_eq box27686_14_gram255_right_eq box27686_14_gram256_checked box27686_14_gram261_checked

def box27686_14_gram245 : Tree 12 := .split 1 0x75a1 3 7 (-8825760515265) box27686_14_gram246 box27686_14_gram255
private theorem box27686_14_gram245_checked : box27686_14_gram245.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram231_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram245_run box27686_14_gram245_left_eq box27686_14_gram245_right_eq box27686_14_gram246_checked box27686_14_gram255_checked

def box27686_14_gram231 : Tree 12 := .split 0 0x0 1 10 (67499614214712) box27686_14_gram232 box27686_14_gram245
theorem box27686_14_gram231_checked : box27686_14_gram231.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram230_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram231_run box27686_14_gram231_left_eq box27686_14_gram231_right_eq box27686_14_gram232_checked box27686_14_gram245_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
