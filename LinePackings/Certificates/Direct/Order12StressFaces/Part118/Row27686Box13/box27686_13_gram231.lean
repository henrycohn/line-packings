module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

/-! # Gram checks for row 27686 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_13_gram231_run : box27686_13_gram230_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram230_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram230_left

private def box27686_13_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram230_left 0 0 1 10 (67047317874557) false).map Grid.toRows)
private def box27686_13_gram231_left : Option (Grid 12) := box27686_13_gram231_leftRows.map Grid.ofRows
private theorem box27686_13_gram231_left_eq : splitChild? row27686Orientation.signs box27686_13_gram230_left 0 0 1 10 (67047317874557) false = box27686_13_gram231_left := by decide +kernel

private def box27686_13_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram230_left 0 0 1 10 (67047317874557) true).map Grid.toRows)
private def box27686_13_gram231_right : Option (Grid 12) := box27686_13_gram231_rightRows.map Grid.ofRows
private theorem box27686_13_gram231_right_eq : splitChild? row27686Orientation.signs box27686_13_gram230_left 0 0 1 10 (67047317874557) true = box27686_13_gram231_right := by decide +kernel

private theorem box27686_13_gram232_run : box27686_13_gram231_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram231_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram231_left

private def box27686_13_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram231_left 0 0 3 7 (-9263717389197) false).map Grid.toRows)
private def box27686_13_gram232_left : Option (Grid 12) := box27686_13_gram232_leftRows.map Grid.ofRows
private theorem box27686_13_gram232_left_eq : splitChild? row27686Orientation.signs box27686_13_gram231_left 0 0 3 7 (-9263717389197) false = box27686_13_gram232_left := by decide +kernel

private def box27686_13_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram231_left 0 0 3 7 (-9263717389197) true).map Grid.toRows)
private def box27686_13_gram232_right : Option (Grid 12) := box27686_13_gram232_rightRows.map Grid.ofRows
private theorem box27686_13_gram232_right_eq : splitChild? row27686Orientation.signs box27686_13_gram231_left 0 0 3 7 (-9263717389197) true = box27686_13_gram232_right := by decide +kernel

private theorem box27686_13_gram233_run : box27686_13_gram232_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram232_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram232_left

private def box27686_13_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram232_left 0 0 1 7 (-90268420643306) false).map Grid.toRows)
private def box27686_13_gram233_left : Option (Grid 12) := box27686_13_gram233_leftRows.map Grid.ofRows
private theorem box27686_13_gram233_left_eq : splitChild? row27686Orientation.signs box27686_13_gram232_left 0 0 1 7 (-90268420643306) false = box27686_13_gram233_left := by decide +kernel

private def box27686_13_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram232_left 0 0 1 7 (-90268420643306) true).map Grid.toRows)
private def box27686_13_gram233_right : Option (Grid 12) := box27686_13_gram233_rightRows.map Grid.ofRows
private theorem box27686_13_gram233_right_eq : splitChild? row27686Orientation.signs box27686_13_gram232_left 0 0 1 7 (-90268420643306) true = box27686_13_gram233_right := by decide +kernel

private def box27686_13_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram233_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_13_gram234_run0 : Option (Grid 12) := box27686_13_gram234_run0Rows.map Grid.ofRows
private theorem box27686_13_gram234_run0_eq : (box27686_13_gram233_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_13_gram234_run0 := by decide +kernel

private theorem box27686_13_gram234_run : box27686_13_gram233_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_13_gram234_run0 :=
  box27686_13_gram234_run0_eq

private def box27686_13_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram234_run0 0 0 1 10 (43826215105809) false).map Grid.toRows)
private def box27686_13_gram234_left : Option (Grid 12) := box27686_13_gram234_leftRows.map Grid.ofRows
private theorem box27686_13_gram234_left_eq : splitChild? row27686Orientation.signs box27686_13_gram234_run0 0 0 1 10 (43826215105809) false = box27686_13_gram234_left := by decide +kernel

private def box27686_13_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram234_run0 0 0 1 10 (43826215105809) true).map Grid.toRows)
private def box27686_13_gram234_right : Option (Grid 12) := box27686_13_gram234_rightRows.map Grid.ofRows
private theorem box27686_13_gram234_right_eq : splitChild? row27686Orientation.signs box27686_13_gram234_run0 0 0 1 10 (43826215105809) true = box27686_13_gram234_right := by decide +kernel

private def box27686_13_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram234_left.bind (run row27686Orientation.signs 14 0x874184909840807387a184a1983084a78173807387a187a3a471a371))).map Grid.toRows)
private def box27686_13_gram235_run0 : Option (Grid 12) := box27686_13_gram235_run0Rows.map Grid.ofRows
private theorem box27686_13_gram235_run0_eq : (box27686_13_gram234_left.bind (run row27686Orientation.signs 14 0x874184909840807387a184a1983084a78173807387a187a3a471a371)) = box27686_13_gram235_run0 := by decide +kernel

private theorem box27686_13_gram235_run : box27686_13_gram234_left.bind (run row27686Orientation.signs 14 0x874184909840807387a184a1983084a78173807387a187a3a471a371) = box27686_13_gram235_run0 :=
  box27686_13_gram235_run0_eq

def box27686_13_gram235 : Tree 12 := .close 14 0x874184909840807387a184a1983084a78173807387a187a3a471a371
private theorem box27686_13_gram235_checked : box27686_13_gram235.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram234_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram235_run (by decide +kernel)

private def box27686_13_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram234_right.bind (run row27686Orientation.signs 13 0x8174849398108073914387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_13_gram236_run0 : Option (Grid 12) := box27686_13_gram236_run0Rows.map Grid.ofRows
private theorem box27686_13_gram236_run0_eq : (box27686_13_gram234_right.bind (run row27686Orientation.signs 13 0x8174849398108073914387a14371437587a375a154a1a471a371)) = box27686_13_gram236_run0 := by decide +kernel

private theorem box27686_13_gram236_run : box27686_13_gram234_right.bind (run row27686Orientation.signs 13 0x8174849398108073914387a14371437587a375a154a1a471a371) = box27686_13_gram236_run0 :=
  box27686_13_gram236_run0_eq

def box27686_13_gram236 : Tree 12 := .close 13 0x8174849398108073914387a14371437587a375a154a1a471a371
private theorem box27686_13_gram236_checked : box27686_13_gram236.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram234_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram236_run (by decide +kernel)

def box27686_13_gram234 : Tree 12 := .split 1 0x7031 1 10 (43826215105809) box27686_13_gram235 box27686_13_gram236
private theorem box27686_13_gram234_checked : box27686_13_gram234.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram233_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram234_run box27686_13_gram234_left_eq box27686_13_gram234_right_eq box27686_13_gram235_checked box27686_13_gram236_checked

private def box27686_13_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram233_right.bind (run row27686Orientation.signs 20 0x8174849387a143719840983081738073703287a14381847184a7817387a1327087a3a471a3717031))).map Grid.toRows)
private def box27686_13_gram237_run0 : Option (Grid 12) := box27686_13_gram237_run0Rows.map Grid.ofRows
private theorem box27686_13_gram237_run0_eq : (box27686_13_gram233_right.bind (run row27686Orientation.signs 20 0x8174849387a143719840983081738073703287a14381847184a7817387a1327087a3a471a3717031)) = box27686_13_gram237_run0 := by decide +kernel

private theorem box27686_13_gram237_run : box27686_13_gram233_right.bind (run row27686Orientation.signs 20 0x8174849387a143719840983081738073703287a14381847184a7817387a1327087a3a471a3717031) = box27686_13_gram237_run0 :=
  box27686_13_gram237_run0_eq

def box27686_13_gram237 : Tree 12 := .close 20 0x8174849387a143719840983081738073703287a14381847184a7817387a1327087a3a471a3717031
private theorem box27686_13_gram237_checked : box27686_13_gram237.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram233_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram237_run (by decide +kernel)

def box27686_13_gram233 : Tree 12 := .split 0 0x0 1 7 (-90268420643306) box27686_13_gram234 box27686_13_gram237
private theorem box27686_13_gram233_checked : box27686_13_gram233.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram232_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram233_run box27686_13_gram233_left_eq box27686_13_gram233_right_eq box27686_13_gram234_checked box27686_13_gram237_checked

private theorem box27686_13_gram238_run : box27686_13_gram232_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram232_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram232_right

private def box27686_13_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram232_right 0 0 1 7 (-90268420643306) false).map Grid.toRows)
private def box27686_13_gram238_left : Option (Grid 12) := box27686_13_gram238_leftRows.map Grid.ofRows
private theorem box27686_13_gram238_left_eq : splitChild? row27686Orientation.signs box27686_13_gram232_right 0 0 1 7 (-90268420643306) false = box27686_13_gram238_left := by decide +kernel

private def box27686_13_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram232_right 0 0 1 7 (-90268420643306) true).map Grid.toRows)
private def box27686_13_gram238_right : Option (Grid 12) := box27686_13_gram238_rightRows.map Grid.ofRows
private theorem box27686_13_gram238_right_eq : splitChild? row27686Orientation.signs box27686_13_gram232_right 0 0 1 7 (-90268420643306) true = box27686_13_gram238_right := by decide +kernel

private def box27686_13_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram238_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_13_gram239_run0 : Option (Grid 12) := box27686_13_gram239_run0Rows.map Grid.ofRows
private theorem box27686_13_gram239_run0_eq : (box27686_13_gram238_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_13_gram239_run0 := by decide +kernel

private theorem box27686_13_gram239_run : box27686_13_gram238_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_13_gram239_run0 :=
  box27686_13_gram239_run0_eq

private def box27686_13_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram239_run0 0 0 1 10 (43826215105809) false).map Grid.toRows)
private def box27686_13_gram239_left : Option (Grid 12) := box27686_13_gram239_leftRows.map Grid.ofRows
private theorem box27686_13_gram239_left_eq : splitChild? row27686Orientation.signs box27686_13_gram239_run0 0 0 1 10 (43826215105809) false = box27686_13_gram239_left := by decide +kernel

private def box27686_13_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram239_run0 0 0 1 10 (43826215105809) true).map Grid.toRows)
private def box27686_13_gram239_right : Option (Grid 12) := box27686_13_gram239_rightRows.map Grid.ofRows
private theorem box27686_13_gram239_right_eq : splitChild? row27686Orientation.signs box27686_13_gram239_run0 0 0 1 10 (43826215105809) true = box27686_13_gram239_right := by decide +kernel

private def box27686_13_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram239_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_13_gram240_run0 : Option (Grid 12) := box27686_13_gram240_run0Rows.map Grid.ofRows
private theorem box27686_13_gram240_run0_eq : (box27686_13_gram239_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_13_gram240_run0 := by decide +kernel

private theorem box27686_13_gram240_run : box27686_13_gram239_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_13_gram240_run0 :=
  box27686_13_gram240_run0_eq

private def box27686_13_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram240_run0 0 0 3 7 (2716152159483) false).map Grid.toRows)
private def box27686_13_gram240_left : Option (Grid 12) := box27686_13_gram240_leftRows.map Grid.ofRows
private theorem box27686_13_gram240_left_eq : splitChild? row27686Orientation.signs box27686_13_gram240_run0 0 0 3 7 (2716152159483) false = box27686_13_gram240_left := by decide +kernel

private def box27686_13_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram240_run0 0 0 3 7 (2716152159483) true).map Grid.toRows)
private def box27686_13_gram240_right : Option (Grid 12) := box27686_13_gram240_rightRows.map Grid.ofRows
private theorem box27686_13_gram240_right_eq : splitChild? row27686Orientation.signs box27686_13_gram240_run0 0 0 3 7 (2716152159483) true = box27686_13_gram240_right := by decide +kernel

private def box27686_13_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram240_left.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_13_gram241_run0 : Option (Grid 12) := box27686_13_gram241_run0Rows.map Grid.ofRows
private theorem box27686_13_gram241_run0_eq : (box27686_13_gram240_left.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031)) = box27686_13_gram241_run0 := by decide +kernel

private theorem box27686_13_gram241_run : box27686_13_gram240_left.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031) = box27686_13_gram241_run0 :=
  box27686_13_gram241_run0_eq

def box27686_13_gram241 : Tree 12 := .close 10 0x874184909840983084a7807387a187a3a3717031
private theorem box27686_13_gram241_checked : box27686_13_gram241.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram240_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram241_run (by decide +kernel)

private def box27686_13_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram240_right.bind (run row27686Orientation.signs 9 0x874184909840983084a7807387a187a3a371))).map Grid.toRows)
private def box27686_13_gram242_run0 : Option (Grid 12) := box27686_13_gram242_run0Rows.map Grid.ofRows
private theorem box27686_13_gram242_run0_eq : (box27686_13_gram240_right.bind (run row27686Orientation.signs 9 0x874184909840983084a7807387a187a3a371)) = box27686_13_gram242_run0 := by decide +kernel

private theorem box27686_13_gram242_run : box27686_13_gram240_right.bind (run row27686Orientation.signs 9 0x874184909840983084a7807387a187a3a371) = box27686_13_gram242_run0 :=
  box27686_13_gram242_run0_eq

def box27686_13_gram242 : Tree 12 := .close 9 0x874184909840983084a7807387a187a3a371
private theorem box27686_13_gram242_checked : box27686_13_gram242.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram240_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram242_run (by decide +kernel)

def box27686_13_gram240 : Tree 12 := .split 1 0xa471 3 7 (2716152159483) box27686_13_gram241 box27686_13_gram242
private theorem box27686_13_gram240_checked : box27686_13_gram240.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram239_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram240_run box27686_13_gram240_left_eq box27686_13_gram240_right_eq box27686_13_gram241_checked box27686_13_gram242_checked

private def box27686_13_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram239_right.bind (run row27686Orientation.signs 14 0x87418490984084a78493807387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_13_gram243_run0 : Option (Grid 12) := box27686_13_gram243_run0Rows.map Grid.ofRows
private theorem box27686_13_gram243_run0_eq : (box27686_13_gram239_right.bind (run row27686Orientation.signs 14 0x87418490984084a78493807387a14371437587a375a154a1a471a371)) = box27686_13_gram243_run0 := by decide +kernel

private theorem box27686_13_gram243_run : box27686_13_gram239_right.bind (run row27686Orientation.signs 14 0x87418490984084a78493807387a14371437587a375a154a1a471a371) = box27686_13_gram243_run0 :=
  box27686_13_gram243_run0_eq

def box27686_13_gram243 : Tree 12 := .close 14 0x87418490984084a78493807387a14371437587a375a154a1a471a371
private theorem box27686_13_gram243_checked : box27686_13_gram243.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram239_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram243_run (by decide +kernel)

def box27686_13_gram239 : Tree 12 := .split 2 0x84717031 1 10 (43826215105809) box27686_13_gram240 box27686_13_gram243
private theorem box27686_13_gram239_checked : box27686_13_gram239.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram238_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram239_run box27686_13_gram239_left_eq box27686_13_gram239_right_eq box27686_13_gram240_checked box27686_13_gram243_checked

private def box27686_13_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram238_right.bind (run row27686Orientation.signs 25 0x7193978387a173919781819091809810809491749783807387a184719840983084a78173807387a187a3a4718471a3717031))).map Grid.toRows)
private def box27686_13_gram244_run0 : Option (Grid 12) := box27686_13_gram244_run0Rows.map Grid.ofRows
private theorem box27686_13_gram244_run0_eq : (box27686_13_gram238_right.bind (run row27686Orientation.signs 25 0x7193978387a173919781819091809810809491749783807387a184719840983084a78173807387a187a3a4718471a3717031)) = box27686_13_gram244_run0 := by decide +kernel

private theorem box27686_13_gram244_run : box27686_13_gram238_right.bind (run row27686Orientation.signs 25 0x7193978387a173919781819091809810809491749783807387a184719840983084a78173807387a187a3a4718471a3717031) = box27686_13_gram244_run0 :=
  box27686_13_gram244_run0_eq

def box27686_13_gram244 : Tree 12 := .close 25 0x7193978387a173919781819091809810809491749783807387a184719840983084a78173807387a187a3a4718471a3717031
private theorem box27686_13_gram244_checked : box27686_13_gram244.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram238_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram244_run (by decide +kernel)

def box27686_13_gram238 : Tree 12 := .split 0 0x0 1 7 (-90268420643306) box27686_13_gram239 box27686_13_gram244
private theorem box27686_13_gram238_checked : box27686_13_gram238.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram232_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram238_run box27686_13_gram238_left_eq box27686_13_gram238_right_eq box27686_13_gram239_checked box27686_13_gram244_checked

def box27686_13_gram232 : Tree 12 := .split 0 0x0 3 7 (-9263717389197) box27686_13_gram233 box27686_13_gram238
private theorem box27686_13_gram232_checked : box27686_13_gram232.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram231_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram232_run box27686_13_gram232_left_eq box27686_13_gram232_right_eq box27686_13_gram233_checked box27686_13_gram238_checked

private def box27686_13_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram231_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_13_gram245_run0 : Option (Grid 12) := box27686_13_gram245_run0Rows.map Grid.ofRows
private theorem box27686_13_gram245_run0_eq : (box27686_13_gram231_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_13_gram245_run0 := by decide +kernel

private theorem box27686_13_gram245_run : box27686_13_gram231_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_13_gram245_run0 :=
  box27686_13_gram245_run0_eq

private def box27686_13_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram245_run0 0 0 3 7 (-9263717389197) false).map Grid.toRows)
private def box27686_13_gram245_left : Option (Grid 12) := box27686_13_gram245_leftRows.map Grid.ofRows
private theorem box27686_13_gram245_left_eq : splitChild? row27686Orientation.signs box27686_13_gram245_run0 0 0 3 7 (-9263717389197) false = box27686_13_gram245_left := by decide +kernel

private def box27686_13_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram245_run0 0 0 3 7 (-9263717389197) true).map Grid.toRows)
private def box27686_13_gram245_right : Option (Grid 12) := box27686_13_gram245_rightRows.map Grid.ofRows
private theorem box27686_13_gram245_right_eq : splitChild? row27686Orientation.signs box27686_13_gram245_run0 0 0 3 7 (-9263717389197) true = box27686_13_gram245_right := by decide +kernel

private theorem box27686_13_gram246_run : box27686_13_gram245_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram245_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram245_left

private def box27686_13_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram245_left 0 0 1 7 (-90268420643306) false).map Grid.toRows)
private def box27686_13_gram246_left : Option (Grid 12) := box27686_13_gram246_leftRows.map Grid.ofRows
private theorem box27686_13_gram246_left_eq : splitChild? row27686Orientation.signs box27686_13_gram245_left 0 0 1 7 (-90268420643306) false = box27686_13_gram246_left := by decide +kernel

private def box27686_13_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram245_left 0 0 1 7 (-90268420643306) true).map Grid.toRows)
private def box27686_13_gram246_right : Option (Grid 12) := box27686_13_gram246_rightRows.map Grid.ofRows
private theorem box27686_13_gram246_right_eq : splitChild? row27686Orientation.signs box27686_13_gram245_left 0 0 1 7 (-90268420643306) true = box27686_13_gram246_right := by decide +kernel

private def box27686_13_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram246_left.bind (run row27686Orientation.signs 8 0x91434371437587a375a15471a3717031))).map Grid.toRows)
private def box27686_13_gram247_run0 : Option (Grid 12) := box27686_13_gram247_run0Rows.map Grid.ofRows
private theorem box27686_13_gram247_run0_eq : (box27686_13_gram246_left.bind (run row27686Orientation.signs 8 0x91434371437587a375a15471a3717031)) = box27686_13_gram247_run0 := by decide +kernel

private theorem box27686_13_gram247_run : box27686_13_gram246_left.bind (run row27686Orientation.signs 8 0x91434371437587a375a15471a3717031) = box27686_13_gram247_run0 :=
  box27686_13_gram247_run0_eq

private def box27686_13_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram247_run0 0 0 1 10 (90268420643304) false).map Grid.toRows)
private def box27686_13_gram247_left : Option (Grid 12) := box27686_13_gram247_leftRows.map Grid.ofRows
private theorem box27686_13_gram247_left_eq : splitChild? row27686Orientation.signs box27686_13_gram247_run0 0 0 1 10 (90268420643304) false = box27686_13_gram247_left := by decide +kernel

private def box27686_13_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram247_run0 0 0 1 10 (90268420643304) true).map Grid.toRows)
private def box27686_13_gram247_right : Option (Grid 12) := box27686_13_gram247_rightRows.map Grid.ofRows
private theorem box27686_13_gram247_right_eq : splitChild? row27686Orientation.signs box27686_13_gram247_run0 0 0 1 10 (90268420643304) true = box27686_13_gram247_right := by decide +kernel

private def box27686_13_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram247_left.bind (run row27686Orientation.signs 5 0x817484939810807387a1))).map Grid.toRows)
private def box27686_13_gram248_run0 : Option (Grid 12) := box27686_13_gram248_run0Rows.map Grid.ofRows
private theorem box27686_13_gram248_run0_eq : (box27686_13_gram247_left.bind (run row27686Orientation.signs 5 0x817484939810807387a1)) = box27686_13_gram248_run0 := by decide +kernel

private theorem box27686_13_gram248_run : box27686_13_gram247_left.bind (run row27686Orientation.signs 5 0x817484939810807387a1) = box27686_13_gram248_run0 :=
  box27686_13_gram248_run0_eq

def box27686_13_gram248 : Tree 12 := .close 5 0x817484939810807387a1
private theorem box27686_13_gram248_checked : box27686_13_gram248.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram247_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram248_run (by decide +kernel)

private def box27686_13_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram247_right.bind (run row27686Orientation.signs 21 0x81a4817487a184a1a4818174849387a19840981084938173807387a184718473817387a187a3a471a371))).map Grid.toRows)
private def box27686_13_gram249_run0 : Option (Grid 12) := box27686_13_gram249_run0Rows.map Grid.ofRows
private theorem box27686_13_gram249_run0_eq : (box27686_13_gram247_right.bind (run row27686Orientation.signs 21 0x81a4817487a184a1a4818174849387a19840981084938173807387a184718473817387a187a3a471a371)) = box27686_13_gram249_run0 := by decide +kernel

private theorem box27686_13_gram249_run : box27686_13_gram247_right.bind (run row27686Orientation.signs 21 0x81a4817487a184a1a4818174849387a19840981084938173807387a184718473817387a187a3a471a371) = box27686_13_gram249_run0 :=
  box27686_13_gram249_run0_eq

def box27686_13_gram249 : Tree 12 := .close 21 0x81a4817487a184a1a4818174849387a19840981084938173807387a184718473817387a187a3a471a371
private theorem box27686_13_gram249_checked : box27686_13_gram249.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram247_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram249_run (by decide +kernel)

def box27686_13_gram247 : Tree 12 := .split 8 0x91434371437587a375a15471a3717031 1 10 (90268420643304) box27686_13_gram248 box27686_13_gram249
private theorem box27686_13_gram247_checked : box27686_13_gram247.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram246_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram247_run box27686_13_gram247_left_eq box27686_13_gram247_right_eq box27686_13_gram248_checked box27686_13_gram249_checked

private def box27686_13_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram246_right.bind (run row27686Orientation.signs 14 0x97419140403191434371437554715371327087a375a375a1a3717031))).map Grid.toRows)
private def box27686_13_gram250_run0 : Option (Grid 12) := box27686_13_gram250_run0Rows.map Grid.ofRows
private theorem box27686_13_gram250_run0_eq : (box27686_13_gram246_right.bind (run row27686Orientation.signs 14 0x97419140403191434371437554715371327087a375a375a1a3717031)) = box27686_13_gram250_run0 := by decide +kernel

private theorem box27686_13_gram250_run : box27686_13_gram246_right.bind (run row27686Orientation.signs 14 0x97419140403191434371437554715371327087a375a375a1a3717031) = box27686_13_gram250_run0 :=
  box27686_13_gram250_run0_eq

private def box27686_13_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram250_run0 0 0 1 10 (90268420643304) false).map Grid.toRows)
private def box27686_13_gram250_left : Option (Grid 12) := box27686_13_gram250_leftRows.map Grid.ofRows
private theorem box27686_13_gram250_left_eq : splitChild? row27686Orientation.signs box27686_13_gram250_run0 0 0 1 10 (90268420643304) false = box27686_13_gram250_left := by decide +kernel

private def box27686_13_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram250_run0 0 0 1 10 (90268420643304) true).map Grid.toRows)
private def box27686_13_gram250_right : Option (Grid 12) := box27686_13_gram250_rightRows.map Grid.ofRows
private theorem box27686_13_gram250_right_eq : splitChild? row27686Orientation.signs box27686_13_gram250_run0 0 0 1 10 (90268420643304) true = box27686_13_gram250_right := by decide +kernel

private def box27686_13_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram250_left.bind (run row27686Orientation.signs 11 0x87a1874171848174849387a1987184718473817387a1))).map Grid.toRows)
private def box27686_13_gram251_run0 : Option (Grid 12) := box27686_13_gram251_run0Rows.map Grid.ofRows
private theorem box27686_13_gram251_run0_eq : (box27686_13_gram250_left.bind (run row27686Orientation.signs 11 0x87a1874171848174849387a1987184718473817387a1)) = box27686_13_gram251_run0 := by decide +kernel

private theorem box27686_13_gram251_run : box27686_13_gram250_left.bind (run row27686Orientation.signs 11 0x87a1874171848174849387a1987184718473817387a1) = box27686_13_gram251_run0 :=
  box27686_13_gram251_run0_eq

def box27686_13_gram251 : Tree 12 := .close 11 0x87a1874171848174849387a1987184718473817387a1
private theorem box27686_13_gram251_checked : box27686_13_gram251.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram250_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram251_run (by decide +kernel)

private def box27686_13_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram250_right.bind (run row27686Orientation.signs 32 0x817387a1817387a12130321081732173703287a1213032108173217387a1213032108173217387a1213032108173217387a1213032108173217387a121303210817387a121308173217387a175a1))).map Grid.toRows)
private def box27686_13_gram252_run0 : Option (Grid 12) := box27686_13_gram252_run0Rows.map Grid.ofRows
private theorem box27686_13_gram252_run0_eq : (box27686_13_gram250_right.bind (run row27686Orientation.signs 32 0x817387a1817387a12130321081732173703287a1213032108173217387a1213032108173217387a1213032108173217387a1213032108173217387a121303210817387a121308173217387a175a1)) = box27686_13_gram252_run0 := by decide +kernel

private def box27686_13_gram252_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram252_run0.bind (run row27686Orientation.signs 7 0x817387a1817387a1213032108173))).map Grid.toRows)
private def box27686_13_gram252_run32 : Option (Grid 12) := box27686_13_gram252_run32Rows.map Grid.ofRows
private theorem box27686_13_gram252_run32_eq : (box27686_13_gram252_run0.bind (run row27686Orientation.signs 7 0x817387a1817387a1213032108173)) = box27686_13_gram252_run32 := by decide +kernel

private theorem box27686_13_gram252_run : box27686_13_gram250_right.bind (run row27686Orientation.signs 39 0x817387a1817387a12130321081732173703287a1213032108173217387a1213032108173217387a1213032108173217387a1213032108173217387a121303210817387a121308173217387a175a1) = box27686_13_gram252_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x817387a1817387a12130321081732173703287a1213032108173217387a1213032108173217387a1213032108173217387a1213032108173217387a121303210817387a121308173217387a175a1 box27686_13_gram252_run0_eq (box27686_13_gram252_run32_eq)

private def box27686_13_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram252_run32 0 0 3 7 (-21243586937877) false).map Grid.toRows)
private def box27686_13_gram252_left : Option (Grid 12) := box27686_13_gram252_leftRows.map Grid.ofRows
private theorem box27686_13_gram252_left_eq : splitChild? row27686Orientation.signs box27686_13_gram252_run32 0 0 3 7 (-21243586937877) false = box27686_13_gram252_left := by decide +kernel

private def box27686_13_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram252_run32 0 0 3 7 (-21243586937877) true).map Grid.toRows)
private def box27686_13_gram252_right : Option (Grid 12) := box27686_13_gram252_rightRows.map Grid.ofRows
private theorem box27686_13_gram252_right_eq : splitChild? row27686Orientation.signs box27686_13_gram252_run32 0 0 3 7 (-21243586937877) true = box27686_13_gram252_right := by decide +kernel

private def box27686_13_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram252_left.bind (run row27686Orientation.signs 32 0x8691968186216190914086b996b8619760979174978390839873827381738073769296726152605287a180918741862197402130321096b87094917497839283908398738273527381732173807350736152703287a180919741874186219140213032107094917484939783908398738273527381732173615287a1847197418741804191402130321091748493978352738173217387a184715371403198402130321075a384938473817321738073703287a19871a371437197317031))).map Grid.toRows)
private def box27686_13_gram253_run0 : Option (Grid 12) := box27686_13_gram253_run0Rows.map Grid.ofRows
private theorem box27686_13_gram253_run0_eq : (box27686_13_gram252_left.bind (run row27686Orientation.signs 32 0x8691968186216190914086b996b8619760979174978390839873827381738073769296726152605287a180918741862197402130321096b87094917497839283908398738273527381732173807350736152703287a180919741874186219140213032107094917484939783908398738273527381732173615287a1847197418741804191402130321091748493978352738173217387a184715371403198402130321075a384938473817321738073703287a19871a371437197317031)) = box27686_13_gram253_run0 := by decide +kernel

private def box27686_13_gram253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram253_run0.bind (run row27686Orientation.signs 32 0x8691968186216190914086b996b8619760979174978390839873827381738073769296726152605287a180918741862197402130321096b87094917497839283908398738273527381732173807350736152703287a180919741874186219140213032107094917484939783908398738273527381732173615287a18471))).map Grid.toRows)
private def box27686_13_gram253_run32 : Option (Grid 12) := box27686_13_gram253_run32Rows.map Grid.ofRows
private theorem box27686_13_gram253_run32_eq : (box27686_13_gram253_run0.bind (run row27686Orientation.signs 32 0x8691968186216190914086b996b8619760979174978390839873827381738073769296726152605287a180918741862197402130321096b87094917497839283908398738273527381732173807350736152703287a180919741874186219140213032107094917484939783908398738273527381732173615287a18471)) = box27686_13_gram253_run32 := by decide +kernel

private def box27686_13_gram253_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram253_run32.bind (run row27686Orientation.signs 31 0x8691968186216190914086b996b8619760979174978390839873827381738073769296726152605287a180918741862197402130321096b8709491749783))).map Grid.toRows)
private def box27686_13_gram253_run64 : Option (Grid 12) := box27686_13_gram253_run64Rows.map Grid.ofRows
private theorem box27686_13_gram253_run64_eq : (box27686_13_gram253_run32.bind (run row27686Orientation.signs 31 0x8691968186216190914086b996b8619760979174978390839873827381738073769296726152605287a180918741862197402130321096b8709491749783)) = box27686_13_gram253_run64 := by decide +kernel

private theorem box27686_13_gram253_run : box27686_13_gram252_left.bind (run row27686Orientation.signs 95 0x8691968186216190914086b996b8619760979174978390839873827381738073769296726152605287a180918741862197402130321096b87094917497839283908398738273527381732173807350736152703287a180919741874186219140213032107094917484939783908398738273527381732173615287a1847197418741804191402130321091748493978352738173217387a184715371403198402130321075a384938473817321738073703287a19871a371437197317031) = box27686_13_gram253_run64 :=
  run_from_eq row27686Orientation.signs 32 63 0x8691968186216190914086b996b8619760979174978390839873827381738073769296726152605287a180918741862197402130321096b87094917497839283908398738273527381732173807350736152703287a180919741874186219140213032107094917484939783908398738273527381732173615287a1847197418741804191402130321091748493978352738173217387a184715371403198402130321075a384938473817321738073703287a19871a371437197317031 box27686_13_gram253_run0_eq (run_from_eq row27686Orientation.signs 32 31 0x8691968186216190914086b996b8619760979174978390839873827381738073769296726152605287a180918741862197402130321096b87094917497839283908398738273527381732173807350736152703287a180919741874186219140213032107094917484939783908398738273527381732173615287a18471 box27686_13_gram253_run32_eq (box27686_13_gram253_run64_eq))

def box27686_13_gram253 : Tree 12 := .close 95 0x8691968186216190914086b996b8619760979174978390839873827381738073769296726152605287a180918741862197402130321096b87094917497839283908398738273527381732173807350736152703287a180919741874186219140213032107094917484939783908398738273527381732173615287a1847197418741804191402130321091748493978352738173217387a184715371403198402130321075a384938473817321738073703287a19871a371437197317031
private theorem box27686_13_gram253_checked : box27686_13_gram253.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram252_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram253_run (by decide +kernel)

private def box27686_13_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram252_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b753b781b581b398b198b7949174b19397839873857352739173817387a187419731b3989174849397839873817387a187419731917484939783817387a184715371984075a3849384738173807387a19871a3717031))).map Grid.toRows)
private def box27686_13_gram254_run0 : Option (Grid 12) := box27686_13_gram254_run0Rows.map Grid.ofRows
private theorem box27686_13_gram254_run0_eq : (box27686_13_gram252_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b753b781b581b398b198b7949174b19397839873857352739173817387a187419731b3989174849397839873817387a187419731917484939783817387a184715371984075a3849384738173807387a19871a3717031)) = box27686_13_gram254_run0 := by decide +kernel

private def box27686_13_gram254_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram254_run0.bind (run row27686Orientation.signs 14 0x52b6b573b273b753b781b581b398b198b7949174b193978398738573))).map Grid.toRows)
private def box27686_13_gram254_run32 : Option (Grid 12) := box27686_13_gram254_run32Rows.map Grid.ofRows
private theorem box27686_13_gram254_run32_eq : (box27686_13_gram254_run0.bind (run row27686Orientation.signs 14 0x52b6b573b273b753b781b581b398b198b7949174b193978398738573)) = box27686_13_gram254_run32 := by decide +kernel

private theorem box27686_13_gram254_run : box27686_13_gram252_right.bind (run row27686Orientation.signs 46 0x52b6b573b273b753b781b581b398b198b7949174b19397839873857352739173817387a187419731b3989174849397839873817387a187419731917484939783817387a184715371984075a3849384738173807387a19871a3717031) = box27686_13_gram254_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x52b6b573b273b753b781b581b398b198b7949174b19397839873857352739173817387a187419731b3989174849397839873817387a187419731917484939783817387a184715371984075a3849384738173807387a19871a3717031 box27686_13_gram254_run0_eq (box27686_13_gram254_run32_eq)

def box27686_13_gram254 : Tree 12 := .close 46 0x52b6b573b273b753b781b581b398b198b7949174b19397839873857352739173817387a187419731b3989174849397839873817387a187419731917484939783817387a184715371984075a3849384738173807387a19871a3717031
private theorem box27686_13_gram254_checked : box27686_13_gram254.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram252_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram254_run (by decide +kernel)

def box27686_13_gram252 : Tree 12 := .split 39 0x817387a1817387a12130321081732173703287a1213032108173217387a1213032108173217387a1213032108173217387a1213032108173217387a121303210817387a121308173217387a175a1 3 7 (-21243586937877) box27686_13_gram253 box27686_13_gram254
private theorem box27686_13_gram252_checked : box27686_13_gram252.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram250_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram252_run box27686_13_gram252_left_eq box27686_13_gram252_right_eq box27686_13_gram253_checked box27686_13_gram254_checked

def box27686_13_gram250 : Tree 12 := .split 14 0x97419140403191434371437554715371327087a375a375a1a3717031 1 10 (90268420643304) box27686_13_gram251 box27686_13_gram252
private theorem box27686_13_gram250_checked : box27686_13_gram250.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram246_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram250_run box27686_13_gram250_left_eq box27686_13_gram250_right_eq box27686_13_gram251_checked box27686_13_gram252_checked

def box27686_13_gram246 : Tree 12 := .split 0 0x0 1 7 (-90268420643306) box27686_13_gram247 box27686_13_gram250
private theorem box27686_13_gram246_checked : box27686_13_gram246.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram245_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram246_run box27686_13_gram246_left_eq box27686_13_gram246_right_eq box27686_13_gram247_checked box27686_13_gram250_checked

private theorem box27686_13_gram255_run : box27686_13_gram245_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram245_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram245_right

private def box27686_13_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram245_right 0 0 1 7 (-90268420643306) false).map Grid.toRows)
private def box27686_13_gram255_left : Option (Grid 12) := box27686_13_gram255_leftRows.map Grid.ofRows
private theorem box27686_13_gram255_left_eq : splitChild? row27686Orientation.signs box27686_13_gram245_right 0 0 1 7 (-90268420643306) false = box27686_13_gram255_left := by decide +kernel

private def box27686_13_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram245_right 0 0 1 7 (-90268420643306) true).map Grid.toRows)
private def box27686_13_gram255_right : Option (Grid 12) := box27686_13_gram255_rightRows.map Grid.ofRows
private theorem box27686_13_gram255_right_eq : splitChild? row27686Orientation.signs box27686_13_gram245_right 0 0 1 7 (-90268420643306) true = box27686_13_gram255_right := by decide +kernel

private def box27686_13_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram255_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_13_gram256_run0 : Option (Grid 12) := box27686_13_gram256_run0Rows.map Grid.ofRows
private theorem box27686_13_gram256_run0_eq : (box27686_13_gram255_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_13_gram256_run0 := by decide +kernel

private theorem box27686_13_gram256_run : box27686_13_gram255_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_13_gram256_run0 :=
  box27686_13_gram256_run0_eq

private def box27686_13_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram256_run0 0 0 1 10 (90268420643304) false).map Grid.toRows)
private def box27686_13_gram256_left : Option (Grid 12) := box27686_13_gram256_leftRows.map Grid.ofRows
private theorem box27686_13_gram256_left_eq : splitChild? row27686Orientation.signs box27686_13_gram256_run0 0 0 1 10 (90268420643304) false = box27686_13_gram256_left := by decide +kernel

private def box27686_13_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram256_run0 0 0 1 10 (90268420643304) true).map Grid.toRows)
private def box27686_13_gram256_right : Option (Grid 12) := box27686_13_gram256_rightRows.map Grid.ofRows
private theorem box27686_13_gram256_right_eq : splitChild? row27686Orientation.signs box27686_13_gram256_run0 0 0 1 10 (90268420643304) true = box27686_13_gram256_right := by decide +kernel

private def box27686_13_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram256_left.bind (run row27686Orientation.signs 17 0x8174849387a198719741918081738073914387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_13_gram257_run0 : Option (Grid 12) := box27686_13_gram257_run0Rows.map Grid.ofRows
private theorem box27686_13_gram257_run0_eq : (box27686_13_gram256_left.bind (run row27686Orientation.signs 17 0x8174849387a198719741918081738073914387a14371437587a375a154a1a471a371)) = box27686_13_gram257_run0 := by decide +kernel

private theorem box27686_13_gram257_run : box27686_13_gram256_left.bind (run row27686Orientation.signs 17 0x8174849387a198719741918081738073914387a14371437587a375a154a1a471a371) = box27686_13_gram257_run0 :=
  box27686_13_gram257_run0_eq

def box27686_13_gram257 : Tree 12 := .close 17 0x8174849387a198719741918081738073914387a14371437587a375a154a1a471a371
private theorem box27686_13_gram257_checked : box27686_13_gram257.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram256_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram257_run (by decide +kernel)

private def box27686_13_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram256_right.bind (run row27686Orientation.signs 5 0x91434371437554a1a471))).map Grid.toRows)
private def box27686_13_gram258_run0 : Option (Grid 12) := box27686_13_gram258_run0Rows.map Grid.ofRows
private theorem box27686_13_gram258_run0_eq : (box27686_13_gram256_right.bind (run row27686Orientation.signs 5 0x91434371437554a1a471)) = box27686_13_gram258_run0 := by decide +kernel

private theorem box27686_13_gram258_run : box27686_13_gram256_right.bind (run row27686Orientation.signs 5 0x91434371437554a1a471) = box27686_13_gram258_run0 :=
  box27686_13_gram258_run0_eq

private def box27686_13_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram258_run0 0 0 3 7 (2716152159483) false).map Grid.toRows)
private def box27686_13_gram258_left : Option (Grid 12) := box27686_13_gram258_leftRows.map Grid.ofRows
private theorem box27686_13_gram258_left_eq : splitChild? row27686Orientation.signs box27686_13_gram258_run0 0 0 3 7 (2716152159483) false = box27686_13_gram258_left := by decide +kernel

private def box27686_13_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram258_run0 0 0 3 7 (2716152159483) true).map Grid.toRows)
private def box27686_13_gram258_right : Option (Grid 12) := box27686_13_gram258_rightRows.map Grid.ofRows
private theorem box27686_13_gram258_right_eq : splitChild? row27686Orientation.signs box27686_13_gram258_run0 0 0 3 7 (2716152159483) true = box27686_13_gram258_right := by decide +kernel

private def box27686_13_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram258_left.bind (run row27686Orientation.signs 13 0x97319174978387a198108173807387a1974187a39143a3714371))).map Grid.toRows)
private def box27686_13_gram259_run0 : Option (Grid 12) := box27686_13_gram259_run0Rows.map Grid.ofRows
private theorem box27686_13_gram259_run0_eq : (box27686_13_gram258_left.bind (run row27686Orientation.signs 13 0x97319174978387a198108173807387a1974187a39143a3714371)) = box27686_13_gram259_run0 := by decide +kernel

private theorem box27686_13_gram259_run : box27686_13_gram258_left.bind (run row27686Orientation.signs 13 0x97319174978387a198108173807387a1974187a39143a3714371) = box27686_13_gram259_run0 :=
  box27686_13_gram259_run0_eq

def box27686_13_gram259 : Tree 12 := .close 13 0x97319174978387a198108173807387a1974187a39143a3714371
private theorem box27686_13_gram259_checked : box27686_13_gram259.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram258_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram259_run (by decide +kernel)

private def box27686_13_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram258_right.bind (run row27686Orientation.signs 10 0x97319174978387a198108173807387a187a3a371))).map Grid.toRows)
private def box27686_13_gram260_run0 : Option (Grid 12) := box27686_13_gram260_run0Rows.map Grid.ofRows
private theorem box27686_13_gram260_run0_eq : (box27686_13_gram258_right.bind (run row27686Orientation.signs 10 0x97319174978387a198108173807387a187a3a371)) = box27686_13_gram260_run0 := by decide +kernel

private theorem box27686_13_gram260_run : box27686_13_gram258_right.bind (run row27686Orientation.signs 10 0x97319174978387a198108173807387a187a3a371) = box27686_13_gram260_run0 :=
  box27686_13_gram260_run0_eq

def box27686_13_gram260 : Tree 12 := .close 10 0x97319174978387a198108173807387a187a3a371
private theorem box27686_13_gram260_checked : box27686_13_gram260.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram258_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram260_run (by decide +kernel)

def box27686_13_gram258 : Tree 12 := .split 5 0x91434371437554a1a471 3 7 (2716152159483) box27686_13_gram259 box27686_13_gram260
private theorem box27686_13_gram258_checked : box27686_13_gram258.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram256_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram258_run box27686_13_gram258_left_eq box27686_13_gram258_right_eq box27686_13_gram259_checked box27686_13_gram260_checked

def box27686_13_gram256 : Tree 12 := .split 1 0x7031 1 10 (90268420643304) box27686_13_gram257 box27686_13_gram258
private theorem box27686_13_gram256_checked : box27686_13_gram256.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram255_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram256_run box27686_13_gram256_left_eq box27686_13_gram256_right_eq box27686_13_gram257_checked box27686_13_gram258_checked

private def box27686_13_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram255_right.bind (run row27686Orientation.signs 2 0x87a3a371))).map Grid.toRows)
private def box27686_13_gram261_run0 : Option (Grid 12) := box27686_13_gram261_run0Rows.map Grid.ofRows
private theorem box27686_13_gram261_run0_eq : (box27686_13_gram255_right.bind (run row27686Orientation.signs 2 0x87a3a371)) = box27686_13_gram261_run0 := by decide +kernel

private theorem box27686_13_gram261_run : box27686_13_gram255_right.bind (run row27686Orientation.signs 2 0x87a3a371) = box27686_13_gram261_run0 :=
  box27686_13_gram261_run0_eq

private def box27686_13_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram261_run0 0 0 1 10 (90268420643304) false).map Grid.toRows)
private def box27686_13_gram261_left : Option (Grid 12) := box27686_13_gram261_leftRows.map Grid.ofRows
private theorem box27686_13_gram261_left_eq : splitChild? row27686Orientation.signs box27686_13_gram261_run0 0 0 1 10 (90268420643304) false = box27686_13_gram261_left := by decide +kernel

private def box27686_13_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram261_run0 0 0 1 10 (90268420643304) true).map Grid.toRows)
private def box27686_13_gram261_right : Option (Grid 12) := box27686_13_gram261_rightRows.map Grid.ofRows
private theorem box27686_13_gram261_right_eq : splitChild? row27686Orientation.signs box27686_13_gram261_run0 0 0 1 10 (90268420643304) true = box27686_13_gram261_right := by decide +kernel

private def box27686_13_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram261_left.bind (run row27686Orientation.signs 29 0xa981a97197319180809471849174817484939783807387a1847197419180984081738073914387a18471437184a74375817387a175a154a1a471))).map Grid.toRows)
private def box27686_13_gram262_run0 : Option (Grid 12) := box27686_13_gram262_run0Rows.map Grid.ofRows
private theorem box27686_13_gram262_run0_eq : (box27686_13_gram261_left.bind (run row27686Orientation.signs 29 0xa981a97197319180809471849174817484939783807387a1847197419180984081738073914387a18471437184a74375817387a175a154a1a471)) = box27686_13_gram262_run0 := by decide +kernel

private theorem box27686_13_gram262_run : box27686_13_gram261_left.bind (run row27686Orientation.signs 29 0xa981a97197319180809471849174817484939783807387a1847197419180984081738073914387a18471437184a74375817387a175a154a1a471) = box27686_13_gram262_run0 :=
  box27686_13_gram262_run0_eq

def box27686_13_gram262 : Tree 12 := .close 29 0xa981a97197319180809471849174817484939783807387a1847197419180984081738073914387a18471437184a74375817387a175a154a1a471
private theorem box27686_13_gram262_checked : box27686_13_gram262.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram261_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram262_run (by decide +kernel)

private def box27686_13_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram261_right.bind (run row27686Orientation.signs 32 0xb39891749783817387a1874198408173807387a184718741b193b7839083817387a18741b398817387a187419840817380918471874191748493978387a1984098108173807387a184718473817387a1817387a140318173914387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_13_gram263_run0 : Option (Grid 12) := box27686_13_gram263_run0Rows.map Grid.ofRows
private theorem box27686_13_gram263_run0_eq : (box27686_13_gram261_right.bind (run row27686Orientation.signs 32 0xb39891749783817387a1874198408173807387a184718741b193b7839083817387a18741b398817387a187419840817380918471874191748493978387a1984098108173807387a184718473817387a1817387a140318173914387a14371437587a375a154a1a471a371)) = box27686_13_gram263_run0 := by decide +kernel

private def box27686_13_gram263_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram263_run0.bind (run row27686Orientation.signs 21 0xb39891749783817387a1874198408173807387a184718741b193b7839083817387a18741b398817387a1))).map Grid.toRows)
private def box27686_13_gram263_run32 : Option (Grid 12) := box27686_13_gram263_run32Rows.map Grid.ofRows
private theorem box27686_13_gram263_run32_eq : (box27686_13_gram263_run0.bind (run row27686Orientation.signs 21 0xb39891749783817387a1874198408173807387a184718741b193b7839083817387a18741b398817387a1)) = box27686_13_gram263_run32 := by decide +kernel

private theorem box27686_13_gram263_run : box27686_13_gram261_right.bind (run row27686Orientation.signs 53 0xb39891749783817387a1874198408173807387a184718741b193b7839083817387a18741b398817387a187419840817380918471874191748493978387a1984098108173807387a184718473817387a1817387a140318173914387a14371437587a375a154a1a471a371) = box27686_13_gram263_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0xb39891749783817387a1874198408173807387a184718741b193b7839083817387a18741b398817387a187419840817380918471874191748493978387a1984098108173807387a184718473817387a1817387a140318173914387a14371437587a375a154a1a471a371 box27686_13_gram263_run0_eq (box27686_13_gram263_run32_eq)

private def box27686_13_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram263_run32 0 0 3 7 (2716152159483) false).map Grid.toRows)
private def box27686_13_gram263_left : Option (Grid 12) := box27686_13_gram263_leftRows.map Grid.ofRows
private theorem box27686_13_gram263_left_eq : splitChild? row27686Orientation.signs box27686_13_gram263_run32 0 0 3 7 (2716152159483) false = box27686_13_gram263_left := by decide +kernel

private def box27686_13_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram263_run32 0 0 3 7 (2716152159483) true).map Grid.toRows)
private def box27686_13_gram263_right : Option (Grid 12) := box27686_13_gram263_rightRows.map Grid.ofRows
private theorem box27686_13_gram263_right_eq : splitChild? row27686Orientation.signs box27686_13_gram263_run32 0 0 3 7 (2716152159483) true = box27686_13_gram263_right := by decide +kernel

private def box27686_13_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram263_left.bind (run row27686Orientation.signs 30 0x735275a152b671949783b573b27352739173b75387a1b78187413270b398b198b79470949174849397839873b5739173817387a15371437197317031))).map Grid.toRows)
private def box27686_13_gram264_run0 : Option (Grid 12) := box27686_13_gram264_run0Rows.map Grid.ofRows
private theorem box27686_13_gram264_run0_eq : (box27686_13_gram263_left.bind (run row27686Orientation.signs 30 0x735275a152b671949783b573b27352739173b75387a1b78187413270b398b198b79470949174849397839873b5739173817387a15371437197317031)) = box27686_13_gram264_run0 := by decide +kernel

private theorem box27686_13_gram264_run : box27686_13_gram263_left.bind (run row27686Orientation.signs 30 0x735275a152b671949783b573b27352739173b75387a1b78187413270b398b198b79470949174849397839873b5739173817387a15371437197317031) = box27686_13_gram264_run0 :=
  box27686_13_gram264_run0_eq

def box27686_13_gram264 : Tree 12 := .close 30 0x735275a152b671949783b573b27352739173b75387a1b78187413270b398b198b79470949174849397839873b5739173817387a15371437197317031
private theorem box27686_13_gram264_checked : box27686_13_gram264.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram263_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram264_run (by decide +kernel)

private def box27686_13_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram263_right.bind (run row27686Orientation.signs 14 0x52b6b573b2735273b753b78153713270b398b198b794987397317031))).map Grid.toRows)
private def box27686_13_gram265_run0 : Option (Grid 12) := box27686_13_gram265_run0Rows.map Grid.ofRows
private theorem box27686_13_gram265_run0_eq : (box27686_13_gram263_right.bind (run row27686Orientation.signs 14 0x52b6b573b2735273b753b78153713270b398b198b794987397317031)) = box27686_13_gram265_run0 := by decide +kernel

private theorem box27686_13_gram265_run : box27686_13_gram263_right.bind (run row27686Orientation.signs 14 0x52b6b573b2735273b753b78153713270b398b198b794987397317031) = box27686_13_gram265_run0 :=
  box27686_13_gram265_run0_eq

def box27686_13_gram265 : Tree 12 := .close 14 0x52b6b573b2735273b753b78153713270b398b198b794987397317031
private theorem box27686_13_gram265_checked : box27686_13_gram265.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram263_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram265_run (by decide +kernel)

def box27686_13_gram263 : Tree 12 := .split 53 0xb39891749783817387a1874198408173807387a184718741b193b7839083817387a18741b398817387a187419840817380918471874191748493978387a1984098108173807387a184718473817387a1817387a140318173914387a14371437587a375a154a1a471a371 3 7 (2716152159483) box27686_13_gram264 box27686_13_gram265
private theorem box27686_13_gram263_checked : box27686_13_gram263.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram261_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram263_run box27686_13_gram263_left_eq box27686_13_gram263_right_eq box27686_13_gram264_checked box27686_13_gram265_checked

def box27686_13_gram261 : Tree 12 := .split 2 0x87a3a371 1 10 (90268420643304) box27686_13_gram262 box27686_13_gram263
private theorem box27686_13_gram261_checked : box27686_13_gram261.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram255_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram261_run box27686_13_gram261_left_eq box27686_13_gram261_right_eq box27686_13_gram262_checked box27686_13_gram263_checked

def box27686_13_gram255 : Tree 12 := .split 0 0x0 1 7 (-90268420643306) box27686_13_gram256 box27686_13_gram261
private theorem box27686_13_gram255_checked : box27686_13_gram255.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram245_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram255_run box27686_13_gram255_left_eq box27686_13_gram255_right_eq box27686_13_gram256_checked box27686_13_gram261_checked

def box27686_13_gram245 : Tree 12 := .split 1 0x75a1 3 7 (-9263717389197) box27686_13_gram246 box27686_13_gram255
private theorem box27686_13_gram245_checked : box27686_13_gram245.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram231_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram245_run box27686_13_gram245_left_eq box27686_13_gram245_right_eq box27686_13_gram246_checked box27686_13_gram255_checked

def box27686_13_gram231 : Tree 12 := .split 0 0x0 1 10 (67047317874557) box27686_13_gram232 box27686_13_gram245
theorem box27686_13_gram231_checked : box27686_13_gram231.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram230_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram231_run box27686_13_gram231_left_eq box27686_13_gram231_right_eq box27686_13_gram232_checked box27686_13_gram245_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
