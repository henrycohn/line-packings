module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

/-! # Gram checks for row 27686 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_12_gram231_run : box27686_12_gram230_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram230_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram230_left

private def box27686_12_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram230_left 0 0 1 10 (66595385197877) false).map Grid.toRows)
private def box27686_12_gram231_left : Option (Grid 12) := box27686_12_gram231_leftRows.map Grid.ofRows
private theorem box27686_12_gram231_left_eq : splitChild? row27686Orientation.signs box27686_12_gram230_left 0 0 1 10 (66595385197877) false = box27686_12_gram231_left := by decide +kernel

private def box27686_12_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram230_left 0 0 1 10 (66595385197877) true).map Grid.toRows)
private def box27686_12_gram231_right : Option (Grid 12) := box27686_12_gram231_rightRows.map Grid.ofRows
private theorem box27686_12_gram231_right_eq : splitChild? row27686Orientation.signs box27686_12_gram230_left 0 0 1 10 (66595385197877) true = box27686_12_gram231_right := by decide +kernel

private theorem box27686_12_gram232_run : box27686_12_gram231_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram231_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram231_left

private def box27686_12_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram231_left 0 0 3 7 (-9700476232996) false).map Grid.toRows)
private def box27686_12_gram232_left : Option (Grid 12) := box27686_12_gram232_leftRows.map Grid.ofRows
private theorem box27686_12_gram232_left_eq : splitChild? row27686Orientation.signs box27686_12_gram231_left 0 0 3 7 (-9700476232996) false = box27686_12_gram232_left := by decide +kernel

private def box27686_12_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram231_left 0 0 3 7 (-9700476232996) true).map Grid.toRows)
private def box27686_12_gram232_right : Option (Grid 12) := box27686_12_gram232_rightRows.map Grid.ofRows
private theorem box27686_12_gram232_right_eq : splitChild? row27686Orientation.signs box27686_12_gram231_left 0 0 3 7 (-9700476232996) true = box27686_12_gram232_right := by decide +kernel

private theorem box27686_12_gram233_run : box27686_12_gram232_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram232_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram232_left

private def box27686_12_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram232_left 0 0 1 7 (-89861023753828) false).map Grid.toRows)
private def box27686_12_gram233_left : Option (Grid 12) := box27686_12_gram233_leftRows.map Grid.ofRows
private theorem box27686_12_gram233_left_eq : splitChild? row27686Orientation.signs box27686_12_gram232_left 0 0 1 7 (-89861023753828) false = box27686_12_gram233_left := by decide +kernel

private def box27686_12_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram232_left 0 0 1 7 (-89861023753828) true).map Grid.toRows)
private def box27686_12_gram233_right : Option (Grid 12) := box27686_12_gram233_rightRows.map Grid.ofRows
private theorem box27686_12_gram233_right_eq : splitChild? row27686Orientation.signs box27686_12_gram232_left 0 0 1 7 (-89861023753828) true = box27686_12_gram233_right := by decide +kernel

private def box27686_12_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram233_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_12_gram234_run0 : Option (Grid 12) := box27686_12_gram234_run0Rows.map Grid.ofRows
private theorem box27686_12_gram234_run0_eq : (box27686_12_gram233_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_12_gram234_run0 := by decide +kernel

private theorem box27686_12_gram234_run : box27686_12_gram233_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_12_gram234_run0 :=
  box27686_12_gram234_run0_eq

private def box27686_12_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram234_run0 0 0 1 10 (43329746641927) false).map Grid.toRows)
private def box27686_12_gram234_left : Option (Grid 12) := box27686_12_gram234_leftRows.map Grid.ofRows
private theorem box27686_12_gram234_left_eq : splitChild? row27686Orientation.signs box27686_12_gram234_run0 0 0 1 10 (43329746641927) false = box27686_12_gram234_left := by decide +kernel

private def box27686_12_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram234_run0 0 0 1 10 (43329746641927) true).map Grid.toRows)
private def box27686_12_gram234_right : Option (Grid 12) := box27686_12_gram234_rightRows.map Grid.ofRows
private theorem box27686_12_gram234_right_eq : splitChild? row27686Orientation.signs box27686_12_gram234_run0 0 0 1 10 (43329746641927) true = box27686_12_gram234_right := by decide +kernel

private def box27686_12_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram234_left.bind (run row27686Orientation.signs 13 0x87418490984084938173983084a7807387a143a787a3a471a371))).map Grid.toRows)
private def box27686_12_gram235_run0 : Option (Grid 12) := box27686_12_gram235_run0Rows.map Grid.ofRows
private theorem box27686_12_gram235_run0_eq : (box27686_12_gram234_left.bind (run row27686Orientation.signs 13 0x87418490984084938173983084a7807387a143a787a3a471a371)) = box27686_12_gram235_run0 := by decide +kernel

private theorem box27686_12_gram235_run : box27686_12_gram234_left.bind (run row27686Orientation.signs 13 0x87418490984084938173983084a7807387a143a787a3a471a371) = box27686_12_gram235_run0 :=
  box27686_12_gram235_run0_eq

def box27686_12_gram235 : Tree 12 := .close 13 0x87418490984084938173983084a7807387a143a787a3a471a371
private theorem box27686_12_gram235_checked : box27686_12_gram235.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram234_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram235_run (by decide +kernel)

private def box27686_12_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram234_right.bind (run row27686Orientation.signs 17 0x9074978387a197414031981081738073914387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_12_gram236_run0 : Option (Grid 12) := box27686_12_gram236_run0Rows.map Grid.ofRows
private theorem box27686_12_gram236_run0_eq : (box27686_12_gram234_right.bind (run row27686Orientation.signs 17 0x9074978387a197414031981081738073914387a14371437587a375a154a1a471a371)) = box27686_12_gram236_run0 := by decide +kernel

private theorem box27686_12_gram236_run : box27686_12_gram234_right.bind (run row27686Orientation.signs 17 0x9074978387a197414031981081738073914387a14371437587a375a154a1a471a371) = box27686_12_gram236_run0 :=
  box27686_12_gram236_run0_eq

def box27686_12_gram236 : Tree 12 := .close 17 0x9074978387a197414031981081738073914387a14371437587a375a154a1a471a371
private theorem box27686_12_gram236_checked : box27686_12_gram236.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram234_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram236_run (by decide +kernel)

def box27686_12_gram234 : Tree 12 := .split 1 0x7031 1 10 (43329746641927) box27686_12_gram235 box27686_12_gram236
private theorem box27686_12_gram234_checked : box27686_12_gram234.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram233_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram234_run box27686_12_gram234_left_eq box27686_12_gram234_right_eq box27686_12_gram235_checked box27686_12_gram236_checked

private def box27686_12_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram233_right.bind (run row27686Orientation.signs 17 0x81748493437198408073703287a14381847184a7817387a1327087a3a471a3717031))).map Grid.toRows)
private def box27686_12_gram237_run0 : Option (Grid 12) := box27686_12_gram237_run0Rows.map Grid.ofRows
private theorem box27686_12_gram237_run0_eq : (box27686_12_gram233_right.bind (run row27686Orientation.signs 17 0x81748493437198408073703287a14381847184a7817387a1327087a3a471a3717031)) = box27686_12_gram237_run0 := by decide +kernel

private theorem box27686_12_gram237_run : box27686_12_gram233_right.bind (run row27686Orientation.signs 17 0x81748493437198408073703287a14381847184a7817387a1327087a3a471a3717031) = box27686_12_gram237_run0 :=
  box27686_12_gram237_run0_eq

def box27686_12_gram237 : Tree 12 := .close 17 0x81748493437198408073703287a14381847184a7817387a1327087a3a471a3717031
private theorem box27686_12_gram237_checked : box27686_12_gram237.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram233_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram237_run (by decide +kernel)

def box27686_12_gram233 : Tree 12 := .split 0 0x0 1 7 (-89861023753828) box27686_12_gram234 box27686_12_gram237
private theorem box27686_12_gram233_checked : box27686_12_gram233.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram232_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram233_run box27686_12_gram233_left_eq box27686_12_gram233_right_eq box27686_12_gram234_checked box27686_12_gram237_checked

private theorem box27686_12_gram238_run : box27686_12_gram232_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram232_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram232_right

private def box27686_12_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram232_right 0 0 1 7 (-89861023753828) false).map Grid.toRows)
private def box27686_12_gram238_left : Option (Grid 12) := box27686_12_gram238_leftRows.map Grid.ofRows
private theorem box27686_12_gram238_left_eq : splitChild? row27686Orientation.signs box27686_12_gram232_right 0 0 1 7 (-89861023753828) false = box27686_12_gram238_left := by decide +kernel

private def box27686_12_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram232_right 0 0 1 7 (-89861023753828) true).map Grid.toRows)
private def box27686_12_gram238_right : Option (Grid 12) := box27686_12_gram238_rightRows.map Grid.ofRows
private theorem box27686_12_gram238_right_eq : splitChild? row27686Orientation.signs box27686_12_gram232_right 0 0 1 7 (-89861023753828) true = box27686_12_gram238_right := by decide +kernel

private def box27686_12_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram238_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_12_gram239_run0 : Option (Grid 12) := box27686_12_gram239_run0Rows.map Grid.ofRows
private theorem box27686_12_gram239_run0_eq : (box27686_12_gram238_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_12_gram239_run0 := by decide +kernel

private theorem box27686_12_gram239_run : box27686_12_gram238_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_12_gram239_run0 :=
  box27686_12_gram239_run0_eq

private def box27686_12_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram239_run0 0 0 1 10 (43329746641927) false).map Grid.toRows)
private def box27686_12_gram239_left : Option (Grid 12) := box27686_12_gram239_leftRows.map Grid.ofRows
private theorem box27686_12_gram239_left_eq : splitChild? row27686Orientation.signs box27686_12_gram239_run0 0 0 1 10 (43329746641927) false = box27686_12_gram239_left := by decide +kernel

private def box27686_12_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram239_run0 0 0 1 10 (43329746641927) true).map Grid.toRows)
private def box27686_12_gram239_right : Option (Grid 12) := box27686_12_gram239_rightRows.map Grid.ofRows
private theorem box27686_12_gram239_right_eq : splitChild? row27686Orientation.signs box27686_12_gram239_run0 0 0 1 10 (43329746641927) true = box27686_12_gram239_right := by decide +kernel

private def box27686_12_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram239_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_12_gram240_run0 : Option (Grid 12) := box27686_12_gram240_run0Rows.map Grid.ofRows
private theorem box27686_12_gram240_run0_eq : (box27686_12_gram239_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_12_gram240_run0 := by decide +kernel

private theorem box27686_12_gram240_run : box27686_12_gram239_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_12_gram240_run0 :=
  box27686_12_gram240_run0_eq

private def box27686_12_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram240_run0 0 0 3 7 (2293395587369) false).map Grid.toRows)
private def box27686_12_gram240_left : Option (Grid 12) := box27686_12_gram240_leftRows.map Grid.ofRows
private theorem box27686_12_gram240_left_eq : splitChild? row27686Orientation.signs box27686_12_gram240_run0 0 0 3 7 (2293395587369) false = box27686_12_gram240_left := by decide +kernel

private def box27686_12_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram240_run0 0 0 3 7 (2293395587369) true).map Grid.toRows)
private def box27686_12_gram240_right : Option (Grid 12) := box27686_12_gram240_rightRows.map Grid.ofRows
private theorem box27686_12_gram240_right_eq : splitChild? row27686Orientation.signs box27686_12_gram240_run0 0 0 3 7 (2293395587369) true = box27686_12_gram240_right := by decide +kernel

private def box27686_12_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram240_left.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_12_gram241_run0 : Option (Grid 12) := box27686_12_gram241_run0Rows.map Grid.ofRows
private theorem box27686_12_gram241_run0_eq : (box27686_12_gram240_left.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031)) = box27686_12_gram241_run0 := by decide +kernel

private theorem box27686_12_gram241_run : box27686_12_gram240_left.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031) = box27686_12_gram241_run0 :=
  box27686_12_gram241_run0_eq

def box27686_12_gram241 : Tree 12 := .close 10 0x874184909840983084a7807387a187a3a3717031
private theorem box27686_12_gram241_checked : box27686_12_gram241.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram240_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram241_run (by decide +kernel)

private def box27686_12_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram240_right.bind (run row27686Orientation.signs 9 0x874184909840983084a7807387a187a3a371))).map Grid.toRows)
private def box27686_12_gram242_run0 : Option (Grid 12) := box27686_12_gram242_run0Rows.map Grid.ofRows
private theorem box27686_12_gram242_run0_eq : (box27686_12_gram240_right.bind (run row27686Orientation.signs 9 0x874184909840983084a7807387a187a3a371)) = box27686_12_gram242_run0 := by decide +kernel

private theorem box27686_12_gram242_run : box27686_12_gram240_right.bind (run row27686Orientation.signs 9 0x874184909840983084a7807387a187a3a371) = box27686_12_gram242_run0 :=
  box27686_12_gram242_run0_eq

def box27686_12_gram242 : Tree 12 := .close 9 0x874184909840983084a7807387a187a3a371
private theorem box27686_12_gram242_checked : box27686_12_gram242.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram240_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram242_run (by decide +kernel)

def box27686_12_gram240 : Tree 12 := .split 1 0xa471 3 7 (2293395587369) box27686_12_gram241 box27686_12_gram242
private theorem box27686_12_gram240_checked : box27686_12_gram240.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram239_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram240_run box27686_12_gram240_left_eq box27686_12_gram240_right_eq box27686_12_gram241_checked box27686_12_gram242_checked

private def box27686_12_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram239_right.bind (run row27686Orientation.signs 14 0x87418490984084a78493807387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_12_gram243_run0 : Option (Grid 12) := box27686_12_gram243_run0Rows.map Grid.ofRows
private theorem box27686_12_gram243_run0_eq : (box27686_12_gram239_right.bind (run row27686Orientation.signs 14 0x87418490984084a78493807387a14371437587a375a154a1a471a371)) = box27686_12_gram243_run0 := by decide +kernel

private theorem box27686_12_gram243_run : box27686_12_gram239_right.bind (run row27686Orientation.signs 14 0x87418490984084a78493807387a14371437587a375a154a1a471a371) = box27686_12_gram243_run0 :=
  box27686_12_gram243_run0_eq

def box27686_12_gram243 : Tree 12 := .close 14 0x87418490984084a78493807387a14371437587a375a154a1a471a371
private theorem box27686_12_gram243_checked : box27686_12_gram243.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram239_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram243_run (by decide +kernel)

def box27686_12_gram239 : Tree 12 := .split 2 0x84717031 1 10 (43329746641927) box27686_12_gram240 box27686_12_gram243
private theorem box27686_12_gram239_checked : box27686_12_gram239.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram238_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram239_run box27686_12_gram239_left_eq box27686_12_gram239_right_eq box27686_12_gram240_checked box27686_12_gram243_checked

private def box27686_12_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram238_right.bind (run row27686Orientation.signs 25 0x987387a1739197819731819091809810809491749783807387a184719840983084a78173807387a187a3a4718471a3717031))).map Grid.toRows)
private def box27686_12_gram244_run0 : Option (Grid 12) := box27686_12_gram244_run0Rows.map Grid.ofRows
private theorem box27686_12_gram244_run0_eq : (box27686_12_gram238_right.bind (run row27686Orientation.signs 25 0x987387a1739197819731819091809810809491749783807387a184719840983084a78173807387a187a3a4718471a3717031)) = box27686_12_gram244_run0 := by decide +kernel

private theorem box27686_12_gram244_run : box27686_12_gram238_right.bind (run row27686Orientation.signs 25 0x987387a1739197819731819091809810809491749783807387a184719840983084a78173807387a187a3a4718471a3717031) = box27686_12_gram244_run0 :=
  box27686_12_gram244_run0_eq

def box27686_12_gram244 : Tree 12 := .close 25 0x987387a1739197819731819091809810809491749783807387a184719840983084a78173807387a187a3a4718471a3717031
private theorem box27686_12_gram244_checked : box27686_12_gram244.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram238_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram244_run (by decide +kernel)

def box27686_12_gram238 : Tree 12 := .split 0 0x0 1 7 (-89861023753828) box27686_12_gram239 box27686_12_gram244
private theorem box27686_12_gram238_checked : box27686_12_gram238.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram232_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram238_run box27686_12_gram238_left_eq box27686_12_gram238_right_eq box27686_12_gram239_checked box27686_12_gram244_checked

def box27686_12_gram232 : Tree 12 := .split 0 0x0 3 7 (-9700476232996) box27686_12_gram233 box27686_12_gram238
private theorem box27686_12_gram232_checked : box27686_12_gram232.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram231_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram232_run box27686_12_gram232_left_eq box27686_12_gram232_right_eq box27686_12_gram233_checked box27686_12_gram238_checked

private theorem box27686_12_gram245_run : box27686_12_gram231_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram231_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram231_right

private def box27686_12_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram231_right 0 0 3 7 (-9700476232996) false).map Grid.toRows)
private def box27686_12_gram245_left : Option (Grid 12) := box27686_12_gram245_leftRows.map Grid.ofRows
private theorem box27686_12_gram245_left_eq : splitChild? row27686Orientation.signs box27686_12_gram231_right 0 0 3 7 (-9700476232996) false = box27686_12_gram245_left := by decide +kernel

private def box27686_12_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram231_right 0 0 3 7 (-9700476232996) true).map Grid.toRows)
private def box27686_12_gram245_right : Option (Grid 12) := box27686_12_gram245_rightRows.map Grid.ofRows
private theorem box27686_12_gram245_right_eq : splitChild? row27686Orientation.signs box27686_12_gram231_right 0 0 3 7 (-9700476232996) true = box27686_12_gram245_right := by decide +kernel

private theorem box27686_12_gram246_run : box27686_12_gram245_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram245_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram245_left

private def box27686_12_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram245_left 0 0 1 10 (89861023753827) false).map Grid.toRows)
private def box27686_12_gram246_left : Option (Grid 12) := box27686_12_gram246_leftRows.map Grid.ofRows
private theorem box27686_12_gram246_left_eq : splitChild? row27686Orientation.signs box27686_12_gram245_left 0 0 1 10 (89861023753827) false = box27686_12_gram246_left := by decide +kernel

private def box27686_12_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram245_left 0 0 1 10 (89861023753827) true).map Grid.toRows)
private def box27686_12_gram246_right : Option (Grid 12) := box27686_12_gram246_rightRows.map Grid.ofRows
private theorem box27686_12_gram246_right_eq : splitChild? row27686Orientation.signs box27686_12_gram245_left 0 0 1 10 (89861023753827) true = box27686_12_gram246_right := by decide +kernel

private def box27686_12_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram246_left.bind (run row27686Orientation.signs 6 0x437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_12_gram247_run0 : Option (Grid 12) := box27686_12_gram247_run0Rows.map Grid.ofRows
private theorem box27686_12_gram247_run0_eq : (box27686_12_gram246_left.bind (run row27686Orientation.signs 6 0x437587a375a154a1a471a371)) = box27686_12_gram247_run0 := by decide +kernel

private theorem box27686_12_gram247_run : box27686_12_gram246_left.bind (run row27686Orientation.signs 6 0x437587a375a154a1a471a371) = box27686_12_gram247_run0 :=
  box27686_12_gram247_run0_eq

private def box27686_12_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram247_run0 0 0 1 7 (-89861023753828) false).map Grid.toRows)
private def box27686_12_gram247_left : Option (Grid 12) := box27686_12_gram247_leftRows.map Grid.ofRows
private theorem box27686_12_gram247_left_eq : splitChild? row27686Orientation.signs box27686_12_gram247_run0 0 0 1 7 (-89861023753828) false = box27686_12_gram247_left := by decide +kernel

private def box27686_12_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram247_run0 0 0 1 7 (-89861023753828) true).map Grid.toRows)
private def box27686_12_gram247_right : Option (Grid 12) := box27686_12_gram247_rightRows.map Grid.ofRows
private theorem box27686_12_gram247_right_eq : splitChild? row27686Orientation.signs box27686_12_gram247_run0 0 0 1 7 (-89861023753828) true = box27686_12_gram247_right := by decide +kernel

private def box27686_12_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram247_left.bind (run row27686Orientation.signs 9 0x817484939871974187a187a39143a3714371))).map Grid.toRows)
private def box27686_12_gram248_run0 : Option (Grid 12) := box27686_12_gram248_run0Rows.map Grid.ofRows
private theorem box27686_12_gram248_run0_eq : (box27686_12_gram247_left.bind (run row27686Orientation.signs 9 0x817484939871974187a187a39143a3714371)) = box27686_12_gram248_run0 := by decide +kernel

private theorem box27686_12_gram248_run : box27686_12_gram247_left.bind (run row27686Orientation.signs 9 0x817484939871974187a187a39143a3714371) = box27686_12_gram248_run0 :=
  box27686_12_gram248_run0_eq

def box27686_12_gram248 : Tree 12 := .close 9 0x817484939871974187a187a39143a3714371
private theorem box27686_12_gram248_checked : box27686_12_gram248.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram247_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram248_run (by decide +kernel)

private def box27686_12_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram247_right.bind (run row27686Orientation.signs 12 0x817487a18174849387a1987197418173914387a143719731))).map Grid.toRows)
private def box27686_12_gram249_run0 : Option (Grid 12) := box27686_12_gram249_run0Rows.map Grid.ofRows
private theorem box27686_12_gram249_run0_eq : (box27686_12_gram247_right.bind (run row27686Orientation.signs 12 0x817487a18174849387a1987197418173914387a143719731)) = box27686_12_gram249_run0 := by decide +kernel

private theorem box27686_12_gram249_run : box27686_12_gram247_right.bind (run row27686Orientation.signs 12 0x817487a18174849387a1987197418173914387a143719731) = box27686_12_gram249_run0 :=
  box27686_12_gram249_run0_eq

def box27686_12_gram249 : Tree 12 := .close 12 0x817487a18174849387a1987197418173914387a143719731
private theorem box27686_12_gram249_checked : box27686_12_gram249.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram247_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram249_run (by decide +kernel)

def box27686_12_gram247 : Tree 12 := .split 6 0x437587a375a154a1a471a371 1 7 (-89861023753828) box27686_12_gram248 box27686_12_gram249
private theorem box27686_12_gram247_checked : box27686_12_gram247.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram246_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram247_run box27686_12_gram247_left_eq box27686_12_gram247_right_eq box27686_12_gram248_checked box27686_12_gram249_checked

private def box27686_12_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram246_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_12_gram250_run0 : Option (Grid 12) := box27686_12_gram250_run0Rows.map Grid.ofRows
private theorem box27686_12_gram250_run0_eq : (box27686_12_gram246_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_12_gram250_run0 := by decide +kernel

private theorem box27686_12_gram250_run : box27686_12_gram246_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_12_gram250_run0 :=
  box27686_12_gram250_run0_eq

private def box27686_12_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram250_run0 0 0 1 7 (-89861023753828) false).map Grid.toRows)
private def box27686_12_gram250_left : Option (Grid 12) := box27686_12_gram250_leftRows.map Grid.ofRows
private theorem box27686_12_gram250_left_eq : splitChild? row27686Orientation.signs box27686_12_gram250_run0 0 0 1 7 (-89861023753828) false = box27686_12_gram250_left := by decide +kernel

private def box27686_12_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram250_run0 0 0 1 7 (-89861023753828) true).map Grid.toRows)
private def box27686_12_gram250_right : Option (Grid 12) := box27686_12_gram250_rightRows.map Grid.ofRows
private theorem box27686_12_gram250_right_eq : splitChild? row27686Orientation.signs box27686_12_gram250_run0 0 0 1 7 (-89861023753828) true = box27686_12_gram250_right := by decide +kernel

private def box27686_12_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram250_left.bind (run row27686Orientation.signs 19 0x71a8817487a187418174849387a198718471974191408473817387a1403187a39143a3714371))).map Grid.toRows)
private def box27686_12_gram251_run0 : Option (Grid 12) := box27686_12_gram251_run0Rows.map Grid.ofRows
private theorem box27686_12_gram251_run0_eq : (box27686_12_gram250_left.bind (run row27686Orientation.signs 19 0x71a8817487a187418174849387a198718471974191408473817387a1403187a39143a3714371)) = box27686_12_gram251_run0 := by decide +kernel

private theorem box27686_12_gram251_run : box27686_12_gram250_left.bind (run row27686Orientation.signs 19 0x71a8817487a187418174849387a198718471974191408473817387a1403187a39143a3714371) = box27686_12_gram251_run0 :=
  box27686_12_gram251_run0_eq

def box27686_12_gram251 : Tree 12 := .close 19 0x71a8817487a187418174849387a198718471974191408473817387a1403187a39143a3714371
private theorem box27686_12_gram251_checked : box27686_12_gram251.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram250_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram251_run (by decide +kernel)

private def box27686_12_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram250_right.bind (run row27686Orientation.signs 32 0xb398917497839083817387a1809187419840917497838173807387a180918471874191749783817387a18471874181738741849398408073703287a198718471817387a18473817387a18493817387a19871817387a1817387a14031327087a3914375a1a371437197317031))).map Grid.toRows)
private def box27686_12_gram252_run0 : Option (Grid 12) := box27686_12_gram252_run0Rows.map Grid.ofRows
private theorem box27686_12_gram252_run0_eq : (box27686_12_gram250_right.bind (run row27686Orientation.signs 32 0xb398917497839083817387a1809187419840917497838173807387a180918471874191749783817387a18471874181738741849398408073703287a198718471817387a18473817387a18493817387a19871817387a1817387a14031327087a3914375a1a371437197317031)) = box27686_12_gram252_run0 := by decide +kernel

private def box27686_12_gram252_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram252_run0.bind (run row27686Orientation.signs 22 0xb398917497839083817387a1809187419840917497838173807387a180918471874191749783817387a18471))).map Grid.toRows)
private def box27686_12_gram252_run32 : Option (Grid 12) := box27686_12_gram252_run32Rows.map Grid.ofRows
private theorem box27686_12_gram252_run32_eq : (box27686_12_gram252_run0.bind (run row27686Orientation.signs 22 0xb398917497839083817387a1809187419840917497838173807387a180918471874191749783817387a18471)) = box27686_12_gram252_run32 := by decide +kernel

private theorem box27686_12_gram252_run : box27686_12_gram250_right.bind (run row27686Orientation.signs 54 0xb398917497839083817387a1809187419840917497838173807387a180918471874191749783817387a18471874181738741849398408073703287a198718471817387a18473817387a18493817387a19871817387a1817387a14031327087a3914375a1a371437197317031) = box27686_12_gram252_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0xb398917497839083817387a1809187419840917497838173807387a180918471874191749783817387a18471874181738741849398408073703287a198718471817387a18473817387a18493817387a19871817387a1817387a14031327087a3914375a1a371437197317031 box27686_12_gram252_run0_eq (box27686_12_gram252_run32_eq)

private def box27686_12_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram252_run32 0 0 3 7 (-21694348053361) false).map Grid.toRows)
private def box27686_12_gram252_left : Option (Grid 12) := box27686_12_gram252_leftRows.map Grid.ofRows
private theorem box27686_12_gram252_left_eq : splitChild? row27686Orientation.signs box27686_12_gram252_run32 0 0 3 7 (-21694348053361) false = box27686_12_gram252_left := by decide +kernel

private def box27686_12_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram252_run32 0 0 3 7 (-21694348053361) true).map Grid.toRows)
private def box27686_12_gram252_right : Option (Grid 12) := box27686_12_gram252_rightRows.map Grid.ofRows
private theorem box27686_12_gram252_right_eq : splitChild? row27686Orientation.signs box27686_12_gram252_run32 0 0 3 7 (-21694348053361) true = box27686_12_gram252_right := by decide +kernel

private def box27686_12_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram252_left.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b75375a1b781537187413210b398b198b79471849174b19397839873b5738173217387a1847153719741914021303210b398b794917475a38493b783978390839873817321738073703287a18091a3714371974187419140))).map Grid.toRows)
private def box27686_12_gram253_run0 : Option (Grid 12) := box27686_12_gram253_run0Rows.map Grid.ofRows
private theorem box27686_12_gram253_run0_eq : (box27686_12_gram252_left.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b75375a1b781537187413210b398b198b79471849174b19397839873b5738173217387a1847153719741914021303210b398b794917475a38493b783978390839873817321738073703287a18091a3714371974187419140)) = box27686_12_gram253_run0 := by decide +kernel

private def box27686_12_gram253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram253_run0.bind (run row27686Orientation.signs 16 0x52b6b573b2735273b75375a1b781537187413210b398b198b79471849174b193))).map Grid.toRows)
private def box27686_12_gram253_run32 : Option (Grid 12) := box27686_12_gram253_run32Rows.map Grid.ofRows
private theorem box27686_12_gram253_run32_eq : (box27686_12_gram253_run0.bind (run row27686Orientation.signs 16 0x52b6b573b2735273b75375a1b781537187413210b398b198b79471849174b193)) = box27686_12_gram253_run32 := by decide +kernel

private theorem box27686_12_gram253_run : box27686_12_gram252_left.bind (run row27686Orientation.signs 48 0x52b6b573b2735273b75375a1b781537187413210b398b198b79471849174b19397839873b5738173217387a1847153719741914021303210b398b794917475a38493b783978390839873817321738073703287a18091a3714371974187419140) = box27686_12_gram253_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x52b6b573b2735273b75375a1b781537187413210b398b198b79471849174b19397839873b5738173217387a1847153719741914021303210b398b794917475a38493b783978390839873817321738073703287a18091a3714371974187419140 box27686_12_gram253_run0_eq (box27686_12_gram253_run32_eq)

def box27686_12_gram253 : Tree 12 := .close 48 0x52b6b573b2735273b75375a1b781537187413210b398b198b79471849174b19397839873b5738173217387a1847153719741914021303210b398b794917475a38493b783978390839873817321738073703287a18091a3714371974187419140
private theorem box27686_12_gram253_checked : box27686_12_gram253.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram252_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram253_run (by decide +kernel)

private def box27686_12_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram252_right.bind (run row27686Orientation.signs 28 0x52b6b265b573b2735273b753b781537187413210b398b198b7949174b193978398738173217387a187419731b39891749783987381739731))).map Grid.toRows)
private def box27686_12_gram254_run0 : Option (Grid 12) := box27686_12_gram254_run0Rows.map Grid.ofRows
private theorem box27686_12_gram254_run0_eq : (box27686_12_gram252_right.bind (run row27686Orientation.signs 28 0x52b6b265b573b2735273b753b781537187413210b398b198b7949174b193978398738173217387a187419731b39891749783987381739731)) = box27686_12_gram254_run0 := by decide +kernel

private theorem box27686_12_gram254_run : box27686_12_gram252_right.bind (run row27686Orientation.signs 28 0x52b6b265b573b2735273b753b781537187413210b398b198b7949174b193978398738173217387a187419731b39891749783987381739731) = box27686_12_gram254_run0 :=
  box27686_12_gram254_run0_eq

def box27686_12_gram254 : Tree 12 := .close 28 0x52b6b265b573b2735273b753b781537187413210b398b198b7949174b193978398738173217387a187419731b39891749783987381739731
private theorem box27686_12_gram254_checked : box27686_12_gram254.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram252_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram254_run (by decide +kernel)

def box27686_12_gram252 : Tree 12 := .split 54 0xb398917497839083817387a1809187419840917497838173807387a180918471874191749783817387a18471874181738741849398408073703287a198718471817387a18473817387a18493817387a19871817387a1817387a14031327087a3914375a1a371437197317031 3 7 (-21694348053361) box27686_12_gram253 box27686_12_gram254
private theorem box27686_12_gram252_checked : box27686_12_gram252.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram250_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram252_run box27686_12_gram252_left_eq box27686_12_gram252_right_eq box27686_12_gram253_checked box27686_12_gram254_checked

def box27686_12_gram250 : Tree 12 := .split 4 0x437575a154a1a471 1 7 (-89861023753828) box27686_12_gram251 box27686_12_gram252
private theorem box27686_12_gram250_checked : box27686_12_gram250.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram246_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram250_run box27686_12_gram250_left_eq box27686_12_gram250_right_eq box27686_12_gram251_checked box27686_12_gram252_checked

def box27686_12_gram246 : Tree 12 := .split 0 0x0 1 10 (89861023753827) box27686_12_gram247 box27686_12_gram250
private theorem box27686_12_gram246_checked : box27686_12_gram246.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram245_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram246_run box27686_12_gram246_left_eq box27686_12_gram246_right_eq box27686_12_gram247_checked box27686_12_gram250_checked

private theorem box27686_12_gram255_run : box27686_12_gram245_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram245_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram245_right

private def box27686_12_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram245_right 0 0 1 10 (89861023753827) false).map Grid.toRows)
private def box27686_12_gram255_left : Option (Grid 12) := box27686_12_gram255_leftRows.map Grid.ofRows
private theorem box27686_12_gram255_left_eq : splitChild? row27686Orientation.signs box27686_12_gram245_right 0 0 1 10 (89861023753827) false = box27686_12_gram255_left := by decide +kernel

private def box27686_12_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram245_right 0 0 1 10 (89861023753827) true).map Grid.toRows)
private def box27686_12_gram255_right : Option (Grid 12) := box27686_12_gram255_rightRows.map Grid.ofRows
private theorem box27686_12_gram255_right_eq : splitChild? row27686Orientation.signs box27686_12_gram245_right 0 0 1 10 (89861023753827) true = box27686_12_gram255_right := by decide +kernel

private def box27686_12_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram255_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_12_gram256_run0 : Option (Grid 12) := box27686_12_gram256_run0Rows.map Grid.ofRows
private theorem box27686_12_gram256_run0_eq : (box27686_12_gram255_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_12_gram256_run0 := by decide +kernel

private theorem box27686_12_gram256_run : box27686_12_gram255_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_12_gram256_run0 :=
  box27686_12_gram256_run0_eq

private def box27686_12_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram256_run0 0 0 1 7 (-89861023753828) false).map Grid.toRows)
private def box27686_12_gram256_left : Option (Grid 12) := box27686_12_gram256_leftRows.map Grid.ofRows
private theorem box27686_12_gram256_left_eq : splitChild? row27686Orientation.signs box27686_12_gram256_run0 0 0 1 7 (-89861023753828) false = box27686_12_gram256_left := by decide +kernel

private def box27686_12_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram256_run0 0 0 1 7 (-89861023753828) true).map Grid.toRows)
private def box27686_12_gram256_right : Option (Grid 12) := box27686_12_gram256_rightRows.map Grid.ofRows
private theorem box27686_12_gram256_right_eq : splitChild? row27686Orientation.signs box27686_12_gram256_run0 0 0 1 7 (-89861023753828) true = box27686_12_gram256_right := by decide +kernel

private def box27686_12_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram256_left.bind (run row27686Orientation.signs 14 0x8174849387a1984084738173807387a1403187a38493a37143717031))).map Grid.toRows)
private def box27686_12_gram257_run0 : Option (Grid 12) := box27686_12_gram257_run0Rows.map Grid.ofRows
private theorem box27686_12_gram257_run0_eq : (box27686_12_gram256_left.bind (run row27686Orientation.signs 14 0x8174849387a1984084738173807387a1403187a38493a37143717031)) = box27686_12_gram257_run0 := by decide +kernel

private theorem box27686_12_gram257_run : box27686_12_gram256_left.bind (run row27686Orientation.signs 14 0x8174849387a1984084738173807387a1403187a38493a37143717031) = box27686_12_gram257_run0 :=
  box27686_12_gram257_run0_eq

def box27686_12_gram257 : Tree 12 := .close 14 0x8174849387a1984084738173807387a1403187a38493a37143717031
private theorem box27686_12_gram257_checked : box27686_12_gram257.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram256_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram257_run (by decide +kernel)

private def box27686_12_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram256_right.bind (run row27686Orientation.signs 23 0x97317194917497839873917387a1973191749783817387a1981081738073914387a14371437587a3a37153717031))).map Grid.toRows)
private def box27686_12_gram258_run0 : Option (Grid 12) := box27686_12_gram258_run0Rows.map Grid.ofRows
private theorem box27686_12_gram258_run0_eq : (box27686_12_gram256_right.bind (run row27686Orientation.signs 23 0x97317194917497839873917387a1973191749783817387a1981081738073914387a14371437587a3a37153717031)) = box27686_12_gram258_run0 := by decide +kernel

private theorem box27686_12_gram258_run : box27686_12_gram256_right.bind (run row27686Orientation.signs 23 0x97317194917497839873917387a1973191749783817387a1981081738073914387a14371437587a3a37153717031) = box27686_12_gram258_run0 :=
  box27686_12_gram258_run0_eq

def box27686_12_gram258 : Tree 12 := .close 23 0x97317194917497839873917387a1973191749783817387a1981081738073914387a14371437587a3a37153717031
private theorem box27686_12_gram258_checked : box27686_12_gram258.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram256_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram258_run (by decide +kernel)

def box27686_12_gram256 : Tree 12 := .split 4 0x437575a154a1a471 1 7 (-89861023753828) box27686_12_gram257 box27686_12_gram258
private theorem box27686_12_gram256_checked : box27686_12_gram256.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram255_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram256_run box27686_12_gram256_left_eq box27686_12_gram256_right_eq box27686_12_gram257_checked box27686_12_gram258_checked

private def box27686_12_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram255_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_12_gram259_run0 : Option (Grid 12) := box27686_12_gram259_run0Rows.map Grid.ofRows
private theorem box27686_12_gram259_run0_eq : (box27686_12_gram255_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_12_gram259_run0 := by decide +kernel

private theorem box27686_12_gram259_run : box27686_12_gram255_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_12_gram259_run0 :=
  box27686_12_gram259_run0_eq

private def box27686_12_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram259_run0 0 0 1 7 (-89861023753828) false).map Grid.toRows)
private def box27686_12_gram259_left : Option (Grid 12) := box27686_12_gram259_leftRows.map Grid.ofRows
private theorem box27686_12_gram259_left_eq : splitChild? row27686Orientation.signs box27686_12_gram259_run0 0 0 1 7 (-89861023753828) false = box27686_12_gram259_left := by decide +kernel

private def box27686_12_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram259_run0 0 0 1 7 (-89861023753828) true).map Grid.toRows)
private def box27686_12_gram259_right : Option (Grid 12) := box27686_12_gram259_rightRows.map Grid.ofRows
private theorem box27686_12_gram259_right_eq : splitChild? row27686Orientation.signs box27686_12_gram259_run0 0 0 1 7 (-89861023753828) true = box27686_12_gram259_right := by decide +kernel

private def box27686_12_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram259_left.bind (run row27686Orientation.signs 3 0x9143a4714371))).map Grid.toRows)
private def box27686_12_gram260_run0 : Option (Grid 12) := box27686_12_gram260_run0Rows.map Grid.ofRows
private theorem box27686_12_gram260_run0_eq : (box27686_12_gram259_left.bind (run row27686Orientation.signs 3 0x9143a4714371)) = box27686_12_gram260_run0 := by decide +kernel

private theorem box27686_12_gram260_run : box27686_12_gram259_left.bind (run row27686Orientation.signs 3 0x9143a4714371) = box27686_12_gram260_run0 :=
  box27686_12_gram260_run0_eq

private def box27686_12_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram260_run0 0 0 3 7 (2293395587369) false).map Grid.toRows)
private def box27686_12_gram260_left : Option (Grid 12) := box27686_12_gram260_leftRows.map Grid.ofRows
private theorem box27686_12_gram260_left_eq : splitChild? row27686Orientation.signs box27686_12_gram260_run0 0 0 3 7 (2293395587369) false = box27686_12_gram260_left := by decide +kernel

private def box27686_12_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram260_run0 0 0 3 7 (2293395587369) true).map Grid.toRows)
private def box27686_12_gram260_right : Option (Grid 12) := box27686_12_gram260_rightRows.map Grid.ofRows
private theorem box27686_12_gram260_right_eq : splitChild? row27686Orientation.signs box27686_12_gram260_run0 0 0 3 7 (2293395587369) true = box27686_12_gram260_right := by decide +kernel

private def box27686_12_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram260_left.bind (run row27686Orientation.signs 13 0x97319174978387a198108173807387a187a39143a37143717031))).map Grid.toRows)
private def box27686_12_gram261_run0 : Option (Grid 12) := box27686_12_gram261_run0Rows.map Grid.ofRows
private theorem box27686_12_gram261_run0_eq : (box27686_12_gram260_left.bind (run row27686Orientation.signs 13 0x97319174978387a198108173807387a187a39143a37143717031)) = box27686_12_gram261_run0 := by decide +kernel

private theorem box27686_12_gram261_run : box27686_12_gram260_left.bind (run row27686Orientation.signs 13 0x97319174978387a198108173807387a187a39143a37143717031) = box27686_12_gram261_run0 :=
  box27686_12_gram261_run0_eq

def box27686_12_gram261 : Tree 12 := .close 13 0x97319174978387a198108173807387a187a39143a37143717031
private theorem box27686_12_gram261_checked : box27686_12_gram261.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram260_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram261_run (by decide +kernel)

private def box27686_12_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram260_right.bind (run row27686Orientation.signs 18 0x98108094917484939783807387a184a184719741981084738173807387a187a3a3717031))).map Grid.toRows)
private def box27686_12_gram262_run0 : Option (Grid 12) := box27686_12_gram262_run0Rows.map Grid.ofRows
private theorem box27686_12_gram262_run0_eq : (box27686_12_gram260_right.bind (run row27686Orientation.signs 18 0x98108094917484939783807387a184a184719741981084738173807387a187a3a3717031)) = box27686_12_gram262_run0 := by decide +kernel

private theorem box27686_12_gram262_run : box27686_12_gram260_right.bind (run row27686Orientation.signs 18 0x98108094917484939783807387a184a184719741981084738173807387a187a3a3717031) = box27686_12_gram262_run0 :=
  box27686_12_gram262_run0_eq

def box27686_12_gram262 : Tree 12 := .close 18 0x98108094917484939783807387a184a184719741981084738173807387a187a3a3717031
private theorem box27686_12_gram262_checked : box27686_12_gram262.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram260_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram262_run (by decide +kernel)

def box27686_12_gram260 : Tree 12 := .split 3 0x9143a4714371 3 7 (2293395587369) box27686_12_gram261 box27686_12_gram262
private theorem box27686_12_gram260_checked : box27686_12_gram260.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram259_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram260_run box27686_12_gram260_left_eq box27686_12_gram260_right_eq box27686_12_gram261_checked box27686_12_gram262_checked

private def box27686_12_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram259_right.bind (run row27686Orientation.signs 32 0x91749783817387a187418493917381734391874191749783917387a1b1939783817387a1817387a18741b39891748493817387a187419731984084939783817387a184719810917497838173807387a1984084938473817380739853703287a185738173954387a15471537195414031327087a3914375a1a37143717031))).map Grid.toRows)
private def box27686_12_gram263_run0 : Option (Grid 12) := box27686_12_gram263_run0Rows.map Grid.ofRows
private theorem box27686_12_gram263_run0_eq : (box27686_12_gram259_right.bind (run row27686Orientation.signs 32 0x91749783817387a187418493917381734391874191749783917387a1b1939783817387a1817387a18741b39891748493817387a187419731984084939783817387a184719810917497838173807387a1984084938473817380739853703287a185738173954387a15471537195414031327087a3914375a1a37143717031)) = box27686_12_gram263_run0 := by decide +kernel

private def box27686_12_gram263_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram263_run0.bind (run row27686Orientation.signs 31 0x91749783817387a187418493917381734391874191749783917387a1b1939783817387a1817387a18741b39891748493817387a187419731984084939783))).map Grid.toRows)
private def box27686_12_gram263_run32 : Option (Grid 12) := box27686_12_gram263_run32Rows.map Grid.ofRows
private theorem box27686_12_gram263_run32_eq : (box27686_12_gram263_run0.bind (run row27686Orientation.signs 31 0x91749783817387a187418493917381734391874191749783917387a1b1939783817387a1817387a18741b39891748493817387a187419731984084939783)) = box27686_12_gram263_run32 := by decide +kernel

private theorem box27686_12_gram263_run : box27686_12_gram259_right.bind (run row27686Orientation.signs 63 0x91749783817387a187418493917381734391874191749783917387a1b1939783817387a1817387a18741b39891748493817387a187419731984084939783817387a184719810917497838173807387a1984084938473817380739853703287a185738173954387a15471537195414031327087a3914375a1a37143717031) = box27686_12_gram263_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x91749783817387a187418493917381734391874191749783917387a1b1939783817387a1817387a18741b39891748493817387a187419731984084939783817387a184719810917497838173807387a1984084938473817380739853703287a185738173954387a15471537195414031327087a3914375a1a37143717031 box27686_12_gram263_run0_eq (box27686_12_gram263_run32_eq)

private def box27686_12_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram263_run32 0 0 3 7 (2293395587369) false).map Grid.toRows)
private def box27686_12_gram263_left : Option (Grid 12) := box27686_12_gram263_leftRows.map Grid.ofRows
private theorem box27686_12_gram263_left_eq : splitChild? row27686Orientation.signs box27686_12_gram263_run32 0 0 3 7 (2293395587369) false = box27686_12_gram263_left := by decide +kernel

private def box27686_12_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram263_run32 0 0 3 7 (2293395587369) true).map Grid.toRows)
private def box27686_12_gram263_right : Option (Grid 12) := box27686_12_gram263_rightRows.map Grid.ofRows
private theorem box27686_12_gram263_right_eq : splitChild? row27686Orientation.signs box27686_12_gram263_run32 0 0 3 7 (2293395587369) true = box27686_12_gram263_right := by decide +kernel

private def box27686_12_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram263_left.bind (run row27686Orientation.signs 16 0x52b6b573b2735273b753b78153713270b398b198b79491749783987381739731))).map Grid.toRows)
private def box27686_12_gram264_run0 : Option (Grid 12) := box27686_12_gram264_run0Rows.map Grid.ofRows
private theorem box27686_12_gram264_run0_eq : (box27686_12_gram263_left.bind (run row27686Orientation.signs 16 0x52b6b573b2735273b753b78153713270b398b198b79491749783987381739731)) = box27686_12_gram264_run0 := by decide +kernel

private theorem box27686_12_gram264_run : box27686_12_gram263_left.bind (run row27686Orientation.signs 16 0x52b6b573b2735273b753b78153713270b398b198b79491749783987381739731) = box27686_12_gram264_run0 :=
  box27686_12_gram264_run0_eq

def box27686_12_gram264 : Tree 12 := .close 16 0x52b6b573b2735273b753b78153713270b398b198b79491749783987381739731
private theorem box27686_12_gram264_checked : box27686_12_gram264.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram263_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram264_run (by decide +kernel)

private def box27686_12_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram263_right.bind (run row27686Orientation.signs 16 0x7193978387a181909810719491749783908398739173807387a1809197317031))).map Grid.toRows)
private def box27686_12_gram265_run0 : Option (Grid 12) := box27686_12_gram265_run0Rows.map Grid.ofRows
private theorem box27686_12_gram265_run0_eq : (box27686_12_gram263_right.bind (run row27686Orientation.signs 16 0x7193978387a181909810719491749783908398739173807387a1809197317031)) = box27686_12_gram265_run0 := by decide +kernel

private theorem box27686_12_gram265_run : box27686_12_gram263_right.bind (run row27686Orientation.signs 16 0x7193978387a181909810719491749783908398739173807387a1809197317031) = box27686_12_gram265_run0 :=
  box27686_12_gram265_run0_eq

def box27686_12_gram265 : Tree 12 := .close 16 0x7193978387a181909810719491749783908398739173807387a1809197317031
private theorem box27686_12_gram265_checked : box27686_12_gram265.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram263_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram265_run (by decide +kernel)

def box27686_12_gram263 : Tree 12 := .split 63 0x91749783817387a187418493917381734391874191749783917387a1b1939783817387a1817387a18741b39891748493817387a187419731984084939783817387a184719810917497838173807387a1984084938473817380739853703287a185738173954387a15471537195414031327087a3914375a1a37143717031 3 7 (2293395587369) box27686_12_gram264 box27686_12_gram265
private theorem box27686_12_gram263_checked : box27686_12_gram263.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram259_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram263_run box27686_12_gram263_left_eq box27686_12_gram263_right_eq box27686_12_gram264_checked box27686_12_gram265_checked

def box27686_12_gram259 : Tree 12 := .split 4 0x437575a154a1a471 1 7 (-89861023753828) box27686_12_gram260 box27686_12_gram263
private theorem box27686_12_gram259_checked : box27686_12_gram259.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram255_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram259_run box27686_12_gram259_left_eq box27686_12_gram259_right_eq box27686_12_gram260_checked box27686_12_gram263_checked

def box27686_12_gram255 : Tree 12 := .split 0 0x0 1 10 (89861023753827) box27686_12_gram256 box27686_12_gram259
private theorem box27686_12_gram255_checked : box27686_12_gram255.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram245_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram255_run box27686_12_gram255_left_eq box27686_12_gram255_right_eq box27686_12_gram256_checked box27686_12_gram259_checked

def box27686_12_gram245 : Tree 12 := .split 0 0x0 3 7 (-9700476232996) box27686_12_gram246 box27686_12_gram255
private theorem box27686_12_gram245_checked : box27686_12_gram245.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram231_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram245_run box27686_12_gram245_left_eq box27686_12_gram245_right_eq box27686_12_gram246_checked box27686_12_gram255_checked

def box27686_12_gram231 : Tree 12 := .split 0 0x0 1 10 (66595385197877) box27686_12_gram232 box27686_12_gram245
theorem box27686_12_gram231_checked : box27686_12_gram231.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram230_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram231_run box27686_12_gram231_left_eq box27686_12_gram231_right_eq box27686_12_gram232_checked box27686_12_gram245_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
