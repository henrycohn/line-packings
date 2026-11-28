module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_16_gram247_run : box27686_16_gram246_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram246_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram246_left

private def box27686_16_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram246_left 0 0 1 10 (68405297885429) false).map Grid.toRows)
private def box27686_16_gram247_left : Option (Grid 12) := box27686_16_gram247_leftRows.map Grid.ofRows
private theorem box27686_16_gram247_left_eq : splitChild? row27686Orientation.signs box27686_16_gram246_left 0 0 1 10 (68405297885429) false = box27686_16_gram247_left := by decide +kernel

private def box27686_16_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram246_left 0 0 1 10 (68405297885429) true).map Grid.toRows)
private def box27686_16_gram247_right : Option (Grid 12) := box27686_16_gram247_rightRows.map Grid.ofRows
private theorem box27686_16_gram247_right_eq : splitChild? row27686Orientation.signs box27686_16_gram246_left 0 0 1 10 (68405297885429) true = box27686_16_gram247_right := by decide +kernel

private theorem box27686_16_gram248_run : box27686_16_gram247_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram247_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram247_left

private def box27686_16_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram247_left 0 0 3 7 (-7946248382199) false).map Grid.toRows)
private def box27686_16_gram248_left : Option (Grid 12) := box27686_16_gram248_leftRows.map Grid.ofRows
private theorem box27686_16_gram248_left_eq : splitChild? row27686Orientation.signs box27686_16_gram247_left 0 0 3 7 (-7946248382199) false = box27686_16_gram248_left := by decide +kernel

private def box27686_16_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram247_left 0 0 3 7 (-7946248382199) true).map Grid.toRows)
private def box27686_16_gram248_right : Option (Grid 12) := box27686_16_gram248_rightRows.map Grid.ofRows
private theorem box27686_16_gram248_right_eq : splitChild? row27686Orientation.signs box27686_16_gram247_left 0 0 3 7 (-7946248382199) true = box27686_16_gram248_right := by decide +kernel

private theorem box27686_16_gram249_run : box27686_16_gram248_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram248_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram248_left

private def box27686_16_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram248_left 0 0 1 7 (-91492429629099) false).map Grid.toRows)
private def box27686_16_gram249_left : Option (Grid 12) := box27686_16_gram249_leftRows.map Grid.ofRows
private theorem box27686_16_gram249_left_eq : splitChild? row27686Orientation.signs box27686_16_gram248_left 0 0 1 7 (-91492429629099) false = box27686_16_gram249_left := by decide +kernel

private def box27686_16_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram248_left 0 0 1 7 (-91492429629099) true).map Grid.toRows)
private def box27686_16_gram249_right : Option (Grid 12) := box27686_16_gram249_rightRows.map Grid.ofRows
private theorem box27686_16_gram249_right_eq : splitChild? row27686Orientation.signs box27686_16_gram248_left 0 0 1 7 (-91492429629099) true = box27686_16_gram249_right := by decide +kernel

private def box27686_16_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram249_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_16_gram250_run0 : Option (Grid 12) := box27686_16_gram250_run0Rows.map Grid.ofRows
private theorem box27686_16_gram250_run0_eq : (box27686_16_gram249_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_16_gram250_run0 := by decide +kernel

private theorem box27686_16_gram250_run : box27686_16_gram249_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_16_gram250_run0 :=
  box27686_16_gram250_run0_eq

private def box27686_16_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram250_run0 0 0 1 10 (45318166141760) false).map Grid.toRows)
private def box27686_16_gram250_left : Option (Grid 12) := box27686_16_gram250_leftRows.map Grid.ofRows
private theorem box27686_16_gram250_left_eq : splitChild? row27686Orientation.signs box27686_16_gram250_run0 0 0 1 10 (45318166141760) false = box27686_16_gram250_left := by decide +kernel

private def box27686_16_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram250_run0 0 0 1 10 (45318166141760) true).map Grid.toRows)
private def box27686_16_gram250_right : Option (Grid 12) := box27686_16_gram250_rightRows.map Grid.ofRows
private theorem box27686_16_gram250_right_eq : splitChild? row27686Orientation.signs box27686_16_gram250_run0 0 0 1 10 (45318166141760) true = box27686_16_gram250_right := by decide +kernel

private def box27686_16_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram250_left.bind (run row27686Orientation.signs 16 0x874184909810917484939783807387a1983084a78173807387a187a3a471a371))).map Grid.toRows)
private def box27686_16_gram251_run0 : Option (Grid 12) := box27686_16_gram251_run0Rows.map Grid.ofRows
private theorem box27686_16_gram251_run0_eq : (box27686_16_gram250_left.bind (run row27686Orientation.signs 16 0x874184909810917484939783807387a1983084a78173807387a187a3a471a371)) = box27686_16_gram251_run0 := by decide +kernel

private theorem box27686_16_gram251_run : box27686_16_gram250_left.bind (run row27686Orientation.signs 16 0x874184909810917484939783807387a1983084a78173807387a187a3a471a371) = box27686_16_gram251_run0 :=
  box27686_16_gram251_run0_eq

def box27686_16_gram251 : Tree 12 := .close 16 0x874184909810917484939783807387a1983084a78173807387a187a3a471a371
private theorem box27686_16_gram251_checked : box27686_16_gram251.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram250_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram251_run (by decide +kernel)

private def box27686_16_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram250_right.bind (run row27686Orientation.signs 13 0x8174849398108073914387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_16_gram252_run0 : Option (Grid 12) := box27686_16_gram252_run0Rows.map Grid.ofRows
private theorem box27686_16_gram252_run0_eq : (box27686_16_gram250_right.bind (run row27686Orientation.signs 13 0x8174849398108073914387a14371437587a375a154a1a471a371)) = box27686_16_gram252_run0 := by decide +kernel

private theorem box27686_16_gram252_run : box27686_16_gram250_right.bind (run row27686Orientation.signs 13 0x8174849398108073914387a14371437587a375a154a1a471a371) = box27686_16_gram252_run0 :=
  box27686_16_gram252_run0_eq

def box27686_16_gram252 : Tree 12 := .close 13 0x8174849398108073914387a14371437587a375a154a1a471a371
private theorem box27686_16_gram252_checked : box27686_16_gram252.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram250_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram252_run (by decide +kernel)

def box27686_16_gram250 : Tree 12 := .split 1 0x7031 1 10 (45318166141760) box27686_16_gram251 box27686_16_gram252
private theorem box27686_16_gram250_checked : box27686_16_gram250.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram249_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram250_run box27686_16_gram250_left_eq box27686_16_gram250_right_eq box27686_16_gram251_checked box27686_16_gram252_checked

private def box27686_16_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram249_right.bind (run row27686Orientation.signs 19 0xa87187417184817484939840981080739143437187a14381847184a7817387a187a3a471a371))).map Grid.toRows)
private def box27686_16_gram253_run0 : Option (Grid 12) := box27686_16_gram253_run0Rows.map Grid.ofRows
private theorem box27686_16_gram253_run0_eq : (box27686_16_gram249_right.bind (run row27686Orientation.signs 19 0xa87187417184817484939840981080739143437187a14381847184a7817387a187a3a471a371)) = box27686_16_gram253_run0 := by decide +kernel

private theorem box27686_16_gram253_run : box27686_16_gram249_right.bind (run row27686Orientation.signs 19 0xa87187417184817484939840981080739143437187a14381847184a7817387a187a3a471a371) = box27686_16_gram253_run0 :=
  box27686_16_gram253_run0_eq

def box27686_16_gram253 : Tree 12 := .close 19 0xa87187417184817484939840981080739143437187a14381847184a7817387a187a3a471a371
private theorem box27686_16_gram253_checked : box27686_16_gram253.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram249_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram253_run (by decide +kernel)

def box27686_16_gram249 : Tree 12 := .split 0 0x0 1 7 (-91492429629099) box27686_16_gram250 box27686_16_gram253
private theorem box27686_16_gram249_checked : box27686_16_gram249.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram248_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram249_run box27686_16_gram249_left_eq box27686_16_gram249_right_eq box27686_16_gram250_checked box27686_16_gram253_checked

private theorem box27686_16_gram254_run : box27686_16_gram248_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram248_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram248_right

private def box27686_16_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram248_right 0 0 1 7 (-91492429629099) false).map Grid.toRows)
private def box27686_16_gram254_left : Option (Grid 12) := box27686_16_gram254_leftRows.map Grid.ofRows
private theorem box27686_16_gram254_left_eq : splitChild? row27686Orientation.signs box27686_16_gram248_right 0 0 1 7 (-91492429629099) false = box27686_16_gram254_left := by decide +kernel

private def box27686_16_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram248_right 0 0 1 7 (-91492429629099) true).map Grid.toRows)
private def box27686_16_gram254_right : Option (Grid 12) := box27686_16_gram254_rightRows.map Grid.ofRows
private theorem box27686_16_gram254_right_eq : splitChild? row27686Orientation.signs box27686_16_gram248_right 0 0 1 7 (-91492429629099) true = box27686_16_gram254_right := by decide +kernel

private def box27686_16_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram254_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_16_gram255_run0 : Option (Grid 12) := box27686_16_gram255_run0Rows.map Grid.ofRows
private theorem box27686_16_gram255_run0_eq : (box27686_16_gram254_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_16_gram255_run0 := by decide +kernel

private theorem box27686_16_gram255_run : box27686_16_gram254_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_16_gram255_run0 :=
  box27686_16_gram255_run0_eq

private def box27686_16_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram255_run0 0 0 1 10 (45318166141760) false).map Grid.toRows)
private def box27686_16_gram255_left : Option (Grid 12) := box27686_16_gram255_leftRows.map Grid.ofRows
private theorem box27686_16_gram255_left_eq : splitChild? row27686Orientation.signs box27686_16_gram255_run0 0 0 1 10 (45318166141760) false = box27686_16_gram255_left := by decide +kernel

private def box27686_16_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram255_run0 0 0 1 10 (45318166141760) true).map Grid.toRows)
private def box27686_16_gram255_right : Option (Grid 12) := box27686_16_gram255_rightRows.map Grid.ofRows
private theorem box27686_16_gram255_right_eq : splitChild? row27686Orientation.signs box27686_16_gram255_run0 0 0 1 10 (45318166141760) true = box27686_16_gram255_right := by decide +kernel

private def box27686_16_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram255_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_16_gram256_run0 : Option (Grid 12) := box27686_16_gram256_run0Rows.map Grid.ofRows
private theorem box27686_16_gram256_run0_eq : (box27686_16_gram255_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_16_gram256_run0 := by decide +kernel

private theorem box27686_16_gram256_run : box27686_16_gram255_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_16_gram256_run0 :=
  box27686_16_gram256_run0_eq

private def box27686_16_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram256_run0 0 0 3 7 (3991214769448) false).map Grid.toRows)
private def box27686_16_gram256_left : Option (Grid 12) := box27686_16_gram256_leftRows.map Grid.ofRows
private theorem box27686_16_gram256_left_eq : splitChild? row27686Orientation.signs box27686_16_gram256_run0 0 0 3 7 (3991214769448) false = box27686_16_gram256_left := by decide +kernel

private def box27686_16_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram256_run0 0 0 3 7 (3991214769448) true).map Grid.toRows)
private def box27686_16_gram256_right : Option (Grid 12) := box27686_16_gram256_rightRows.map Grid.ofRows
private theorem box27686_16_gram256_right_eq : splitChild? row27686Orientation.signs box27686_16_gram256_run0 0 0 3 7 (3991214769448) true = box27686_16_gram256_right := by decide +kernel

private def box27686_16_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram256_left.bind (run row27686Orientation.signs 13 0x987387a1974191809840983084a78173807387a187a3a3717031))).map Grid.toRows)
private def box27686_16_gram257_run0 : Option (Grid 12) := box27686_16_gram257_run0Rows.map Grid.ofRows
private theorem box27686_16_gram257_run0_eq : (box27686_16_gram256_left.bind (run row27686Orientation.signs 13 0x987387a1974191809840983084a78173807387a187a3a3717031)) = box27686_16_gram257_run0 := by decide +kernel

private theorem box27686_16_gram257_run : box27686_16_gram256_left.bind (run row27686Orientation.signs 13 0x987387a1974191809840983084a78173807387a187a3a3717031) = box27686_16_gram257_run0 :=
  box27686_16_gram257_run0_eq

def box27686_16_gram257 : Tree 12 := .close 13 0x987387a1974191809840983084a78173807387a187a3a3717031
private theorem box27686_16_gram257_checked : box27686_16_gram257.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram256_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram257_run (by decide +kernel)

private def box27686_16_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram256_right.bind (run row27686Orientation.signs 9 0x874184909840983084a7807387a187a3a371))).map Grid.toRows)
private def box27686_16_gram258_run0 : Option (Grid 12) := box27686_16_gram258_run0Rows.map Grid.ofRows
private theorem box27686_16_gram258_run0_eq : (box27686_16_gram256_right.bind (run row27686Orientation.signs 9 0x874184909840983084a7807387a187a3a371)) = box27686_16_gram258_run0 := by decide +kernel

private theorem box27686_16_gram258_run : box27686_16_gram256_right.bind (run row27686Orientation.signs 9 0x874184909840983084a7807387a187a3a371) = box27686_16_gram258_run0 :=
  box27686_16_gram258_run0_eq

def box27686_16_gram258 : Tree 12 := .close 9 0x874184909840983084a7807387a187a3a371
private theorem box27686_16_gram258_checked : box27686_16_gram258.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram256_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram258_run (by decide +kernel)

def box27686_16_gram256 : Tree 12 := .split 1 0xa471 3 7 (3991214769448) box27686_16_gram257 box27686_16_gram258
private theorem box27686_16_gram256_checked : box27686_16_gram256.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram255_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram256_run box27686_16_gram256_left_eq box27686_16_gram256_right_eq box27686_16_gram257_checked box27686_16_gram258_checked

private def box27686_16_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram255_right.bind (run row27686Orientation.signs 15 0x87418490984084a784938173807387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_16_gram259_run0 : Option (Grid 12) := box27686_16_gram259_run0Rows.map Grid.ofRows
private theorem box27686_16_gram259_run0_eq : (box27686_16_gram255_right.bind (run row27686Orientation.signs 15 0x87418490984084a784938173807387a14371437587a375a154a1a471a371)) = box27686_16_gram259_run0 := by decide +kernel

private theorem box27686_16_gram259_run : box27686_16_gram255_right.bind (run row27686Orientation.signs 15 0x87418490984084a784938173807387a14371437587a375a154a1a471a371) = box27686_16_gram259_run0 :=
  box27686_16_gram259_run0_eq

def box27686_16_gram259 : Tree 12 := .close 15 0x87418490984084a784938173807387a14371437587a375a154a1a471a371
private theorem box27686_16_gram259_checked : box27686_16_gram259.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram255_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram259_run (by decide +kernel)

def box27686_16_gram255 : Tree 12 := .split 2 0x84717031 1 10 (45318166141760) box27686_16_gram256 box27686_16_gram259
private theorem box27686_16_gram255_checked : box27686_16_gram255.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram254_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram255_run box27686_16_gram255_left_eq box27686_16_gram255_right_eq box27686_16_gram256_checked box27686_16_gram259_checked

private def box27686_16_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram254_right.bind (run row27686Orientation.signs 26 0x81a78174849387a143918741849081909810809491749783807387a184719840983084a78173807387a187a3a4718471a3717031))).map Grid.toRows)
private def box27686_16_gram260_run0 : Option (Grid 12) := box27686_16_gram260_run0Rows.map Grid.ofRows
private theorem box27686_16_gram260_run0_eq : (box27686_16_gram254_right.bind (run row27686Orientation.signs 26 0x81a78174849387a143918741849081909810809491749783807387a184719840983084a78173807387a187a3a4718471a3717031)) = box27686_16_gram260_run0 := by decide +kernel

private theorem box27686_16_gram260_run : box27686_16_gram254_right.bind (run row27686Orientation.signs 26 0x81a78174849387a143918741849081909810809491749783807387a184719840983084a78173807387a187a3a4718471a3717031) = box27686_16_gram260_run0 :=
  box27686_16_gram260_run0_eq

def box27686_16_gram260 : Tree 12 := .close 26 0x81a78174849387a143918741849081909810809491749783807387a184719840983084a78173807387a187a3a4718471a3717031
private theorem box27686_16_gram260_checked : box27686_16_gram260.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram254_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram260_run (by decide +kernel)

def box27686_16_gram254 : Tree 12 := .split 0 0x0 1 7 (-91492429629099) box27686_16_gram255 box27686_16_gram260
private theorem box27686_16_gram254_checked : box27686_16_gram254.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram248_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram254_run box27686_16_gram254_left_eq box27686_16_gram254_right_eq box27686_16_gram255_checked box27686_16_gram260_checked

def box27686_16_gram248 : Tree 12 := .split 0 0x0 3 7 (-7946248382199) box27686_16_gram249 box27686_16_gram254
private theorem box27686_16_gram248_checked : box27686_16_gram248.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram247_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram248_run box27686_16_gram248_left_eq box27686_16_gram248_right_eq box27686_16_gram249_checked box27686_16_gram254_checked

private theorem box27686_16_gram261_run : box27686_16_gram247_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram247_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram247_right

private def box27686_16_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram247_right 0 0 3 7 (-7946248382199) false).map Grid.toRows)
private def box27686_16_gram261_left : Option (Grid 12) := box27686_16_gram261_leftRows.map Grid.ofRows
private theorem box27686_16_gram261_left_eq : splitChild? row27686Orientation.signs box27686_16_gram247_right 0 0 3 7 (-7946248382199) false = box27686_16_gram261_left := by decide +kernel

private def box27686_16_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram247_right 0 0 3 7 (-7946248382199) true).map Grid.toRows)
private def box27686_16_gram261_right : Option (Grid 12) := box27686_16_gram261_rightRows.map Grid.ofRows
private theorem box27686_16_gram261_right_eq : splitChild? row27686Orientation.signs box27686_16_gram247_right 0 0 3 7 (-7946248382199) true = box27686_16_gram261_right := by decide +kernel

private theorem box27686_16_gram262_run : box27686_16_gram261_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram261_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram261_left

private def box27686_16_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram261_left 0 0 1 10 (91492429629098) false).map Grid.toRows)
private def box27686_16_gram262_left : Option (Grid 12) := box27686_16_gram262_leftRows.map Grid.ofRows
private theorem box27686_16_gram262_left_eq : splitChild? row27686Orientation.signs box27686_16_gram261_left 0 0 1 10 (91492429629098) false = box27686_16_gram262_left := by decide +kernel

private def box27686_16_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram261_left 0 0 1 10 (91492429629098) true).map Grid.toRows)
private def box27686_16_gram262_right : Option (Grid 12) := box27686_16_gram262_rightRows.map Grid.ofRows
private theorem box27686_16_gram262_right_eq : splitChild? row27686Orientation.signs box27686_16_gram261_left 0 0 1 10 (91492429629098) true = box27686_16_gram262_right := by decide +kernel

private def box27686_16_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram262_left.bind (run row27686Orientation.signs 6 0x437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_16_gram263_run0 : Option (Grid 12) := box27686_16_gram263_run0Rows.map Grid.ofRows
private theorem box27686_16_gram263_run0_eq : (box27686_16_gram262_left.bind (run row27686Orientation.signs 6 0x437587a375a154a1a471a371)) = box27686_16_gram263_run0 := by decide +kernel

private theorem box27686_16_gram263_run : box27686_16_gram262_left.bind (run row27686Orientation.signs 6 0x437587a375a154a1a471a371) = box27686_16_gram263_run0 :=
  box27686_16_gram263_run0_eq

private def box27686_16_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram263_run0 0 0 1 7 (-91492429629099) false).map Grid.toRows)
private def box27686_16_gram263_left : Option (Grid 12) := box27686_16_gram263_leftRows.map Grid.ofRows
private theorem box27686_16_gram263_left_eq : splitChild? row27686Orientation.signs box27686_16_gram263_run0 0 0 1 7 (-91492429629099) false = box27686_16_gram263_left := by decide +kernel

private def box27686_16_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram263_run0 0 0 1 7 (-91492429629099) true).map Grid.toRows)
private def box27686_16_gram263_right : Option (Grid 12) := box27686_16_gram263_rightRows.map Grid.ofRows
private theorem box27686_16_gram263_right_eq : splitChild? row27686Orientation.signs box27686_16_gram263_run0 0 0 1 7 (-91492429629099) true = box27686_16_gram263_right := by decide +kernel

private def box27686_16_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram263_left.bind (run row27686Orientation.signs 10 0x817484939810807387a187a39143a37143717031))).map Grid.toRows)
private def box27686_16_gram264_run0 : Option (Grid 12) := box27686_16_gram264_run0Rows.map Grid.ofRows
private theorem box27686_16_gram264_run0_eq : (box27686_16_gram263_left.bind (run row27686Orientation.signs 10 0x817484939810807387a187a39143a37143717031)) = box27686_16_gram264_run0 := by decide +kernel

private theorem box27686_16_gram264_run : box27686_16_gram263_left.bind (run row27686Orientation.signs 10 0x817484939810807387a187a39143a37143717031) = box27686_16_gram264_run0 :=
  box27686_16_gram264_run0_eq

def box27686_16_gram264 : Tree 12 := .close 10 0x817484939810807387a187a39143a37143717031
private theorem box27686_16_gram264_checked : box27686_16_gram264.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram263_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram264_run (by decide +kernel)

private def box27686_16_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram263_right.bind (run row27686Orientation.signs 22 0x8174849387a1437171848174849387a19840981081738073703287a184a1849384738173914387a1a4714371))).map Grid.toRows)
private def box27686_16_gram265_run0 : Option (Grid 12) := box27686_16_gram265_run0Rows.map Grid.ofRows
private theorem box27686_16_gram265_run0_eq : (box27686_16_gram263_right.bind (run row27686Orientation.signs 22 0x8174849387a1437171848174849387a19840981081738073703287a184a1849384738173914387a1a4714371)) = box27686_16_gram265_run0 := by decide +kernel

private theorem box27686_16_gram265_run : box27686_16_gram263_right.bind (run row27686Orientation.signs 22 0x8174849387a1437171848174849387a19840981081738073703287a184a1849384738173914387a1a4714371) = box27686_16_gram265_run0 :=
  box27686_16_gram265_run0_eq

def box27686_16_gram265 : Tree 12 := .close 22 0x8174849387a1437171848174849387a19840981081738073703287a184a1849384738173914387a1a4714371
private theorem box27686_16_gram265_checked : box27686_16_gram265.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram263_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram265_run (by decide +kernel)

def box27686_16_gram263 : Tree 12 := .split 6 0x437587a375a154a1a471a371 1 7 (-91492429629099) box27686_16_gram264 box27686_16_gram265
private theorem box27686_16_gram263_checked : box27686_16_gram263.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram262_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram263_run box27686_16_gram263_left_eq box27686_16_gram263_right_eq box27686_16_gram264_checked box27686_16_gram265_checked

private def box27686_16_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram262_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_16_gram266_run0 : Option (Grid 12) := box27686_16_gram266_run0Rows.map Grid.ofRows
private theorem box27686_16_gram266_run0_eq : (box27686_16_gram262_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_16_gram266_run0 := by decide +kernel

private theorem box27686_16_gram266_run : box27686_16_gram262_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_16_gram266_run0 :=
  box27686_16_gram266_run0_eq

private def box27686_16_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram266_run0 0 0 1 7 (-91492429629099) false).map Grid.toRows)
private def box27686_16_gram266_left : Option (Grid 12) := box27686_16_gram266_leftRows.map Grid.ofRows
private theorem box27686_16_gram266_left_eq : splitChild? row27686Orientation.signs box27686_16_gram266_run0 0 0 1 7 (-91492429629099) false = box27686_16_gram266_left := by decide +kernel

private def box27686_16_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram266_run0 0 0 1 7 (-91492429629099) true).map Grid.toRows)
private def box27686_16_gram266_right : Option (Grid 12) := box27686_16_gram266_rightRows.map Grid.ofRows
private theorem box27686_16_gram266_right_eq : splitChild? row27686Orientation.signs box27686_16_gram266_run0 0 0 1 7 (-91492429629099) true = box27686_16_gram266_right := by decide +kernel

private def box27686_16_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram266_left.bind (run row27686Orientation.signs 8 0x809197419140a34140319143a4714371))).map Grid.toRows)
private def box27686_16_gram267_run0 : Option (Grid 12) := box27686_16_gram267_run0Rows.map Grid.ofRows
private theorem box27686_16_gram267_run0_eq : (box27686_16_gram266_left.bind (run row27686Orientation.signs 8 0x809197419140a34140319143a4714371)) = box27686_16_gram267_run0 := by decide +kernel

private theorem box27686_16_gram267_run : box27686_16_gram266_left.bind (run row27686Orientation.signs 8 0x809197419140a34140319143a4714371) = box27686_16_gram267_run0 :=
  box27686_16_gram267_run0_eq

private def box27686_16_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram267_run0 0 0 3 7 (-19883711533846) false).map Grid.toRows)
private def box27686_16_gram267_left : Option (Grid 12) := box27686_16_gram267_leftRows.map Grid.ofRows
private theorem box27686_16_gram267_left_eq : splitChild? row27686Orientation.signs box27686_16_gram267_run0 0 0 3 7 (-19883711533846) false = box27686_16_gram267_left := by decide +kernel

private def box27686_16_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram267_run0 0 0 3 7 (-19883711533846) true).map Grid.toRows)
private def box27686_16_gram267_right : Option (Grid 12) := box27686_16_gram267_rightRows.map Grid.ofRows
private theorem box27686_16_gram267_right_eq : splitChild? row27686Orientation.signs box27686_16_gram267_run0 0 0 3 7 (-19883711533846) true = box27686_16_gram267_right := by decide +kernel

private def box27686_16_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram267_left.bind (run row27686Orientation.signs 25 0x81a7a1877184817487a38793a371974073a8a3877094879384939783987387a198714031974087a39143a371437197317031))).map Grid.toRows)
private def box27686_16_gram268_run0 : Option (Grid 12) := box27686_16_gram268_run0Rows.map Grid.ofRows
private theorem box27686_16_gram268_run0_eq : (box27686_16_gram267_left.bind (run row27686Orientation.signs 25 0x81a7a1877184817487a38793a371974073a8a3877094879384939783987387a198714031974087a39143a371437197317031)) = box27686_16_gram268_run0 := by decide +kernel

private theorem box27686_16_gram268_run : box27686_16_gram267_left.bind (run row27686Orientation.signs 25 0x81a7a1877184817487a38793a371974073a8a3877094879384939783987387a198714031974087a39143a371437197317031) = box27686_16_gram268_run0 :=
  box27686_16_gram268_run0_eq

def box27686_16_gram268 : Tree 12 := .close 25 0x81a7a1877184817487a38793a371974073a8a3877094879384939783987387a198714031974087a39143a371437197317031
private theorem box27686_16_gram268_checked : box27686_16_gram268.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram267_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram268_run (by decide +kernel)

private def box27686_16_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram267_right.bind (run row27686Orientation.signs 32 0x10838173807387a1873180317031813071a881a771948793978391738173807387a18091874197319810917484939783817387a198108173807387a187a37031))).map Grid.toRows)
private def box27686_16_gram269_run0 : Option (Grid 12) := box27686_16_gram269_run0Rows.map Grid.ofRows
private theorem box27686_16_gram269_run0_eq : (box27686_16_gram267_right.bind (run row27686Orientation.signs 32 0x10838173807387a1873180317031813071a881a771948793978391738173807387a18091874197319810917484939783817387a198108173807387a187a37031)) = box27686_16_gram269_run0 := by decide +kernel

private theorem box27686_16_gram269_run : box27686_16_gram267_right.bind (run row27686Orientation.signs 32 0x10838173807387a1873180317031813071a881a771948793978391738173807387a18091874197319810917484939783817387a198108173807387a187a37031) = box27686_16_gram269_run0 :=
  box27686_16_gram269_run0_eq

def box27686_16_gram269 : Tree 12 := .close 32 0x10838173807387a1873180317031813071a881a771948793978391738173807387a18091874197319810917484939783817387a198108173807387a187a37031
private theorem box27686_16_gram269_checked : box27686_16_gram269.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram267_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram269_run (by decide +kernel)

def box27686_16_gram267 : Tree 12 := .split 8 0x809197419140a34140319143a4714371 3 7 (-19883711533846) box27686_16_gram268 box27686_16_gram269
private theorem box27686_16_gram267_checked : box27686_16_gram267.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram266_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram267_run box27686_16_gram267_left_eq box27686_16_gram267_right_eq box27686_16_gram268_checked box27686_16_gram269_checked

private def box27686_16_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram266_right.bind (run row27686Orientation.signs 9 0x87a19831327087a3914375a1a37143717031))).map Grid.toRows)
private def box27686_16_gram270_run0 : Option (Grid 12) := box27686_16_gram270_run0Rows.map Grid.ofRows
private theorem box27686_16_gram270_run0_eq : (box27686_16_gram266_right.bind (run row27686Orientation.signs 9 0x87a19831327087a3914375a1a37143717031)) = box27686_16_gram270_run0 := by decide +kernel

private theorem box27686_16_gram270_run : box27686_16_gram266_right.bind (run row27686Orientation.signs 9 0x87a19831327087a3914375a1a37143717031) = box27686_16_gram270_run0 :=
  box27686_16_gram270_run0_eq

private def box27686_16_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram270_run0 0 0 3 7 (-19883711533846) false).map Grid.toRows)
private def box27686_16_gram270_left : Option (Grid 12) := box27686_16_gram270_leftRows.map Grid.ofRows
private theorem box27686_16_gram270_left_eq : splitChild? row27686Orientation.signs box27686_16_gram270_run0 0 0 3 7 (-19883711533846) false = box27686_16_gram270_left := by decide +kernel

private def box27686_16_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram270_run0 0 0 3 7 (-19883711533846) true).map Grid.toRows)
private def box27686_16_gram270_right : Option (Grid 12) := box27686_16_gram270_rightRows.map Grid.ofRows
private theorem box27686_16_gram270_right_eq : splitChild? row27686Orientation.signs box27686_16_gram270_run0 0 0 3 7 (-19883711533846) true = box27686_16_gram270_right := by decide +kernel

private def box27686_16_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram270_left.bind (run row27686Orientation.signs 32 0xb398b198b79470949783908398738073703287a180919741914032109174b193978390839873817321738073703287a1809197418741914021303210b398917497839083987381732173807387a18091974187419140213032109174978390838173217387a180918741984091402130321091749783908381732173807387a18471974187418041984021303210817321738073703287a184718741817387a18471874121303210817387a187418173217387a187412130321084938173217387a1984021303210849381732173807387a1847140319840213032108493847381732173807370324371))).map Grid.toRows)
private def box27686_16_gram271_run0 : Option (Grid 12) := box27686_16_gram271_run0Rows.map Grid.ofRows
private theorem box27686_16_gram271_run0_eq : (box27686_16_gram270_left.bind (run row27686Orientation.signs 32 0xb398b198b79470949783908398738073703287a180919741914032109174b193978390839873817321738073703287a1809197418741914021303210b398917497839083987381732173807387a18091974187419140213032109174978390838173217387a180918741984091402130321091749783908381732173807387a18471974187418041984021303210817321738073703287a184718741817387a18471874121303210817387a187418173217387a187412130321084938173217387a1984021303210849381732173807387a1847140319840213032108493847381732173807370324371)) = box27686_16_gram271_run0 := by decide +kernel

private def box27686_16_gram271_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram271_run0.bind (run row27686Orientation.signs 32 0xb398b198b79470949783908398738073703287a180919741914032109174b193978390839873817321738073703287a1809197418741914021303210b398917497839083987381732173807387a18091974187419140213032109174978390838173217387a180918741984091402130321091749783908381732173807387a18471974187418041984021303210817321738073703287a184718741817387a184718741213032108173))).map Grid.toRows)
private def box27686_16_gram271_run32 : Option (Grid 12) := box27686_16_gram271_run32Rows.map Grid.ofRows
private theorem box27686_16_gram271_run32_eq : (box27686_16_gram271_run0.bind (run row27686Orientation.signs 32 0xb398b198b79470949783908398738073703287a180919741914032109174b193978390839873817321738073703287a1809197418741914021303210b398917497839083987381732173807387a18091974187419140213032109174978390838173217387a180918741984091402130321091749783908381732173807387a18471974187418041984021303210817321738073703287a184718741817387a184718741213032108173)) = box27686_16_gram271_run32 := by decide +kernel

private def box27686_16_gram271_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram271_run32.bind (run row27686Orientation.signs 32 0xb398b198b79470949783908398738073703287a180919741914032109174b193978390839873817321738073703287a1809197418741914021303210b398917497839083987381732173807387a18091974187419140213032109174978390838173217387a180918741))).map Grid.toRows)
private def box27686_16_gram271_run64 : Option (Grid 12) := box27686_16_gram271_run64Rows.map Grid.ofRows
private theorem box27686_16_gram271_run64_eq : (box27686_16_gram271_run32.bind (run row27686Orientation.signs 32 0xb398b198b79470949783908398738073703287a180919741914032109174b193978390839873817321738073703287a1809197418741914021303210b398917497839083987381732173807387a18091974187419140213032109174978390838173217387a180918741)) = box27686_16_gram271_run64 := by decide +kernel

private def box27686_16_gram271_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram271_run64.bind (run row27686Orientation.signs 21 0xb398b198b79470949783908398738073703287a180919741914032109174b19397839083987381732173))).map Grid.toRows)
private def box27686_16_gram271_run96 : Option (Grid 12) := box27686_16_gram271_run96Rows.map Grid.ofRows
private theorem box27686_16_gram271_run96_eq : (box27686_16_gram271_run64.bind (run row27686Orientation.signs 21 0xb398b198b79470949783908398738073703287a180919741914032109174b19397839083987381732173)) = box27686_16_gram271_run96 := by decide +kernel

private theorem box27686_16_gram271_run : box27686_16_gram270_left.bind (run row27686Orientation.signs 117 0xb398b198b79470949783908398738073703287a180919741914032109174b193978390839873817321738073703287a1809197418741914021303210b398917497839083987381732173807387a18091974187419140213032109174978390838173217387a180918741984091402130321091749783908381732173807387a18471974187418041984021303210817321738073703287a184718741817387a18471874121303210817387a187418173217387a187412130321084938173217387a1984021303210849381732173807387a1847140319840213032108493847381732173807370324371) = box27686_16_gram271_run96 :=
  run_from_eq row27686Orientation.signs 32 85 0xb398b198b79470949783908398738073703287a180919741914032109174b193978390839873817321738073703287a1809197418741914021303210b398917497839083987381732173807387a18091974187419140213032109174978390838173217387a180918741984091402130321091749783908381732173807387a18471974187418041984021303210817321738073703287a184718741817387a18471874121303210817387a187418173217387a187412130321084938173217387a1984021303210849381732173807387a1847140319840213032108493847381732173807370324371 box27686_16_gram271_run0_eq (run_from_eq row27686Orientation.signs 32 53 0xb398b198b79470949783908398738073703287a180919741914032109174b193978390839873817321738073703287a1809197418741914021303210b398917497839083987381732173807387a18091974187419140213032109174978390838173217387a180918741984091402130321091749783908381732173807387a18471974187418041984021303210817321738073703287a184718741817387a184718741213032108173 box27686_16_gram271_run32_eq (run_from_eq row27686Orientation.signs 32 21 0xb398b198b79470949783908398738073703287a180919741914032109174b193978390839873817321738073703287a1809197418741914021303210b398917497839083987381732173807387a18091974187419140213032109174978390838173217387a180918741 box27686_16_gram271_run64_eq (box27686_16_gram271_run96_eq)))

private def box27686_16_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram271_run96 0 0 1 7 (-79948863757265) false).map Grid.toRows)
private def box27686_16_gram271_left : Option (Grid 12) := box27686_16_gram271_leftRows.map Grid.ofRows
private theorem box27686_16_gram271_left_eq : splitChild? row27686Orientation.signs box27686_16_gram271_run96 0 0 1 7 (-79948863757265) false = box27686_16_gram271_left := by decide +kernel

private def box27686_16_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram271_run96 0 0 1 7 (-79948863757265) true).map Grid.toRows)
private def box27686_16_gram271_right : Option (Grid 12) := box27686_16_gram271_rightRows.map Grid.ofRows
private theorem box27686_16_gram271_right_eq : splitChild? row27686Orientation.signs box27686_16_gram271_run96 0 0 1 7 (-79948863757265) true = box27686_16_gram271_right := by decide +kernel

private def box27686_16_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram271_left.bind (run row27686Orientation.signs 12 0x41a884a7a487a1848174849387a1a481a471847143718741))).map Grid.toRows)
private def box27686_16_gram272_run0 : Option (Grid 12) := box27686_16_gram272_run0Rows.map Grid.ofRows
private theorem box27686_16_gram272_run0_eq : (box27686_16_gram271_left.bind (run row27686Orientation.signs 12 0x41a884a7a487a1848174849387a1a481a471847143718741)) = box27686_16_gram272_run0 := by decide +kernel

private theorem box27686_16_gram272_run : box27686_16_gram271_left.bind (run row27686Orientation.signs 12 0x41a884a7a487a1848174849387a1a481a471847143718741) = box27686_16_gram272_run0 :=
  box27686_16_gram272_run0_eq

def box27686_16_gram272 : Tree 12 := .close 12 0x41a884a7a487a1848174849387a1a481a471847143718741
private theorem box27686_16_gram272_checked : box27686_16_gram272.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram271_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram272_run (by decide +kernel)

private def box27686_16_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram271_right.bind (run row27686Orientation.signs 18 0xb753b352b732b532b7813210b398b198b2659873b5735273217387a175a1b78153719740))).map Grid.toRows)
private def box27686_16_gram273_run0 : Option (Grid 12) := box27686_16_gram273_run0Rows.map Grid.ofRows
private theorem box27686_16_gram273_run0_eq : (box27686_16_gram271_right.bind (run row27686Orientation.signs 18 0xb753b352b732b532b7813210b398b198b2659873b5735273217387a175a1b78153719740)) = box27686_16_gram273_run0 := by decide +kernel

private theorem box27686_16_gram273_run : box27686_16_gram271_right.bind (run row27686Orientation.signs 18 0xb753b352b732b532b7813210b398b198b2659873b5735273217387a175a1b78153719740) = box27686_16_gram273_run0 :=
  box27686_16_gram273_run0_eq

def box27686_16_gram273 : Tree 12 := .close 18 0xb753b352b732b532b7813210b398b198b2659873b5735273217387a175a1b78153719740
private theorem box27686_16_gram273_checked : box27686_16_gram273.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram271_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram273_run (by decide +kernel)

def box27686_16_gram271 : Tree 12 := .split 117 0xb398b198b79470949783908398738073703287a180919741914032109174b193978390839873817321738073703287a1809197418741914021303210b398917497839083987381732173807387a18091974187419140213032109174978390838173217387a180918741984091402130321091749783908381732173807387a18471974187418041984021303210817321738073703287a184718741817387a18471874121303210817387a187418173217387a187412130321084938173217387a1984021303210849381732173807387a1847140319840213032108493847381732173807370324371 1 7 (-79948863757265) box27686_16_gram272 box27686_16_gram273
private theorem box27686_16_gram271_checked : box27686_16_gram271.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram270_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram271_run box27686_16_gram271_left_eq box27686_16_gram271_right_eq box27686_16_gram272_checked box27686_16_gram273_checked

private def box27686_16_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram270_right.bind (run row27686Orientation.signs 32 0xb273b763b753b562b35263527632321063b996b8b39852b6b2659873b573b27352732173765387a1b781874197318621823021306320321063b9b398b1989174b193978398738273817321736072615287a180918741973121303210b398b79470949174978390839873527391738173217387a180918741973132108173217387a1874121303210917497838173217387a1847187418493817387a184719840213032108493817321738073703287a1847153712130321075a3847381732173a3712130))).map Grid.toRows)
private def box27686_16_gram274_run0 : Option (Grid 12) := box27686_16_gram274_run0Rows.map Grid.ofRows
private theorem box27686_16_gram274_run0_eq : (box27686_16_gram270_right.bind (run row27686Orientation.signs 32 0xb273b763b753b562b35263527632321063b996b8b39852b6b2659873b573b27352732173765387a1b781874197318621823021306320321063b9b398b1989174b193978398738273817321736072615287a180918741973121303210b398b79470949174978390839873527391738173217387a180918741973132108173217387a1874121303210917497838173217387a1847187418493817387a184719840213032108493817321738073703287a1847153712130321075a3847381732173a3712130)) = box27686_16_gram274_run0 := by decide +kernel

private def box27686_16_gram274_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram274_run0.bind (run row27686Orientation.signs 32 0xb273b763b753b562b35263527632321063b996b8b39852b6b2659873b573b27352732173765387a1b781874197318621823021306320321063b9b398b1989174b193978398738273817321736072615287a180918741973121303210b398b79470949174978390839873527391738173217387a180918741973132108173217387a18741))).map Grid.toRows)
private def box27686_16_gram274_run32 : Option (Grid 12) := box27686_16_gram274_run32Rows.map Grid.ofRows
private theorem box27686_16_gram274_run32_eq : (box27686_16_gram274_run0.bind (run row27686Orientation.signs 32 0xb273b763b753b562b35263527632321063b996b8b39852b6b2659873b573b27352732173765387a1b781874197318621823021306320321063b9b398b1989174b193978398738273817321736072615287a180918741973121303210b398b79470949174978390839873527391738173217387a180918741973132108173217387a18741)) = box27686_16_gram274_run32 := by decide +kernel

private def box27686_16_gram274_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram274_run32.bind (run row27686Orientation.signs 32 0xb273b763b753b562b35263527632321063b996b8b39852b6b2659873b573b27352732173765387a1b781874197318621823021306320321063b9b398b1989174b1939783))).map Grid.toRows)
private def box27686_16_gram274_run64 : Option (Grid 12) := box27686_16_gram274_run64Rows.map Grid.ofRows
private theorem box27686_16_gram274_run64_eq : (box27686_16_gram274_run32.bind (run row27686Orientation.signs 32 0xb273b763b753b562b35263527632321063b996b8b39852b6b2659873b573b27352732173765387a1b781874197318621823021306320321063b9b398b1989174b1939783)) = box27686_16_gram274_run64 := by decide +kernel

private def box27686_16_gram274_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram274_run64.bind (run row27686Orientation.signs 2 0xb273b763))).map Grid.toRows)
private def box27686_16_gram274_run96 : Option (Grid 12) := box27686_16_gram274_run96Rows.map Grid.ofRows
private theorem box27686_16_gram274_run96_eq : (box27686_16_gram274_run64.bind (run row27686Orientation.signs 2 0xb273b763)) = box27686_16_gram274_run96 := by decide +kernel

private theorem box27686_16_gram274_run : box27686_16_gram270_right.bind (run row27686Orientation.signs 98 0xb273b763b753b562b35263527632321063b996b8b39852b6b2659873b573b27352732173765387a1b781874197318621823021306320321063b9b398b1989174b193978398738273817321736072615287a180918741973121303210b398b79470949174978390839873527391738173217387a180918741973132108173217387a1874121303210917497838173217387a1847187418493817387a184719840213032108493817321738073703287a1847153712130321075a3847381732173a3712130) = box27686_16_gram274_run96 :=
  run_from_eq row27686Orientation.signs 32 66 0xb273b763b753b562b35263527632321063b996b8b39852b6b2659873b573b27352732173765387a1b781874197318621823021306320321063b9b398b1989174b193978398738273817321736072615287a180918741973121303210b398b79470949174978390839873527391738173217387a180918741973132108173217387a1874121303210917497838173217387a1847187418493817387a184719840213032108493817321738073703287a1847153712130321075a3847381732173a3712130 box27686_16_gram274_run0_eq (run_from_eq row27686Orientation.signs 32 34 0xb273b763b753b562b35263527632321063b996b8b39852b6b2659873b573b27352732173765387a1b781874197318621823021306320321063b9b398b1989174b193978398738273817321736072615287a180918741973121303210b398b79470949174978390839873527391738173217387a180918741973132108173217387a18741 box27686_16_gram274_run32_eq (run_from_eq row27686Orientation.signs 32 2 0xb273b763b753b562b35263527632321063b996b8b39852b6b2659873b573b27352732173765387a1b781874197318621823021306320321063b9b398b1989174b1939783 box27686_16_gram274_run64_eq (box27686_16_gram274_run96_eq)))

def box27686_16_gram274 : Tree 12 := .close 98 0xb273b763b753b562b35263527632321063b996b8b39852b6b2659873b573b27352732173765387a1b781874197318621823021306320321063b9b398b1989174b193978398738273817321736072615287a180918741973121303210b398b79470949174978390839873527391738173217387a180918741973132108173217387a1874121303210917497838173217387a1847187418493817387a184719840213032108493817321738073703287a1847153712130321075a3847381732173a3712130
private theorem box27686_16_gram274_checked : box27686_16_gram274.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram270_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram274_run (by decide +kernel)

def box27686_16_gram270 : Tree 12 := .split 9 0x87a19831327087a3914375a1a37143717031 3 7 (-19883711533846) box27686_16_gram271 box27686_16_gram274
private theorem box27686_16_gram270_checked : box27686_16_gram270.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram266_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram270_run box27686_16_gram270_left_eq box27686_16_gram270_right_eq box27686_16_gram271_checked box27686_16_gram274_checked

def box27686_16_gram266 : Tree 12 := .split 4 0x437575a154a1a471 1 7 (-91492429629099) box27686_16_gram267 box27686_16_gram270
private theorem box27686_16_gram266_checked : box27686_16_gram266.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram262_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram266_run box27686_16_gram266_left_eq box27686_16_gram266_right_eq box27686_16_gram267_checked box27686_16_gram270_checked

def box27686_16_gram262 : Tree 12 := .split 0 0x0 1 10 (91492429629098) box27686_16_gram263 box27686_16_gram266
private theorem box27686_16_gram262_checked : box27686_16_gram262.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram261_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram262_run box27686_16_gram262_left_eq box27686_16_gram262_right_eq box27686_16_gram263_checked box27686_16_gram266_checked

private theorem box27686_16_gram275_run : box27686_16_gram261_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram261_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram261_right

private def box27686_16_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram261_right 0 0 1 10 (91492429629098) false).map Grid.toRows)
private def box27686_16_gram275_left : Option (Grid 12) := box27686_16_gram275_leftRows.map Grid.ofRows
private theorem box27686_16_gram275_left_eq : splitChild? row27686Orientation.signs box27686_16_gram261_right 0 0 1 10 (91492429629098) false = box27686_16_gram275_left := by decide +kernel

private def box27686_16_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram261_right 0 0 1 10 (91492429629098) true).map Grid.toRows)
private def box27686_16_gram275_right : Option (Grid 12) := box27686_16_gram275_rightRows.map Grid.ofRows
private theorem box27686_16_gram275_right_eq : splitChild? row27686Orientation.signs box27686_16_gram261_right 0 0 1 10 (91492429629098) true = box27686_16_gram275_right := by decide +kernel

private def box27686_16_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram275_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_16_gram276_run0 : Option (Grid 12) := box27686_16_gram276_run0Rows.map Grid.ofRows
private theorem box27686_16_gram276_run0_eq : (box27686_16_gram275_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_16_gram276_run0 := by decide +kernel

private theorem box27686_16_gram276_run : box27686_16_gram275_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_16_gram276_run0 :=
  box27686_16_gram276_run0_eq

private def box27686_16_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram276_run0 0 0 1 7 (-91492429629099) false).map Grid.toRows)
private def box27686_16_gram276_left : Option (Grid 12) := box27686_16_gram276_leftRows.map Grid.ofRows
private theorem box27686_16_gram276_left_eq : splitChild? row27686Orientation.signs box27686_16_gram276_run0 0 0 1 7 (-91492429629099) false = box27686_16_gram276_left := by decide +kernel

private def box27686_16_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram276_run0 0 0 1 7 (-91492429629099) true).map Grid.toRows)
private def box27686_16_gram276_right : Option (Grid 12) := box27686_16_gram276_rightRows.map Grid.ofRows
private theorem box27686_16_gram276_right_eq : splitChild? row27686Orientation.signs box27686_16_gram276_run0 0 0 1 7 (-91492429629099) true = box27686_16_gram276_right := by decide +kernel

private def box27686_16_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram276_left.bind (run row27686Orientation.signs 14 0x9174978387a19741918098108173807387a187a39143a37143717031))).map Grid.toRows)
private def box27686_16_gram277_run0 : Option (Grid 12) := box27686_16_gram277_run0Rows.map Grid.ofRows
private theorem box27686_16_gram277_run0_eq : (box27686_16_gram276_left.bind (run row27686Orientation.signs 14 0x9174978387a19741918098108173807387a187a39143a37143717031)) = box27686_16_gram277_run0 := by decide +kernel

private theorem box27686_16_gram277_run : box27686_16_gram276_left.bind (run row27686Orientation.signs 14 0x9174978387a19741918098108173807387a187a39143a37143717031) = box27686_16_gram277_run0 :=
  box27686_16_gram277_run0_eq

def box27686_16_gram277 : Tree 12 := .close 14 0x9174978387a19741918098108173807387a187a39143a37143717031
private theorem box27686_16_gram277_checked : box27686_16_gram277.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram276_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram277_run (by decide +kernel)

private def box27686_16_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram276_right.bind (run row27686Orientation.signs 31 0x7193978387a17391973181909810917497839083917387a1809197319810917497838173807387a1981081738073914387a14371437587a375a1a3717031))).map Grid.toRows)
private def box27686_16_gram278_run0 : Option (Grid 12) := box27686_16_gram278_run0Rows.map Grid.ofRows
private theorem box27686_16_gram278_run0_eq : (box27686_16_gram276_right.bind (run row27686Orientation.signs 31 0x7193978387a17391973181909810917497839083917387a1809197319810917497838173807387a1981081738073914387a14371437587a375a1a3717031)) = box27686_16_gram278_run0 := by decide +kernel

private theorem box27686_16_gram278_run : box27686_16_gram276_right.bind (run row27686Orientation.signs 31 0x7193978387a17391973181909810917497839083917387a1809197319810917497838173807387a1981081738073914387a14371437587a375a1a3717031) = box27686_16_gram278_run0 :=
  box27686_16_gram278_run0_eq

def box27686_16_gram278 : Tree 12 := .close 31 0x7193978387a17391973181909810917497839083917387a1809197319810917497838173807387a1981081738073914387a14371437587a375a1a3717031
private theorem box27686_16_gram278_checked : box27686_16_gram278.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram276_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram278_run (by decide +kernel)

def box27686_16_gram276 : Tree 12 := .split 4 0x437575a154a1a471 1 7 (-91492429629099) box27686_16_gram277 box27686_16_gram278
private theorem box27686_16_gram276_checked : box27686_16_gram276.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram275_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram276_run box27686_16_gram276_left_eq box27686_16_gram276_right_eq box27686_16_gram277_checked box27686_16_gram278_checked

private def box27686_16_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram275_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_16_gram279_run0 : Option (Grid 12) := box27686_16_gram279_run0Rows.map Grid.ofRows
private theorem box27686_16_gram279_run0_eq : (box27686_16_gram275_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_16_gram279_run0 := by decide +kernel

private theorem box27686_16_gram279_run : box27686_16_gram275_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_16_gram279_run0 :=
  box27686_16_gram279_run0_eq

private def box27686_16_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram279_run0 0 0 1 7 (-91492429629099) false).map Grid.toRows)
private def box27686_16_gram279_left : Option (Grid 12) := box27686_16_gram279_leftRows.map Grid.ofRows
private theorem box27686_16_gram279_left_eq : splitChild? row27686Orientation.signs box27686_16_gram279_run0 0 0 1 7 (-91492429629099) false = box27686_16_gram279_left := by decide +kernel

private def box27686_16_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram279_run0 0 0 1 7 (-91492429629099) true).map Grid.toRows)
private def box27686_16_gram279_right : Option (Grid 12) := box27686_16_gram279_rightRows.map Grid.ofRows
private theorem box27686_16_gram279_right_eq : splitChild? row27686Orientation.signs box27686_16_gram279_run0 0 0 1 7 (-91492429629099) true = box27686_16_gram279_right := by decide +kernel

private def box27686_16_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram279_left.bind (run row27686Orientation.signs 2 0x91434371))).map Grid.toRows)
private def box27686_16_gram280_run0 : Option (Grid 12) := box27686_16_gram280_run0Rows.map Grid.ofRows
private theorem box27686_16_gram280_run0_eq : (box27686_16_gram279_left.bind (run row27686Orientation.signs 2 0x91434371)) = box27686_16_gram280_run0 := by decide +kernel

private theorem box27686_16_gram280_run : box27686_16_gram279_left.bind (run row27686Orientation.signs 2 0x91434371) = box27686_16_gram280_run0 :=
  box27686_16_gram280_run0_eq

private def box27686_16_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram280_run0 0 0 3 7 (3991214769448) false).map Grid.toRows)
private def box27686_16_gram280_left : Option (Grid 12) := box27686_16_gram280_leftRows.map Grid.ofRows
private theorem box27686_16_gram280_left_eq : splitChild? row27686Orientation.signs box27686_16_gram280_run0 0 0 3 7 (3991214769448) false = box27686_16_gram280_left := by decide +kernel

private def box27686_16_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram280_run0 0 0 3 7 (3991214769448) true).map Grid.toRows)
private def box27686_16_gram280_right : Option (Grid 12) := box27686_16_gram280_rightRows.map Grid.ofRows
private theorem box27686_16_gram280_right_eq : splitChild? row27686Orientation.signs box27686_16_gram280_run0 0 0 3 7 (3991214769448) true = box27686_16_gram280_right := by decide +kernel

private def box27686_16_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram280_left.bind (run row27686Orientation.signs 17 0x7193978387a1819091749783807387a198108173807387a187a39143a37143717031))).map Grid.toRows)
private def box27686_16_gram281_run0 : Option (Grid 12) := box27686_16_gram281_run0Rows.map Grid.ofRows
private theorem box27686_16_gram281_run0_eq : (box27686_16_gram280_left.bind (run row27686Orientation.signs 17 0x7193978387a1819091749783807387a198108173807387a187a39143a37143717031)) = box27686_16_gram281_run0 := by decide +kernel

private theorem box27686_16_gram281_run : box27686_16_gram280_left.bind (run row27686Orientation.signs 17 0x7193978387a1819091749783807387a198108173807387a187a39143a37143717031) = box27686_16_gram281_run0 :=
  box27686_16_gram281_run0_eq

def box27686_16_gram281 : Tree 12 := .close 17 0x7193978387a1819091749783807387a198108173807387a187a39143a37143717031
private theorem box27686_16_gram281_checked : box27686_16_gram281.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram280_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram281_run (by decide +kernel)

private def box27686_16_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram280_right.bind (run row27686Orientation.signs 17 0x807387a1809181909180981091749783807387a198108173807387a187a3a3717031))).map Grid.toRows)
private def box27686_16_gram282_run0 : Option (Grid 12) := box27686_16_gram282_run0Rows.map Grid.ofRows
private theorem box27686_16_gram282_run0_eq : (box27686_16_gram280_right.bind (run row27686Orientation.signs 17 0x807387a1809181909180981091749783807387a198108173807387a187a3a3717031)) = box27686_16_gram282_run0 := by decide +kernel

private theorem box27686_16_gram282_run : box27686_16_gram280_right.bind (run row27686Orientation.signs 17 0x807387a1809181909180981091749783807387a198108173807387a187a3a3717031) = box27686_16_gram282_run0 :=
  box27686_16_gram282_run0_eq

def box27686_16_gram282 : Tree 12 := .close 17 0x807387a1809181909180981091749783807387a198108173807387a187a3a3717031
private theorem box27686_16_gram282_checked : box27686_16_gram282.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram280_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram282_run (by decide +kernel)

def box27686_16_gram280 : Tree 12 := .split 2 0x91434371 3 7 (3991214769448) box27686_16_gram281 box27686_16_gram282
private theorem box27686_16_gram280_checked : box27686_16_gram280.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram279_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram280_run box27686_16_gram280_left_eq box27686_16_gram280_right_eq box27686_16_gram281_checked box27686_16_gram282_checked

private def box27686_16_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram279_right.bind (run row27686Orientation.signs 32 0x849384738173807387a19840849384738173807387a19840849384738173807387a19840849384738173807387a1817387a1984084938473817387a19840849384738173807387a1817387a198408493847381738073985387a185738173954387a1547153719541403187a3914375a1a37143717031))).map Grid.toRows)
private def box27686_16_gram283_run0 : Option (Grid 12) := box27686_16_gram283_run0Rows.map Grid.ofRows
private theorem box27686_16_gram283_run0_eq : (box27686_16_gram279_right.bind (run row27686Orientation.signs 32 0x849384738173807387a19840849384738173807387a19840849384738173807387a19840849384738173807387a1817387a1984084938473817387a19840849384738173807387a1817387a198408493847381738073985387a185738173954387a1547153719541403187a3914375a1a37143717031)) = box27686_16_gram283_run0 := by decide +kernel

private def box27686_16_gram283_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram283_run0.bind (run row27686Orientation.signs 27 0x849384738173807387a19840849384738173807387a19840849384738173807387a19840849384738173807387a1817387a198408493))).map Grid.toRows)
private def box27686_16_gram283_run32 : Option (Grid 12) := box27686_16_gram283_run32Rows.map Grid.ofRows
private theorem box27686_16_gram283_run32_eq : (box27686_16_gram283_run0.bind (run row27686Orientation.signs 27 0x849384738173807387a19840849384738173807387a19840849384738173807387a19840849384738173807387a1817387a198408493)) = box27686_16_gram283_run32 := by decide +kernel

private theorem box27686_16_gram283_run : box27686_16_gram279_right.bind (run row27686Orientation.signs 59 0x849384738173807387a19840849384738173807387a19840849384738173807387a19840849384738173807387a1817387a1984084938473817387a19840849384738173807387a1817387a198408493847381738073985387a185738173954387a1547153719541403187a3914375a1a37143717031) = box27686_16_gram283_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x849384738173807387a19840849384738173807387a19840849384738173807387a19840849384738173807387a1817387a1984084938473817387a19840849384738173807387a1817387a198408493847381738073985387a185738173954387a1547153719541403187a3914375a1a37143717031 box27686_16_gram283_run0_eq (box27686_16_gram283_run32_eq)

private def box27686_16_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram283_run32 0 0 3 7 (3991214769448) false).map Grid.toRows)
private def box27686_16_gram283_left : Option (Grid 12) := box27686_16_gram283_leftRows.map Grid.ofRows
private theorem box27686_16_gram283_left_eq : splitChild? row27686Orientation.signs box27686_16_gram283_run32 0 0 3 7 (3991214769448) false = box27686_16_gram283_left := by decide +kernel

private def box27686_16_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram283_run32 0 0 3 7 (3991214769448) true).map Grid.toRows)
private def box27686_16_gram283_right : Option (Grid 12) := box27686_16_gram283_rightRows.map Grid.ofRows
private theorem box27686_16_gram283_right_eq : splitChild? row27686Orientation.signs box27686_16_gram283_run32 0 0 3 7 (3991214769448) true = box27686_16_gram283_right := by decide +kernel

private def box27686_16_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram283_left.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b78187413210b398b198b7949174b193978398738173217387a18741973121303210b3989174978398738173217387a1874197312130321084938173217387a1847187412130981032109174849397838173217387a1847132709840847381738073537143717031))).map Grid.toRows)
private def box27686_16_gram284_run0 : Option (Grid 12) := box27686_16_gram284_run0Rows.map Grid.ofRows
private theorem box27686_16_gram284_run0_eq : (box27686_16_gram283_left.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b78187413210b398b198b7949174b193978398738173217387a18741973121303210b3989174978398738173217387a1874197312130321084938173217387a1847187412130981032109174849397838173217387a1847132709840847381738073537143717031)) = box27686_16_gram284_run0 := by decide +kernel

private def box27686_16_gram284_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram284_run0.bind (run row27686Orientation.signs 25 0x52b6b573b2735273b753b78187413210b398b198b7949174b193978398738173217387a18741973121303210b39891749783))).map Grid.toRows)
private def box27686_16_gram284_run32 : Option (Grid 12) := box27686_16_gram284_run32Rows.map Grid.ofRows
private theorem box27686_16_gram284_run32_eq : (box27686_16_gram284_run0.bind (run row27686Orientation.signs 25 0x52b6b573b2735273b753b78187413210b398b198b7949174b193978398738173217387a18741973121303210b39891749783)) = box27686_16_gram284_run32 := by decide +kernel

private theorem box27686_16_gram284_run : box27686_16_gram283_left.bind (run row27686Orientation.signs 57 0x52b6b573b2735273b753b78187413210b398b198b7949174b193978398738173217387a18741973121303210b3989174978398738173217387a1874197312130321084938173217387a1847187412130981032109174849397838173217387a1847132709840847381738073537143717031) = box27686_16_gram284_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x52b6b573b2735273b753b78187413210b398b198b7949174b193978398738173217387a18741973121303210b3989174978398738173217387a1874197312130321084938173217387a1847187412130981032109174849397838173217387a1847132709840847381738073537143717031 box27686_16_gram284_run0_eq (box27686_16_gram284_run32_eq)

def box27686_16_gram284 : Tree 12 := .close 57 0x52b6b573b2735273b753b78187413210b398b198b7949174b193978398738173217387a18741973121303210b3989174978398738173217387a1874197312130321084938173217387a1847187412130981032109174849397838173217387a1847132709840847381738073537143717031
private theorem box27686_16_gram284_checked : box27686_16_gram284.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram283_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram284_run (by decide +kernel)

private def box27686_16_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram283_right.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b75375a1b781537132708130b398b198b794719470949174879397839083987391738173807387a18091973191748793b19397839173817387a187419731b398917484939783817387a1847187419810917484939783817387a1847198109174978384738173807387a170319840))).map Grid.toRows)
private def box27686_16_gram285_run0 : Option (Grid 12) := box27686_16_gram285_run0Rows.map Grid.ofRows
private theorem box27686_16_gram285_run0_eq : (box27686_16_gram283_right.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b75375a1b781537132708130b398b198b794719470949174879397839083987391738173807387a18091973191748793b19397839173817387a187419731b398917484939783817387a1847187419810917484939783817387a1847198109174978384738173807387a170319840)) = box27686_16_gram285_run0 := by decide +kernel

private def box27686_16_gram285_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram285_run0.bind (run row27686Orientation.signs 27 0x52b6b573b2735273b75375a1b781537132708130b398b198b794719470949174879397839083987391738173807387a1809197319174))).map Grid.toRows)
private def box27686_16_gram285_run32 : Option (Grid 12) := box27686_16_gram285_run32Rows.map Grid.ofRows
private theorem box27686_16_gram285_run32_eq : (box27686_16_gram285_run0.bind (run row27686Orientation.signs 27 0x52b6b573b2735273b75375a1b781537132708130b398b198b794719470949174879397839083987391738173807387a1809197319174)) = box27686_16_gram285_run32 := by decide +kernel

private theorem box27686_16_gram285_run : box27686_16_gram283_right.bind (run row27686Orientation.signs 59 0x52b6b573b2735273b75375a1b781537132708130b398b198b794719470949174879397839083987391738173807387a18091973191748793b19397839173817387a187419731b398917484939783817387a1847187419810917484939783817387a1847198109174978384738173807387a170319840) = box27686_16_gram285_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x52b6b573b2735273b75375a1b781537132708130b398b198b794719470949174879397839083987391738173807387a18091973191748793b19397839173817387a187419731b398917484939783817387a1847187419810917484939783817387a1847198109174978384738173807387a170319840 box27686_16_gram285_run0_eq (box27686_16_gram285_run32_eq)

def box27686_16_gram285 : Tree 12 := .close 59 0x52b6b573b2735273b75375a1b781537132708130b398b198b794719470949174879397839083987391738173807387a18091973191748793b19397839173817387a187419731b398917484939783817387a1847187419810917484939783817387a1847198109174978384738173807387a170319840
private theorem box27686_16_gram285_checked : box27686_16_gram285.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram283_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram285_run (by decide +kernel)

def box27686_16_gram283 : Tree 12 := .split 59 0x849384738173807387a19840849384738173807387a19840849384738173807387a19840849384738173807387a1817387a1984084938473817387a19840849384738173807387a1817387a198408493847381738073985387a185738173954387a1547153719541403187a3914375a1a37143717031 3 7 (3991214769448) box27686_16_gram284 box27686_16_gram285
private theorem box27686_16_gram283_checked : box27686_16_gram283.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram279_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram283_run box27686_16_gram283_left_eq box27686_16_gram283_right_eq box27686_16_gram284_checked box27686_16_gram285_checked

def box27686_16_gram279 : Tree 12 := .split 4 0x437575a154a1a471 1 7 (-91492429629099) box27686_16_gram280 box27686_16_gram283
private theorem box27686_16_gram279_checked : box27686_16_gram279.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram275_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram279_run box27686_16_gram279_left_eq box27686_16_gram279_right_eq box27686_16_gram280_checked box27686_16_gram283_checked

def box27686_16_gram275 : Tree 12 := .split 0 0x0 1 10 (91492429629098) box27686_16_gram276 box27686_16_gram279
private theorem box27686_16_gram275_checked : box27686_16_gram275.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram261_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram275_run box27686_16_gram275_left_eq box27686_16_gram275_right_eq box27686_16_gram276_checked box27686_16_gram279_checked

def box27686_16_gram261 : Tree 12 := .split 0 0x0 3 7 (-7946248382199) box27686_16_gram262 box27686_16_gram275
private theorem box27686_16_gram261_checked : box27686_16_gram261.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram247_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram261_run box27686_16_gram261_left_eq box27686_16_gram261_right_eq box27686_16_gram262_checked box27686_16_gram275_checked

def box27686_16_gram247 : Tree 12 := .split 0 0x0 1 10 (68405297885429) box27686_16_gram248 box27686_16_gram261
theorem box27686_16_gram247_checked : box27686_16_gram247.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram246_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram247_run box27686_16_gram247_left_eq box27686_16_gram247_right_eq box27686_16_gram248_checked box27686_16_gram261_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
