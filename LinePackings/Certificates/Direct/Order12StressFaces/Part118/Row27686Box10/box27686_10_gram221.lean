module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

/-! # Gram checks for row 27686 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_10_gram221_run : box27686_10_gram220_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram220_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram220_left

private def box27686_10_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram220_left 0 0 1 10 (65692610834925) false).map Grid.toRows)
private def box27686_10_gram221_left : Option (Grid 12) := box27686_10_gram221_leftRows.map Grid.ofRows
private theorem box27686_10_gram221_left_eq : splitChild? row27686Orientation.signs box27686_10_gram220_left 0 0 1 10 (65692610834925) false = box27686_10_gram221_left := by decide +kernel

private def box27686_10_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram220_left 0 0 1 10 (65692610834925) true).map Grid.toRows)
private def box27686_10_gram221_right : Option (Grid 12) := box27686_10_gram221_rightRows.map Grid.ofRows
private theorem box27686_10_gram221_right_eq : splitChild? row27686Orientation.signs box27686_10_gram220_left 0 0 1 10 (65692610834925) true = box27686_10_gram221_right := by decide +kernel

private theorem box27686_10_gram222_run : box27686_10_gram221_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram221_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram221_left

private def box27686_10_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram221_left 0 0 3 7 (-10570404125121) false).map Grid.toRows)
private def box27686_10_gram222_left : Option (Grid 12) := box27686_10_gram222_leftRows.map Grid.ofRows
private theorem box27686_10_gram222_left_eq : splitChild? row27686Orientation.signs box27686_10_gram221_left 0 0 3 7 (-10570404125121) false = box27686_10_gram222_left := by decide +kernel

private def box27686_10_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram221_left 0 0 3 7 (-10570404125121) true).map Grid.toRows)
private def box27686_10_gram222_right : Option (Grid 12) := box27686_10_gram222_rightRows.map Grid.ofRows
private theorem box27686_10_gram222_right_eq : splitChild? row27686Orientation.signs box27686_10_gram221_left 0 0 3 7 (-10570404125121) true = box27686_10_gram222_right := by decide +kernel

private theorem box27686_10_gram223_run : box27686_10_gram222_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram222_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram222_left

private def box27686_10_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram222_left 0 0 1 7 (-89047139133546) false).map Grid.toRows)
private def box27686_10_gram223_left : Option (Grid 12) := box27686_10_gram223_leftRows.map Grid.ofRows
private theorem box27686_10_gram223_left_eq : splitChild? row27686Orientation.signs box27686_10_gram222_left 0 0 1 7 (-89047139133546) false = box27686_10_gram223_left := by decide +kernel

private def box27686_10_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram222_left 0 0 1 7 (-89047139133546) true).map Grid.toRows)
private def box27686_10_gram223_right : Option (Grid 12) := box27686_10_gram223_rightRows.map Grid.ofRows
private theorem box27686_10_gram223_right_eq : splitChild? row27686Orientation.signs box27686_10_gram222_left 0 0 1 7 (-89047139133546) true = box27686_10_gram223_right := by decide +kernel

private def box27686_10_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram223_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_10_gram224_run0 : Option (Grid 12) := box27686_10_gram224_run0Rows.map Grid.ofRows
private theorem box27686_10_gram224_run0_eq : (box27686_10_gram223_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_10_gram224_run0 := by decide +kernel

private theorem box27686_10_gram224_run : box27686_10_gram223_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_10_gram224_run0 :=
  box27686_10_gram224_run0_eq

private def box27686_10_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram224_run0 0 0 1 10 (42338082536305) false).map Grid.toRows)
private def box27686_10_gram224_left : Option (Grid 12) := box27686_10_gram224_leftRows.map Grid.ofRows
private theorem box27686_10_gram224_left_eq : splitChild? row27686Orientation.signs box27686_10_gram224_run0 0 0 1 10 (42338082536305) false = box27686_10_gram224_left := by decide +kernel

private def box27686_10_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram224_run0 0 0 1 10 (42338082536305) true).map Grid.toRows)
private def box27686_10_gram224_right : Option (Grid 12) := box27686_10_gram224_rightRows.map Grid.ofRows
private theorem box27686_10_gram224_right_eq : splitChild? row27686Orientation.signs box27686_10_gram224_run0 0 0 1 10 (42338082536305) true = box27686_10_gram224_right := by decide +kernel

private def box27686_10_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram224_left.bind (run row27686Orientation.signs 12 0x8741849098408493983084a743a78173807387a1a471a371))).map Grid.toRows)
private def box27686_10_gram225_run0 : Option (Grid 12) := box27686_10_gram225_run0Rows.map Grid.ofRows
private theorem box27686_10_gram225_run0_eq : (box27686_10_gram224_left.bind (run row27686Orientation.signs 12 0x8741849098408493983084a743a78173807387a1a471a371)) = box27686_10_gram225_run0 := by decide +kernel

private theorem box27686_10_gram225_run : box27686_10_gram224_left.bind (run row27686Orientation.signs 12 0x8741849098408493983084a743a78173807387a1a471a371) = box27686_10_gram225_run0 :=
  box27686_10_gram225_run0_eq

def box27686_10_gram225 : Tree 12 := .close 12 0x8741849098408493983084a743a78173807387a1a471a371
private theorem box27686_10_gram225_checked : box27686_10_gram225.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram224_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram225_run (by decide +kernel)

private def box27686_10_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram224_right.bind (run row27686Orientation.signs 17 0x87a187418490981084a7849381738073914387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_10_gram226_run0 : Option (Grid 12) := box27686_10_gram226_run0Rows.map Grid.ofRows
private theorem box27686_10_gram226_run0_eq : (box27686_10_gram224_right.bind (run row27686Orientation.signs 17 0x87a187418490981084a7849381738073914387a14371437587a375a154a1a471a371)) = box27686_10_gram226_run0 := by decide +kernel

private theorem box27686_10_gram226_run : box27686_10_gram224_right.bind (run row27686Orientation.signs 17 0x87a187418490981084a7849381738073914387a14371437587a375a154a1a471a371) = box27686_10_gram226_run0 :=
  box27686_10_gram226_run0_eq

def box27686_10_gram226 : Tree 12 := .close 17 0x87a187418490981084a7849381738073914387a14371437587a375a154a1a471a371
private theorem box27686_10_gram226_checked : box27686_10_gram226.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram224_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram226_run (by decide +kernel)

def box27686_10_gram224 : Tree 12 := .split 1 0x7031 1 10 (42338082536305) box27686_10_gram225 box27686_10_gram226
private theorem box27686_10_gram224_checked : box27686_10_gram224.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram223_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram224_run box27686_10_gram224_left_eq box27686_10_gram224_right_eq box27686_10_gram225_checked box27686_10_gram226_checked

private def box27686_10_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram223_right.bind (run row27686Orientation.signs 18 0x8174849387a14371984043818471983184a781738073703287a1917487a3a471a3719731))).map Grid.toRows)
private def box27686_10_gram227_run0 : Option (Grid 12) := box27686_10_gram227_run0Rows.map Grid.ofRows
private theorem box27686_10_gram227_run0_eq : (box27686_10_gram223_right.bind (run row27686Orientation.signs 18 0x8174849387a14371984043818471983184a781738073703287a1917487a3a471a3719731)) = box27686_10_gram227_run0 := by decide +kernel

private theorem box27686_10_gram227_run : box27686_10_gram223_right.bind (run row27686Orientation.signs 18 0x8174849387a14371984043818471983184a781738073703287a1917487a3a471a3719731) = box27686_10_gram227_run0 :=
  box27686_10_gram227_run0_eq

def box27686_10_gram227 : Tree 12 := .close 18 0x8174849387a14371984043818471983184a781738073703287a1917487a3a471a3719731
private theorem box27686_10_gram227_checked : box27686_10_gram227.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram223_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram227_run (by decide +kernel)

def box27686_10_gram223 : Tree 12 := .split 0 0x0 1 7 (-89047139133546) box27686_10_gram224 box27686_10_gram227
private theorem box27686_10_gram223_checked : box27686_10_gram223.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram222_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram223_run box27686_10_gram223_left_eq box27686_10_gram223_right_eq box27686_10_gram224_checked box27686_10_gram227_checked

private theorem box27686_10_gram228_run : box27686_10_gram222_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram222_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram222_right

private def box27686_10_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram222_right 0 0 1 7 (-89047139133546) false).map Grid.toRows)
private def box27686_10_gram228_left : Option (Grid 12) := box27686_10_gram228_leftRows.map Grid.ofRows
private theorem box27686_10_gram228_left_eq : splitChild? row27686Orientation.signs box27686_10_gram222_right 0 0 1 7 (-89047139133546) false = box27686_10_gram228_left := by decide +kernel

private def box27686_10_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram222_right 0 0 1 7 (-89047139133546) true).map Grid.toRows)
private def box27686_10_gram228_right : Option (Grid 12) := box27686_10_gram228_rightRows.map Grid.ofRows
private theorem box27686_10_gram228_right_eq : splitChild? row27686Orientation.signs box27686_10_gram222_right 0 0 1 7 (-89047139133546) true = box27686_10_gram228_right := by decide +kernel

private def box27686_10_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram228_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_10_gram229_run0 : Option (Grid 12) := box27686_10_gram229_run0Rows.map Grid.ofRows
private theorem box27686_10_gram229_run0_eq : (box27686_10_gram228_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_10_gram229_run0 := by decide +kernel

private theorem box27686_10_gram229_run : box27686_10_gram228_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_10_gram229_run0 :=
  box27686_10_gram229_run0_eq

private def box27686_10_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram229_run0 0 0 1 10 (42338082536305) false).map Grid.toRows)
private def box27686_10_gram229_left : Option (Grid 12) := box27686_10_gram229_leftRows.map Grid.ofRows
private theorem box27686_10_gram229_left_eq : splitChild? row27686Orientation.signs box27686_10_gram229_run0 0 0 1 10 (42338082536305) false = box27686_10_gram229_left := by decide +kernel

private def box27686_10_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram229_run0 0 0 1 10 (42338082536305) true).map Grid.toRows)
private def box27686_10_gram229_right : Option (Grid 12) := box27686_10_gram229_rightRows.map Grid.ofRows
private theorem box27686_10_gram229_right_eq : splitChild? row27686Orientation.signs box27686_10_gram229_run0 0 0 1 10 (42338082536305) true = box27686_10_gram229_right := by decide +kernel

private def box27686_10_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram229_left.bind (run row27686Orientation.signs 11 0x81748493438184719840983084a78173807387a1a471))).map Grid.toRows)
private def box27686_10_gram230_run0 : Option (Grid 12) := box27686_10_gram230_run0Rows.map Grid.ofRows
private theorem box27686_10_gram230_run0_eq : (box27686_10_gram229_left.bind (run row27686Orientation.signs 11 0x81748493438184719840983084a78173807387a1a471)) = box27686_10_gram230_run0 := by decide +kernel

private theorem box27686_10_gram230_run : box27686_10_gram229_left.bind (run row27686Orientation.signs 11 0x81748493438184719840983084a78173807387a1a471) = box27686_10_gram230_run0 :=
  box27686_10_gram230_run0_eq

def box27686_10_gram230 : Tree 12 := .close 11 0x81748493438184719840983084a78173807387a1a471
private theorem box27686_10_gram230_checked : box27686_10_gram230.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram229_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram230_run (by decide +kernel)

private def box27686_10_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram229_right.bind (run row27686Orientation.signs 14 0x87418490984084a78493807387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_10_gram231_run0 : Option (Grid 12) := box27686_10_gram231_run0Rows.map Grid.ofRows
private theorem box27686_10_gram231_run0_eq : (box27686_10_gram229_right.bind (run row27686Orientation.signs 14 0x87418490984084a78493807387a14371437587a375a154a1a471a371)) = box27686_10_gram231_run0 := by decide +kernel

private theorem box27686_10_gram231_run : box27686_10_gram229_right.bind (run row27686Orientation.signs 14 0x87418490984084a78493807387a14371437587a375a154a1a471a371) = box27686_10_gram231_run0 :=
  box27686_10_gram231_run0_eq

def box27686_10_gram231 : Tree 12 := .close 14 0x87418490984084a78493807387a14371437587a375a154a1a471a371
private theorem box27686_10_gram231_checked : box27686_10_gram231.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram229_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram231_run (by decide +kernel)

def box27686_10_gram229 : Tree 12 := .split 2 0x84717031 1 10 (42338082536305) box27686_10_gram230 box27686_10_gram231
private theorem box27686_10_gram229_checked : box27686_10_gram229.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram228_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram229_run box27686_10_gram229_left_eq box27686_10_gram229_right_eq box27686_10_gram230_checked box27686_10_gram231_checked

private def box27686_10_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram228_right.bind (run row27686Orientation.signs 22 0x97819731819091809810809491749783807387a184719840983084a78173807387a187a3a4718471a3717031))).map Grid.toRows)
private def box27686_10_gram232_run0 : Option (Grid 12) := box27686_10_gram232_run0Rows.map Grid.ofRows
private theorem box27686_10_gram232_run0_eq : (box27686_10_gram228_right.bind (run row27686Orientation.signs 22 0x97819731819091809810809491749783807387a184719840983084a78173807387a187a3a4718471a3717031)) = box27686_10_gram232_run0 := by decide +kernel

private theorem box27686_10_gram232_run : box27686_10_gram228_right.bind (run row27686Orientation.signs 22 0x97819731819091809810809491749783807387a184719840983084a78173807387a187a3a4718471a3717031) = box27686_10_gram232_run0 :=
  box27686_10_gram232_run0_eq

def box27686_10_gram232 : Tree 12 := .close 22 0x97819731819091809810809491749783807387a184719840983084a78173807387a187a3a4718471a3717031
private theorem box27686_10_gram232_checked : box27686_10_gram232.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram228_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram232_run (by decide +kernel)

def box27686_10_gram228 : Tree 12 := .split 0 0x0 1 7 (-89047139133546) box27686_10_gram229 box27686_10_gram232
private theorem box27686_10_gram228_checked : box27686_10_gram228.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram222_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram228_run box27686_10_gram228_left_eq box27686_10_gram228_right_eq box27686_10_gram229_checked box27686_10_gram232_checked

def box27686_10_gram222 : Tree 12 := .split 0 0x0 3 7 (-10570404125121) box27686_10_gram223 box27686_10_gram228
private theorem box27686_10_gram222_checked : box27686_10_gram222.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram221_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram222_run box27686_10_gram222_left_eq box27686_10_gram222_right_eq box27686_10_gram223_checked box27686_10_gram228_checked

private def box27686_10_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram221_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_10_gram233_run0 : Option (Grid 12) := box27686_10_gram233_run0Rows.map Grid.ofRows
private theorem box27686_10_gram233_run0_eq : (box27686_10_gram221_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_10_gram233_run0 := by decide +kernel

private theorem box27686_10_gram233_run : box27686_10_gram221_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_10_gram233_run0 :=
  box27686_10_gram233_run0_eq

private def box27686_10_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram233_run0 0 0 3 7 (-10570404125121) false).map Grid.toRows)
private def box27686_10_gram233_left : Option (Grid 12) := box27686_10_gram233_leftRows.map Grid.ofRows
private theorem box27686_10_gram233_left_eq : splitChild? row27686Orientation.signs box27686_10_gram233_run0 0 0 3 7 (-10570404125121) false = box27686_10_gram233_left := by decide +kernel

private def box27686_10_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram233_run0 0 0 3 7 (-10570404125121) true).map Grid.toRows)
private def box27686_10_gram233_right : Option (Grid 12) := box27686_10_gram233_rightRows.map Grid.ofRows
private theorem box27686_10_gram233_right_eq : splitChild? row27686Orientation.signs box27686_10_gram233_run0 0 0 3 7 (-10570404125121) true = box27686_10_gram233_right := by decide +kernel

private theorem box27686_10_gram234_run : box27686_10_gram233_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram233_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram233_left

private def box27686_10_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram233_left 0 0 1 7 (-89047139133546) false).map Grid.toRows)
private def box27686_10_gram234_left : Option (Grid 12) := box27686_10_gram234_leftRows.map Grid.ofRows
private theorem box27686_10_gram234_left_eq : splitChild? row27686Orientation.signs box27686_10_gram233_left 0 0 1 7 (-89047139133546) false = box27686_10_gram234_left := by decide +kernel

private def box27686_10_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram233_left 0 0 1 7 (-89047139133546) true).map Grid.toRows)
private def box27686_10_gram234_right : Option (Grid 12) := box27686_10_gram234_rightRows.map Grid.ofRows
private theorem box27686_10_gram234_right_eq : splitChild? row27686Orientation.signs box27686_10_gram233_left 0 0 1 7 (-89047139133546) true = box27686_10_gram234_right := by decide +kernel

private def box27686_10_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram234_left.bind (run row27686Orientation.signs 12 0x974097419140403191434371437587a375a15471a3717031))).map Grid.toRows)
private def box27686_10_gram235_run0 : Option (Grid 12) := box27686_10_gram235_run0Rows.map Grid.ofRows
private theorem box27686_10_gram235_run0_eq : (box27686_10_gram234_left.bind (run row27686Orientation.signs 12 0x974097419140403191434371437587a375a15471a3717031)) = box27686_10_gram235_run0 := by decide +kernel

private theorem box27686_10_gram235_run : box27686_10_gram234_left.bind (run row27686Orientation.signs 12 0x974097419140403191434371437587a375a15471a3717031) = box27686_10_gram235_run0 :=
  box27686_10_gram235_run0_eq

private def box27686_10_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram235_run0 0 0 1 10 (89047139133544) false).map Grid.toRows)
private def box27686_10_gram235_left : Option (Grid 12) := box27686_10_gram235_leftRows.map Grid.ofRows
private theorem box27686_10_gram235_left_eq : splitChild? row27686Orientation.signs box27686_10_gram235_run0 0 0 1 10 (89047139133544) false = box27686_10_gram235_left := by decide +kernel

private def box27686_10_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram235_run0 0 0 1 10 (89047139133544) true).map Grid.toRows)
private def box27686_10_gram235_right : Option (Grid 12) := box27686_10_gram235_rightRows.map Grid.ofRows
private theorem box27686_10_gram235_right_eq : splitChild? row27686Orientation.signs box27686_10_gram235_run0 0 0 1 10 (89047139133544) true = box27686_10_gram235_right := by decide +kernel

private def box27686_10_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram235_left.bind (run row27686Orientation.signs 4 0x81748493987187a1))).map Grid.toRows)
private def box27686_10_gram236_run0 : Option (Grid 12) := box27686_10_gram236_run0Rows.map Grid.ofRows
private theorem box27686_10_gram236_run0_eq : (box27686_10_gram235_left.bind (run row27686Orientation.signs 4 0x81748493987187a1)) = box27686_10_gram236_run0 := by decide +kernel

private theorem box27686_10_gram236_run : box27686_10_gram235_left.bind (run row27686Orientation.signs 4 0x81748493987187a1) = box27686_10_gram236_run0 :=
  box27686_10_gram236_run0_eq

def box27686_10_gram236 : Tree 12 := .close 4 0x81748493987187a1
private theorem box27686_10_gram236_checked : box27686_10_gram236.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram235_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram236_run (by decide +kernel)

private def box27686_10_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram235_right.bind (run row27686Orientation.signs 10 0x71a881748793849387a19871817387a187a3a371))).map Grid.toRows)
private def box27686_10_gram237_run0 : Option (Grid 12) := box27686_10_gram237_run0Rows.map Grid.ofRows
private theorem box27686_10_gram237_run0_eq : (box27686_10_gram235_right.bind (run row27686Orientation.signs 10 0x71a881748793849387a19871817387a187a3a371)) = box27686_10_gram237_run0 := by decide +kernel

private theorem box27686_10_gram237_run : box27686_10_gram235_right.bind (run row27686Orientation.signs 10 0x71a881748793849387a19871817387a187a3a371) = box27686_10_gram237_run0 :=
  box27686_10_gram237_run0_eq

def box27686_10_gram237 : Tree 12 := .close 10 0x71a881748793849387a19871817387a187a3a371
private theorem box27686_10_gram237_checked : box27686_10_gram237.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram235_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram237_run (by decide +kernel)

def box27686_10_gram235 : Tree 12 := .split 12 0x974097419140403191434371437587a375a15471a3717031 1 10 (89047139133544) box27686_10_gram236 box27686_10_gram237
private theorem box27686_10_gram235_checked : box27686_10_gram235.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram234_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram235_run box27686_10_gram235_left_eq box27686_10_gram235_right_eq box27686_10_gram236_checked box27686_10_gram237_checked

private def box27686_10_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram234_right.bind (run row27686Orientation.signs 32 0x827321733210217321303210217321303210217397419140213032102173403121303210217391434371213032104375217387a154713270213087a375a375a1a37153717031))).map Grid.toRows)
private def box27686_10_gram238_run0 : Option (Grid 12) := box27686_10_gram238_run0Rows.map Grid.ofRows
private theorem box27686_10_gram238_run0_eq : (box27686_10_gram234_right.bind (run row27686Orientation.signs 32 0x827321733210217321303210217321303210217397419140213032102173403121303210217391434371213032104375217387a154713270213087a375a375a1a37153717031)) = box27686_10_gram238_run0 := by decide +kernel

private def box27686_10_gram238_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram238_run0.bind (run row27686Orientation.signs 3 0x827321733210))).map Grid.toRows)
private def box27686_10_gram238_run32 : Option (Grid 12) := box27686_10_gram238_run32Rows.map Grid.ofRows
private theorem box27686_10_gram238_run32_eq : (box27686_10_gram238_run0.bind (run row27686Orientation.signs 3 0x827321733210)) = box27686_10_gram238_run32 := by decide +kernel

private theorem box27686_10_gram238_run : box27686_10_gram234_right.bind (run row27686Orientation.signs 35 0x827321733210217321303210217321303210217397419140213032102173403121303210217391434371213032104375217387a154713270213087a375a375a1a37153717031) = box27686_10_gram238_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x827321733210217321303210217321303210217397419140213032102173403121303210217391434371213032104375217387a154713270213087a375a375a1a37153717031 box27686_10_gram238_run0_eq (box27686_10_gram238_run32_eq)

private def box27686_10_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram238_run32 0 0 1 10 (89047139133544) false).map Grid.toRows)
private def box27686_10_gram238_left : Option (Grid 12) := box27686_10_gram238_leftRows.map Grid.ofRows
private theorem box27686_10_gram238_left_eq : splitChild? row27686Orientation.signs box27686_10_gram238_run32 0 0 1 10 (89047139133544) false = box27686_10_gram238_left := by decide +kernel

private def box27686_10_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram238_run32 0 0 1 10 (89047139133544) true).map Grid.toRows)
private def box27686_10_gram238_right : Option (Grid 12) := box27686_10_gram238_rightRows.map Grid.ofRows
private theorem box27686_10_gram238_right_eq : splitChild? row27686Orientation.signs box27686_10_gram238_run32 0 0 1 10 (89047139133544) true = box27686_10_gram238_right := by decide +kernel

private def box27686_10_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram238_left.bind (run row27686Orientation.signs 9 0xa871874171848174849387a19871817387a1))).map Grid.toRows)
private def box27686_10_gram239_run0 : Option (Grid 12) := box27686_10_gram239_run0Rows.map Grid.ofRows
private theorem box27686_10_gram239_run0_eq : (box27686_10_gram238_left.bind (run row27686Orientation.signs 9 0xa871874171848174849387a19871817387a1)) = box27686_10_gram239_run0 := by decide +kernel

private theorem box27686_10_gram239_run : box27686_10_gram238_left.bind (run row27686Orientation.signs 9 0xa871874171848174849387a19871817387a1) = box27686_10_gram239_run0 :=
  box27686_10_gram239_run0_eq

def box27686_10_gram239 : Tree 12 := .close 9 0xa871874171848174849387a19871817387a1
private theorem box27686_10_gram239_checked : box27686_10_gram239.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram238_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram239_run (by decide +kernel)

private def box27686_10_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram238_right.bind (run row27686Orientation.signs 32 0xb273b763b753b382635276326320321063b996b8b398b265b573527321737653605275a1b781537186219840823021306320321063b996b8b398b19852b671849174849397839083b573b27382735273817321738073507360726152703287a175a18091b781847153714371874186219840914021303210b398b198b794709471849174b193978390838273817321738073615287a18091847187419840b398917497839083527381738073703287a1809184718741984091402130321091749783908381732173807387a180918471874191749783817387a18471874198402130321084938173217387a184718741984084938173807387a198718471537181738432703287a175a1423121303210))).map Grid.toRows)
private def box27686_10_gram240_run0 : Option (Grid 12) := box27686_10_gram240_run0Rows.map Grid.ofRows
private theorem box27686_10_gram240_run0_eq : (box27686_10_gram238_right.bind (run row27686Orientation.signs 32 0xb273b763b753b382635276326320321063b996b8b398b265b573527321737653605275a1b781537186219840823021306320321063b996b8b398b19852b671849174849397839083b573b27382735273817321738073507360726152703287a175a18091b781847153714371874186219840914021303210b398b198b794709471849174b193978390838273817321738073615287a18091847187419840b398917497839083527381738073703287a1809184718741984091402130321091749783908381732173807387a180918471874191749783817387a18471874198402130321084938173217387a184718741984084938173807387a198718471537181738432703287a175a1423121303210)) = box27686_10_gram240_run0 := by decide +kernel

private def box27686_10_gram240_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram240_run0.bind (run row27686Orientation.signs 32 0xb273b763b753b382635276326320321063b996b8b398b265b573527321737653605275a1b781537186219840823021306320321063b996b8b398b19852b671849174849397839083b573b27382735273817321738073507360726152703287a175a18091b781847153714371874186219840914021303210b398b198b794709471849174b193978390838273817321738073615287a18091847187419840b398917497839083527381738073703287a1809184718741984091402130321091749783908381732173807387a180918471))).map Grid.toRows)
private def box27686_10_gram240_run32 : Option (Grid 12) := box27686_10_gram240_run32Rows.map Grid.ofRows
private theorem box27686_10_gram240_run32_eq : (box27686_10_gram240_run0.bind (run row27686Orientation.signs 32 0xb273b763b753b382635276326320321063b996b8b398b265b573527321737653605275a1b781537186219840823021306320321063b996b8b398b19852b671849174849397839083b573b27382735273817321738073507360726152703287a175a18091b781847153714371874186219840914021303210b398b198b794709471849174b193978390838273817321738073615287a18091847187419840b398917497839083527381738073703287a1809184718741984091402130321091749783908381732173807387a180918471)) = box27686_10_gram240_run32 := by decide +kernel

private def box27686_10_gram240_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram240_run32.bind (run row27686Orientation.signs 32 0xb273b763b753b382635276326320321063b996b8b398b265b573527321737653605275a1b781537186219840823021306320321063b996b8b398b19852b671849174849397839083b573b27382735273817321738073507360726152703287a175a18091b781847153714371874186219840914021303210b398b198b794709471849174b19397839083827381732173))).map Grid.toRows)
private def box27686_10_gram240_run64 : Option (Grid 12) := box27686_10_gram240_run64Rows.map Grid.ofRows
private theorem box27686_10_gram240_run64_eq : (box27686_10_gram240_run32.bind (run row27686Orientation.signs 32 0xb273b763b753b382635276326320321063b996b8b398b265b573527321737653605275a1b781537186219840823021306320321063b996b8b398b19852b671849174849397839083b573b27382735273817321738073507360726152703287a175a18091b781847153714371874186219840914021303210b398b198b794709471849174b19397839083827381732173)) = box27686_10_gram240_run64 := by decide +kernel

private def box27686_10_gram240_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram240_run64.bind (run row27686Orientation.signs 32 0xb273b763b753b382635276326320321063b996b8b398b265b573527321737653605275a1b781537186219840823021306320321063b996b8b398b19852b671849174849397839083b573b27382735273))).map Grid.toRows)
private def box27686_10_gram240_run96 : Option (Grid 12) := box27686_10_gram240_run96Rows.map Grid.ofRows
private theorem box27686_10_gram240_run96_eq : (box27686_10_gram240_run64.bind (run row27686Orientation.signs 32 0xb273b763b753b382635276326320321063b996b8b398b265b573527321737653605275a1b781537186219840823021306320321063b996b8b398b19852b671849174849397839083b573b27382735273)) = box27686_10_gram240_run96 := by decide +kernel

private def box27686_10_gram240_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram240_run96.bind (run row27686Orientation.signs 8 0xb273b763b753b3826352763263203210))).map Grid.toRows)
private def box27686_10_gram240_run128 : Option (Grid 12) := box27686_10_gram240_run128Rows.map Grid.ofRows
private theorem box27686_10_gram240_run128_eq : (box27686_10_gram240_run96.bind (run row27686Orientation.signs 8 0xb273b763b753b3826352763263203210)) = box27686_10_gram240_run128 := by decide +kernel

private theorem box27686_10_gram240_run : box27686_10_gram238_right.bind (run row27686Orientation.signs 136 0xb273b763b753b382635276326320321063b996b8b398b265b573527321737653605275a1b781537186219840823021306320321063b996b8b398b19852b671849174849397839083b573b27382735273817321738073507360726152703287a175a18091b781847153714371874186219840914021303210b398b198b794709471849174b193978390838273817321738073615287a18091847187419840b398917497839083527381738073703287a1809184718741984091402130321091749783908381732173807387a180918471874191749783817387a18471874198402130321084938173217387a184718741984084938173807387a198718471537181738432703287a175a1423121303210) = box27686_10_gram240_run128 :=
  run_from_eq row27686Orientation.signs 32 104 0xb273b763b753b382635276326320321063b996b8b398b265b573527321737653605275a1b781537186219840823021306320321063b996b8b398b19852b671849174849397839083b573b27382735273817321738073507360726152703287a175a18091b781847153714371874186219840914021303210b398b198b794709471849174b193978390838273817321738073615287a18091847187419840b398917497839083527381738073703287a1809184718741984091402130321091749783908381732173807387a180918471874191749783817387a18471874198402130321084938173217387a184718741984084938173807387a198718471537181738432703287a175a1423121303210 box27686_10_gram240_run0_eq (run_from_eq row27686Orientation.signs 32 72 0xb273b763b753b382635276326320321063b996b8b398b265b573527321737653605275a1b781537186219840823021306320321063b996b8b398b19852b671849174849397839083b573b27382735273817321738073507360726152703287a175a18091b781847153714371874186219840914021303210b398b198b794709471849174b193978390838273817321738073615287a18091847187419840b398917497839083527381738073703287a1809184718741984091402130321091749783908381732173807387a180918471 box27686_10_gram240_run32_eq (run_from_eq row27686Orientation.signs 32 40 0xb273b763b753b382635276326320321063b996b8b398b265b573527321737653605275a1b781537186219840823021306320321063b996b8b398b19852b671849174849397839083b573b27382735273817321738073507360726152703287a175a18091b781847153714371874186219840914021303210b398b198b794709471849174b19397839083827381732173 box27686_10_gram240_run64_eq (run_from_eq row27686Orientation.signs 32 8 0xb273b763b753b382635276326320321063b996b8b398b265b573527321737653605275a1b781537186219840823021306320321063b996b8b398b19852b671849174849397839083b573b27382735273 box27686_10_gram240_run96_eq (box27686_10_gram240_run128_eq))))

def box27686_10_gram240 : Tree 12 := .close 136 0xb273b763b753b382635276326320321063b996b8b398b265b573527321737653605275a1b781537186219840823021306320321063b996b8b398b19852b671849174849397839083b573b27382735273817321738073507360726152703287a175a18091b781847153714371874186219840914021303210b398b198b794709471849174b193978390838273817321738073615287a18091847187419840b398917497839083527381738073703287a1809184718741984091402130321091749783908381732173807387a180918471874191749783817387a18471874198402130321084938173217387a184718741984084938173807387a198718471537181738432703287a175a1423121303210
private theorem box27686_10_gram240_checked : box27686_10_gram240.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram238_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram240_run (by decide +kernel)

def box27686_10_gram238 : Tree 12 := .split 35 0x827321733210217321303210217321303210217397419140213032102173403121303210217391434371213032104375217387a154713270213087a375a375a1a37153717031 1 10 (89047139133544) box27686_10_gram239 box27686_10_gram240
private theorem box27686_10_gram238_checked : box27686_10_gram238.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram234_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram238_run box27686_10_gram238_left_eq box27686_10_gram238_right_eq box27686_10_gram239_checked box27686_10_gram240_checked

def box27686_10_gram234 : Tree 12 := .split 0 0x0 1 7 (-89047139133546) box27686_10_gram235 box27686_10_gram238
private theorem box27686_10_gram234_checked : box27686_10_gram234.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram233_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram234_run box27686_10_gram234_left_eq box27686_10_gram234_right_eq box27686_10_gram235_checked box27686_10_gram238_checked

private theorem box27686_10_gram241_run : box27686_10_gram233_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram233_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram233_right

private def box27686_10_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram233_right 0 0 1 7 (-89047139133546) false).map Grid.toRows)
private def box27686_10_gram241_left : Option (Grid 12) := box27686_10_gram241_leftRows.map Grid.ofRows
private theorem box27686_10_gram241_left_eq : splitChild? row27686Orientation.signs box27686_10_gram233_right 0 0 1 7 (-89047139133546) false = box27686_10_gram241_left := by decide +kernel

private def box27686_10_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram233_right 0 0 1 7 (-89047139133546) true).map Grid.toRows)
private def box27686_10_gram241_right : Option (Grid 12) := box27686_10_gram241_rightRows.map Grid.ofRows
private theorem box27686_10_gram241_right_eq : splitChild? row27686Orientation.signs box27686_10_gram233_right 0 0 1 7 (-89047139133546) true = box27686_10_gram241_right := by decide +kernel

private def box27686_10_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram241_left.bind (run row27686Orientation.signs 8 0x4031849391434371437575a154717031))).map Grid.toRows)
private def box27686_10_gram242_run0 : Option (Grid 12) := box27686_10_gram242_run0Rows.map Grid.ofRows
private theorem box27686_10_gram242_run0_eq : (box27686_10_gram241_left.bind (run row27686Orientation.signs 8 0x4031849391434371437575a154717031)) = box27686_10_gram242_run0 := by decide +kernel

private theorem box27686_10_gram242_run : box27686_10_gram241_left.bind (run row27686Orientation.signs 8 0x4031849391434371437575a154717031) = box27686_10_gram242_run0 :=
  box27686_10_gram242_run0_eq

private def box27686_10_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram242_run0 0 0 1 10 (89047139133544) false).map Grid.toRows)
private def box27686_10_gram242_left : Option (Grid 12) := box27686_10_gram242_leftRows.map Grid.ofRows
private theorem box27686_10_gram242_left_eq : splitChild? row27686Orientation.signs box27686_10_gram242_run0 0 0 1 10 (89047139133544) false = box27686_10_gram242_left := by decide +kernel

private def box27686_10_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram242_run0 0 0 1 10 (89047139133544) true).map Grid.toRows)
private def box27686_10_gram242_right : Option (Grid 12) := box27686_10_gram242_rightRows.map Grid.ofRows
private theorem box27686_10_gram242_right_eq : splitChild? row27686Orientation.signs box27686_10_gram242_run0 0 0 1 10 (89047139133544) true = box27686_10_gram242_right := by decide +kernel

private def box27686_10_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram242_left.bind (run row27686Orientation.signs 9 0x81748490984084a7807387a187a3a471a371))).map Grid.toRows)
private def box27686_10_gram243_run0 : Option (Grid 12) := box27686_10_gram243_run0Rows.map Grid.ofRows
private theorem box27686_10_gram243_run0_eq : (box27686_10_gram242_left.bind (run row27686Orientation.signs 9 0x81748490984084a7807387a187a3a471a371)) = box27686_10_gram243_run0 := by decide +kernel

private theorem box27686_10_gram243_run : box27686_10_gram242_left.bind (run row27686Orientation.signs 9 0x81748490984084a7807387a187a3a471a371) = box27686_10_gram243_run0 :=
  box27686_10_gram243_run0_eq

def box27686_10_gram243 : Tree 12 := .close 9 0x81748490984084a7807387a187a3a471a371
private theorem box27686_10_gram243_checked : box27686_10_gram243.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram242_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram243_run (by decide +kernel)

private def box27686_10_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram242_right.bind (run row27686Orientation.signs 20 0x80a4a0848493a083987343918091973191749783807387a198108173807387a187a3a341a041a471))).map Grid.toRows)
private def box27686_10_gram244_run0 : Option (Grid 12) := box27686_10_gram244_run0Rows.map Grid.ofRows
private theorem box27686_10_gram244_run0_eq : (box27686_10_gram242_right.bind (run row27686Orientation.signs 20 0x80a4a0848493a083987343918091973191749783807387a198108173807387a187a3a341a041a471)) = box27686_10_gram244_run0 := by decide +kernel

private theorem box27686_10_gram244_run : box27686_10_gram242_right.bind (run row27686Orientation.signs 20 0x80a4a0848493a083987343918091973191749783807387a198108173807387a187a3a341a041a471) = box27686_10_gram244_run0 :=
  box27686_10_gram244_run0_eq

def box27686_10_gram244 : Tree 12 := .close 20 0x80a4a0848493a083987343918091973191749783807387a198108173807387a187a3a341a041a471
private theorem box27686_10_gram244_checked : box27686_10_gram244.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram242_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram244_run (by decide +kernel)

def box27686_10_gram242 : Tree 12 := .split 8 0x4031849391434371437575a154717031 1 10 (89047139133544) box27686_10_gram243 box27686_10_gram244
private theorem box27686_10_gram242_checked : box27686_10_gram242.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram241_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram242_run box27686_10_gram242_left_eq box27686_10_gram242_right_eq box27686_10_gram243_checked box27686_10_gram244_checked

private def box27686_10_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram241_right.bind (run row27686Orientation.signs 4 0x327087a3a3717031))).map Grid.toRows)
private def box27686_10_gram245_run0 : Option (Grid 12) := box27686_10_gram245_run0Rows.map Grid.ofRows
private theorem box27686_10_gram245_run0_eq : (box27686_10_gram241_right.bind (run row27686Orientation.signs 4 0x327087a3a3717031)) = box27686_10_gram245_run0 := by decide +kernel

private theorem box27686_10_gram245_run : box27686_10_gram241_right.bind (run row27686Orientation.signs 4 0x327087a3a3717031) = box27686_10_gram245_run0 :=
  box27686_10_gram245_run0_eq

private def box27686_10_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram245_run0 0 0 1 10 (89047139133544) false).map Grid.toRows)
private def box27686_10_gram245_left : Option (Grid 12) := box27686_10_gram245_leftRows.map Grid.ofRows
private theorem box27686_10_gram245_left_eq : splitChild? row27686Orientation.signs box27686_10_gram245_run0 0 0 1 10 (89047139133544) false = box27686_10_gram245_left := by decide +kernel

private def box27686_10_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram245_run0 0 0 1 10 (89047139133544) true).map Grid.toRows)
private def box27686_10_gram245_right : Option (Grid 12) := box27686_10_gram245_rightRows.map Grid.ofRows
private theorem box27686_10_gram245_right_eq : splitChild? row27686Orientation.signs box27686_10_gram245_run0 0 0 1 10 (89047139133544) true = box27686_10_gram245_right := by decide +kernel

private def box27686_10_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram245_left.bind (run row27686Orientation.signs 27 0x71a881a771848174849387418490984080948493817380739853954387a184a1857153714371954184a74375817387a175a154a1a471))).map Grid.toRows)
private def box27686_10_gram246_run0 : Option (Grid 12) := box27686_10_gram246_run0Rows.map Grid.ofRows
private theorem box27686_10_gram246_run0_eq : (box27686_10_gram245_left.bind (run row27686Orientation.signs 27 0x71a881a771848174849387418490984080948493817380739853954387a184a1857153714371954184a74375817387a175a154a1a471)) = box27686_10_gram246_run0 := by decide +kernel

private theorem box27686_10_gram246_run : box27686_10_gram245_left.bind (run row27686Orientation.signs 27 0x71a881a771848174849387418490984080948493817380739853954387a184a1857153714371954184a74375817387a175a154a1a471) = box27686_10_gram246_run0 :=
  box27686_10_gram246_run0_eq

def box27686_10_gram246 : Tree 12 := .close 27 0x71a881a771848174849387418490984080948493817380739853954387a184a1857153714371954184a74375817387a175a154a1a471
private theorem box27686_10_gram246_checked : box27686_10_gram246.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram245_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram246_run (by decide +kernel)

private def box27686_10_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram245_right.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b78187413210b398b198b79491748493978398738173217387a14391973132109174b19397839173817387a1874121303210b3988173217387a187419731984021303210917484939783817387a1984021309810817387a184718473817321738073914387a153714371321043758173217387a175a154a1a4712130))).map Grid.toRows)
private def box27686_10_gram247_run0 : Option (Grid 12) := box27686_10_gram247_run0Rows.map Grid.ofRows
private theorem box27686_10_gram247_run0_eq : (box27686_10_gram245_right.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b78187413210b398b198b79491748493978398738173217387a14391973132109174b19397839173817387a1874121303210b3988173217387a187419731984021303210917484939783817387a1984021309810817387a184718473817321738073914387a153714371321043758173217387a175a154a1a4712130)) = box27686_10_gram247_run0 := by decide +kernel

private def box27686_10_gram247_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram247_run0.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b78187413210b398b198b79491748493978398738173217387a14391973132109174b19397839173817387a1874121303210b3988173217387a18741))).map Grid.toRows)
private def box27686_10_gram247_run32 : Option (Grid 12) := box27686_10_gram247_run32Rows.map Grid.ofRows
private theorem box27686_10_gram247_run32_eq : (box27686_10_gram247_run0.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b78187413210b398b198b79491748493978398738173217387a14391973132109174b19397839173817387a1874121303210b3988173217387a18741)) = box27686_10_gram247_run32 := by decide +kernel

private def box27686_10_gram247_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram247_run32.bind (run row27686Orientation.signs 3 0x52b6b573b273))).map Grid.toRows)
private def box27686_10_gram247_run64 : Option (Grid 12) := box27686_10_gram247_run64Rows.map Grid.ofRows
private theorem box27686_10_gram247_run64_eq : (box27686_10_gram247_run32.bind (run row27686Orientation.signs 3 0x52b6b573b273)) = box27686_10_gram247_run64 := by decide +kernel

private theorem box27686_10_gram247_run : box27686_10_gram245_right.bind (run row27686Orientation.signs 67 0x52b6b573b2735273b753b78187413210b398b198b79491748493978398738173217387a14391973132109174b19397839173817387a1874121303210b3988173217387a187419731984021303210917484939783817387a1984021309810817387a184718473817321738073914387a153714371321043758173217387a175a154a1a4712130) = box27686_10_gram247_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x52b6b573b2735273b753b78187413210b398b198b79491748493978398738173217387a14391973132109174b19397839173817387a1874121303210b3988173217387a187419731984021303210917484939783817387a1984021309810817387a184718473817321738073914387a153714371321043758173217387a175a154a1a4712130 box27686_10_gram247_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x52b6b573b2735273b753b78187413210b398b198b79491748493978398738173217387a14391973132109174b19397839173817387a1874121303210b3988173217387a18741 box27686_10_gram247_run32_eq (box27686_10_gram247_run64_eq))

def box27686_10_gram247 : Tree 12 := .close 67 0x52b6b573b2735273b753b78187413210b398b198b79491748493978398738173217387a14391973132109174b19397839173817387a1874121303210b3988173217387a187419731984021303210917484939783817387a1984021309810817387a184718473817321738073914387a153714371321043758173217387a175a154a1a4712130
private theorem box27686_10_gram247_checked : box27686_10_gram247.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram245_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram247_run (by decide +kernel)

def box27686_10_gram245 : Tree 12 := .split 4 0x327087a3a3717031 1 10 (89047139133544) box27686_10_gram246 box27686_10_gram247
private theorem box27686_10_gram245_checked : box27686_10_gram245.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram241_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram245_run box27686_10_gram245_left_eq box27686_10_gram245_right_eq box27686_10_gram246_checked box27686_10_gram247_checked

def box27686_10_gram241 : Tree 12 := .split 0 0x0 1 7 (-89047139133546) box27686_10_gram242 box27686_10_gram245
private theorem box27686_10_gram241_checked : box27686_10_gram241.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram233_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram241_run box27686_10_gram241_left_eq box27686_10_gram241_right_eq box27686_10_gram242_checked box27686_10_gram245_checked

def box27686_10_gram233 : Tree 12 := .split 1 0x75a1 3 7 (-10570404125121) box27686_10_gram234 box27686_10_gram241
private theorem box27686_10_gram233_checked : box27686_10_gram233.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram221_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram233_run box27686_10_gram233_left_eq box27686_10_gram233_right_eq box27686_10_gram234_checked box27686_10_gram241_checked

def box27686_10_gram221 : Tree 12 := .split 0 0x0 1 10 (65692610834925) box27686_10_gram222 box27686_10_gram233
theorem box27686_10_gram221_checked : box27686_10_gram221.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram220_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram221_run box27686_10_gram221_left_eq box27686_10_gram221_right_eq box27686_10_gram222_checked box27686_10_gram233_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
