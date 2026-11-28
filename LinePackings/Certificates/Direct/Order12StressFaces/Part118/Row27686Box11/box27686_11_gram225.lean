module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

/-! # Gram checks for row 27686 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_11_gram225_run : box27686_11_gram224_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram224_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram224_left

private def box27686_11_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram224_left 0 0 1 10 (66143816184664) false).map Grid.toRows)
private def box27686_11_gram225_left : Option (Grid 12) := box27686_11_gram225_leftRows.map Grid.ofRows
private theorem box27686_11_gram225_left_eq : splitChild? row27686Orientation.signs box27686_11_gram224_left 0 0 1 10 (66143816184664) false = box27686_11_gram225_left := by decide +kernel

private def box27686_11_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram224_left 0 0 1 10 (66143816184664) true).map Grid.toRows)
private def box27686_11_gram225_right : Option (Grid 12) := box27686_11_gram225_rightRows.map Grid.ofRows
private theorem box27686_11_gram225_right_eq : splitChild? row27686Orientation.signs box27686_11_gram224_left 0 0 1 10 (66143816184664) true = box27686_11_gram225_right := by decide +kernel

private theorem box27686_11_gram226_run : box27686_11_gram225_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram225_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram225_left

private def box27686_11_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram225_left 0 0 3 7 (-10136038120407) false).map Grid.toRows)
private def box27686_11_gram226_left : Option (Grid 12) := box27686_11_gram226_leftRows.map Grid.ofRows
private theorem box27686_11_gram226_left_eq : splitChild? row27686Orientation.signs box27686_11_gram225_left 0 0 3 7 (-10136038120407) false = box27686_11_gram226_left := by decide +kernel

private def box27686_11_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram225_left 0 0 3 7 (-10136038120407) true).map Grid.toRows)
private def box27686_11_gram226_right : Option (Grid 12) := box27686_11_gram226_rightRows.map Grid.ofRows
private theorem box27686_11_gram226_right_eq : splitChild? row27686Orientation.signs box27686_11_gram225_left 0 0 3 7 (-10136038120407) true = box27686_11_gram226_right := by decide +kernel

private theorem box27686_11_gram227_run : box27686_11_gram226_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram226_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram226_left

private def box27686_11_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram226_left 0 0 1 7 (-89453929917239) false).map Grid.toRows)
private def box27686_11_gram227_left : Option (Grid 12) := box27686_11_gram227_leftRows.map Grid.ofRows
private theorem box27686_11_gram227_left_eq : splitChild? row27686Orientation.signs box27686_11_gram226_left 0 0 1 7 (-89453929917239) false = box27686_11_gram227_left := by decide +kernel

private def box27686_11_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram226_left 0 0 1 7 (-89453929917239) true).map Grid.toRows)
private def box27686_11_gram227_right : Option (Grid 12) := box27686_11_gram227_rightRows.map Grid.ofRows
private theorem box27686_11_gram227_right_eq : splitChild? row27686Orientation.signs box27686_11_gram226_left 0 0 1 7 (-89453929917239) true = box27686_11_gram227_right := by decide +kernel

private def box27686_11_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram227_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_11_gram228_run0 : Option (Grid 12) := box27686_11_gram228_run0Rows.map Grid.ofRows
private theorem box27686_11_gram228_run0_eq : (box27686_11_gram227_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_11_gram228_run0 := by decide +kernel

private theorem box27686_11_gram228_run : box27686_11_gram227_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_11_gram228_run0 :=
  box27686_11_gram228_run0_eq

private def box27686_11_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram228_run0 0 0 1 10 (42833702452090) false).map Grid.toRows)
private def box27686_11_gram228_left : Option (Grid 12) := box27686_11_gram228_leftRows.map Grid.ofRows
private theorem box27686_11_gram228_left_eq : splitChild? row27686Orientation.signs box27686_11_gram228_run0 0 0 1 10 (42833702452090) false = box27686_11_gram228_left := by decide +kernel

private def box27686_11_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram228_run0 0 0 1 10 (42833702452090) true).map Grid.toRows)
private def box27686_11_gram228_right : Option (Grid 12) := box27686_11_gram228_rightRows.map Grid.ofRows
private theorem box27686_11_gram228_right_eq : splitChild? row27686Orientation.signs box27686_11_gram228_run0 0 0 1 10 (42833702452090) true = box27686_11_gram228_right := by decide +kernel

private def box27686_11_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram228_left.bind (run row27686Orientation.signs 12 0x8741849098408493983084a743a78173807387a1a471a371))).map Grid.toRows)
private def box27686_11_gram229_run0 : Option (Grid 12) := box27686_11_gram229_run0Rows.map Grid.ofRows
private theorem box27686_11_gram229_run0_eq : (box27686_11_gram228_left.bind (run row27686Orientation.signs 12 0x8741849098408493983084a743a78173807387a1a471a371)) = box27686_11_gram229_run0 := by decide +kernel

private theorem box27686_11_gram229_run : box27686_11_gram228_left.bind (run row27686Orientation.signs 12 0x8741849098408493983084a743a78173807387a1a471a371) = box27686_11_gram229_run0 :=
  box27686_11_gram229_run0_eq

def box27686_11_gram229 : Tree 12 := .close 12 0x8741849098408493983084a743a78173807387a1a471a371
private theorem box27686_11_gram229_checked : box27686_11_gram229.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram228_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram229_run (by decide +kernel)

private def box27686_11_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram228_right.bind (run row27686Orientation.signs 17 0x9074978387a197414031981081738073914387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_11_gram230_run0 : Option (Grid 12) := box27686_11_gram230_run0Rows.map Grid.ofRows
private theorem box27686_11_gram230_run0_eq : (box27686_11_gram228_right.bind (run row27686Orientation.signs 17 0x9074978387a197414031981081738073914387a14371437587a375a154a1a471a371)) = box27686_11_gram230_run0 := by decide +kernel

private theorem box27686_11_gram230_run : box27686_11_gram228_right.bind (run row27686Orientation.signs 17 0x9074978387a197414031981081738073914387a14371437587a375a154a1a471a371) = box27686_11_gram230_run0 :=
  box27686_11_gram230_run0_eq

def box27686_11_gram230 : Tree 12 := .close 17 0x9074978387a197414031981081738073914387a14371437587a375a154a1a471a371
private theorem box27686_11_gram230_checked : box27686_11_gram230.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram228_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram230_run (by decide +kernel)

def box27686_11_gram228 : Tree 12 := .split 1 0x7031 1 10 (42833702452090) box27686_11_gram229 box27686_11_gram230
private theorem box27686_11_gram228_checked : box27686_11_gram228.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram227_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram228_run box27686_11_gram228_left_eq box27686_11_gram228_right_eq box27686_11_gram229_checked box27686_11_gram230_checked

private def box27686_11_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram227_right.bind (run row27686Orientation.signs 17 0x81748493437198408073703287a14381847184a7817387a1327087a3a471a3717031))).map Grid.toRows)
private def box27686_11_gram231_run0 : Option (Grid 12) := box27686_11_gram231_run0Rows.map Grid.ofRows
private theorem box27686_11_gram231_run0_eq : (box27686_11_gram227_right.bind (run row27686Orientation.signs 17 0x81748493437198408073703287a14381847184a7817387a1327087a3a471a3717031)) = box27686_11_gram231_run0 := by decide +kernel

private theorem box27686_11_gram231_run : box27686_11_gram227_right.bind (run row27686Orientation.signs 17 0x81748493437198408073703287a14381847184a7817387a1327087a3a471a3717031) = box27686_11_gram231_run0 :=
  box27686_11_gram231_run0_eq

def box27686_11_gram231 : Tree 12 := .close 17 0x81748493437198408073703287a14381847184a7817387a1327087a3a471a3717031
private theorem box27686_11_gram231_checked : box27686_11_gram231.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram227_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram231_run (by decide +kernel)

def box27686_11_gram227 : Tree 12 := .split 0 0x0 1 7 (-89453929917239) box27686_11_gram228 box27686_11_gram231
private theorem box27686_11_gram227_checked : box27686_11_gram227.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram226_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram227_run box27686_11_gram227_left_eq box27686_11_gram227_right_eq box27686_11_gram228_checked box27686_11_gram231_checked

private theorem box27686_11_gram232_run : box27686_11_gram226_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram226_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram226_right

private def box27686_11_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram226_right 0 0 1 7 (-89453929917239) false).map Grid.toRows)
private def box27686_11_gram232_left : Option (Grid 12) := box27686_11_gram232_leftRows.map Grid.ofRows
private theorem box27686_11_gram232_left_eq : splitChild? row27686Orientation.signs box27686_11_gram226_right 0 0 1 7 (-89453929917239) false = box27686_11_gram232_left := by decide +kernel

private def box27686_11_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram226_right 0 0 1 7 (-89453929917239) true).map Grid.toRows)
private def box27686_11_gram232_right : Option (Grid 12) := box27686_11_gram232_rightRows.map Grid.ofRows
private theorem box27686_11_gram232_right_eq : splitChild? row27686Orientation.signs box27686_11_gram226_right 0 0 1 7 (-89453929917239) true = box27686_11_gram232_right := by decide +kernel

private def box27686_11_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram232_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_11_gram233_run0 : Option (Grid 12) := box27686_11_gram233_run0Rows.map Grid.ofRows
private theorem box27686_11_gram233_run0_eq : (box27686_11_gram232_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_11_gram233_run0 := by decide +kernel

private theorem box27686_11_gram233_run : box27686_11_gram232_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_11_gram233_run0 :=
  box27686_11_gram233_run0_eq

private def box27686_11_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram233_run0 0 0 1 10 (42833702452090) false).map Grid.toRows)
private def box27686_11_gram233_left : Option (Grid 12) := box27686_11_gram233_leftRows.map Grid.ofRows
private theorem box27686_11_gram233_left_eq : splitChild? row27686Orientation.signs box27686_11_gram233_run0 0 0 1 10 (42833702452090) false = box27686_11_gram233_left := by decide +kernel

private def box27686_11_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram233_run0 0 0 1 10 (42833702452090) true).map Grid.toRows)
private def box27686_11_gram233_right : Option (Grid 12) := box27686_11_gram233_rightRows.map Grid.ofRows
private theorem box27686_11_gram233_right_eq : splitChild? row27686Orientation.signs box27686_11_gram233_run0 0 0 1 10 (42833702452090) true = box27686_11_gram233_right := by decide +kernel

private def box27686_11_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram233_left.bind (run row27686Orientation.signs 12 0x8174849387a1438184719840983084a78173807387a1a471))).map Grid.toRows)
private def box27686_11_gram234_run0 : Option (Grid 12) := box27686_11_gram234_run0Rows.map Grid.ofRows
private theorem box27686_11_gram234_run0_eq : (box27686_11_gram233_left.bind (run row27686Orientation.signs 12 0x8174849387a1438184719840983084a78173807387a1a471)) = box27686_11_gram234_run0 := by decide +kernel

private theorem box27686_11_gram234_run : box27686_11_gram233_left.bind (run row27686Orientation.signs 12 0x8174849387a1438184719840983084a78173807387a1a471) = box27686_11_gram234_run0 :=
  box27686_11_gram234_run0_eq

def box27686_11_gram234 : Tree 12 := .close 12 0x8174849387a1438184719840983084a78173807387a1a471
private theorem box27686_11_gram234_checked : box27686_11_gram234.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram233_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram234_run (by decide +kernel)

private def box27686_11_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram233_right.bind (run row27686Orientation.signs 14 0x87418490984084a78493807387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_11_gram235_run0 : Option (Grid 12) := box27686_11_gram235_run0Rows.map Grid.ofRows
private theorem box27686_11_gram235_run0_eq : (box27686_11_gram233_right.bind (run row27686Orientation.signs 14 0x87418490984084a78493807387a14371437587a375a154a1a471a371)) = box27686_11_gram235_run0 := by decide +kernel

private theorem box27686_11_gram235_run : box27686_11_gram233_right.bind (run row27686Orientation.signs 14 0x87418490984084a78493807387a14371437587a375a154a1a471a371) = box27686_11_gram235_run0 :=
  box27686_11_gram235_run0_eq

def box27686_11_gram235 : Tree 12 := .close 14 0x87418490984084a78493807387a14371437587a375a154a1a471a371
private theorem box27686_11_gram235_checked : box27686_11_gram235.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram233_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram235_run (by decide +kernel)

def box27686_11_gram233 : Tree 12 := .split 2 0x84717031 1 10 (42833702452090) box27686_11_gram234 box27686_11_gram235
private theorem box27686_11_gram233_checked : box27686_11_gram233.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram232_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram233_run box27686_11_gram233_left_eq box27686_11_gram233_right_eq box27686_11_gram234_checked box27686_11_gram235_checked

private def box27686_11_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram232_right.bind (run row27686Orientation.signs 23 0xa981a9719731819091809810809491749783807387a184719840983084a78173807387a187a3a4718471a3717031))).map Grid.toRows)
private def box27686_11_gram236_run0 : Option (Grid 12) := box27686_11_gram236_run0Rows.map Grid.ofRows
private theorem box27686_11_gram236_run0_eq : (box27686_11_gram232_right.bind (run row27686Orientation.signs 23 0xa981a9719731819091809810809491749783807387a184719840983084a78173807387a187a3a4718471a3717031)) = box27686_11_gram236_run0 := by decide +kernel

private theorem box27686_11_gram236_run : box27686_11_gram232_right.bind (run row27686Orientation.signs 23 0xa981a9719731819091809810809491749783807387a184719840983084a78173807387a187a3a4718471a3717031) = box27686_11_gram236_run0 :=
  box27686_11_gram236_run0_eq

def box27686_11_gram236 : Tree 12 := .close 23 0xa981a9719731819091809810809491749783807387a184719840983084a78173807387a187a3a4718471a3717031
private theorem box27686_11_gram236_checked : box27686_11_gram236.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram232_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram236_run (by decide +kernel)

def box27686_11_gram232 : Tree 12 := .split 0 0x0 1 7 (-89453929917239) box27686_11_gram233 box27686_11_gram236
private theorem box27686_11_gram232_checked : box27686_11_gram232.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram226_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram232_run box27686_11_gram232_left_eq box27686_11_gram232_right_eq box27686_11_gram233_checked box27686_11_gram236_checked

def box27686_11_gram226 : Tree 12 := .split 0 0x0 3 7 (-10136038120407) box27686_11_gram227 box27686_11_gram232
private theorem box27686_11_gram226_checked : box27686_11_gram226.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram225_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram226_run box27686_11_gram226_left_eq box27686_11_gram226_right_eq box27686_11_gram227_checked box27686_11_gram232_checked

private theorem box27686_11_gram237_run : box27686_11_gram225_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram225_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram225_right

private def box27686_11_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram225_right 0 0 3 7 (-10136038120407) false).map Grid.toRows)
private def box27686_11_gram237_left : Option (Grid 12) := box27686_11_gram237_leftRows.map Grid.ofRows
private theorem box27686_11_gram237_left_eq : splitChild? row27686Orientation.signs box27686_11_gram225_right 0 0 3 7 (-10136038120407) false = box27686_11_gram237_left := by decide +kernel

private def box27686_11_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram225_right 0 0 3 7 (-10136038120407) true).map Grid.toRows)
private def box27686_11_gram237_right : Option (Grid 12) := box27686_11_gram237_rightRows.map Grid.ofRows
private theorem box27686_11_gram237_right_eq : splitChild? row27686Orientation.signs box27686_11_gram225_right 0 0 3 7 (-10136038120407) true = box27686_11_gram237_right := by decide +kernel

private theorem box27686_11_gram238_run : box27686_11_gram237_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram237_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram237_left

private def box27686_11_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram237_left 0 0 1 10 (89453929917238) false).map Grid.toRows)
private def box27686_11_gram238_left : Option (Grid 12) := box27686_11_gram238_leftRows.map Grid.ofRows
private theorem box27686_11_gram238_left_eq : splitChild? row27686Orientation.signs box27686_11_gram237_left 0 0 1 10 (89453929917238) false = box27686_11_gram238_left := by decide +kernel

private def box27686_11_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram237_left 0 0 1 10 (89453929917238) true).map Grid.toRows)
private def box27686_11_gram238_right : Option (Grid 12) := box27686_11_gram238_rightRows.map Grid.ofRows
private theorem box27686_11_gram238_right_eq : splitChild? row27686Orientation.signs box27686_11_gram237_left 0 0 1 10 (89453929917238) true = box27686_11_gram238_right := by decide +kernel

private def box27686_11_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram238_left.bind (run row27686Orientation.signs 6 0x437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_11_gram239_run0 : Option (Grid 12) := box27686_11_gram239_run0Rows.map Grid.ofRows
private theorem box27686_11_gram239_run0_eq : (box27686_11_gram238_left.bind (run row27686Orientation.signs 6 0x437587a375a154a1a471a371)) = box27686_11_gram239_run0 := by decide +kernel

private theorem box27686_11_gram239_run : box27686_11_gram238_left.bind (run row27686Orientation.signs 6 0x437587a375a154a1a471a371) = box27686_11_gram239_run0 :=
  box27686_11_gram239_run0_eq

private def box27686_11_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram239_run0 0 0 1 7 (-89453929917239) false).map Grid.toRows)
private def box27686_11_gram239_left : Option (Grid 12) := box27686_11_gram239_leftRows.map Grid.ofRows
private theorem box27686_11_gram239_left_eq : splitChild? row27686Orientation.signs box27686_11_gram239_run0 0 0 1 7 (-89453929917239) false = box27686_11_gram239_left := by decide +kernel

private def box27686_11_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram239_run0 0 0 1 7 (-89453929917239) true).map Grid.toRows)
private def box27686_11_gram239_right : Option (Grid 12) := box27686_11_gram239_rightRows.map Grid.ofRows
private theorem box27686_11_gram239_right_eq : splitChild? row27686Orientation.signs box27686_11_gram239_run0 0 0 1 7 (-89453929917239) true = box27686_11_gram239_right := by decide +kernel

private def box27686_11_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram239_left.bind (run row27686Orientation.signs 10 0x817484939810807387a187a39143a37143717031))).map Grid.toRows)
private def box27686_11_gram240_run0 : Option (Grid 12) := box27686_11_gram240_run0Rows.map Grid.ofRows
private theorem box27686_11_gram240_run0_eq : (box27686_11_gram239_left.bind (run row27686Orientation.signs 10 0x817484939810807387a187a39143a37143717031)) = box27686_11_gram240_run0 := by decide +kernel

private theorem box27686_11_gram240_run : box27686_11_gram239_left.bind (run row27686Orientation.signs 10 0x817484939810807387a187a39143a37143717031) = box27686_11_gram240_run0 :=
  box27686_11_gram240_run0_eq

def box27686_11_gram240 : Tree 12 := .close 10 0x817484939810807387a187a39143a37143717031
private theorem box27686_11_gram240_checked : box27686_11_gram240.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram239_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram240_run (by decide +kernel)

private def box27686_11_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram239_right.bind (run row27686Orientation.signs 14 0xa871874171848174849387a198718471974184738173914387a14371))).map Grid.toRows)
private def box27686_11_gram241_run0 : Option (Grid 12) := box27686_11_gram241_run0Rows.map Grid.ofRows
private theorem box27686_11_gram241_run0_eq : (box27686_11_gram239_right.bind (run row27686Orientation.signs 14 0xa871874171848174849387a198718471974184738173914387a14371)) = box27686_11_gram241_run0 := by decide +kernel

private theorem box27686_11_gram241_run : box27686_11_gram239_right.bind (run row27686Orientation.signs 14 0xa871874171848174849387a198718471974184738173914387a14371) = box27686_11_gram241_run0 :=
  box27686_11_gram241_run0_eq

def box27686_11_gram241 : Tree 12 := .close 14 0xa871874171848174849387a198718471974184738173914387a14371
private theorem box27686_11_gram241_checked : box27686_11_gram241.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram239_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram241_run (by decide +kernel)

def box27686_11_gram239 : Tree 12 := .split 6 0x437587a375a154a1a471a371 1 7 (-89453929917239) box27686_11_gram240 box27686_11_gram241
private theorem box27686_11_gram239_checked : box27686_11_gram239.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram238_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram239_run box27686_11_gram239_left_eq box27686_11_gram239_right_eq box27686_11_gram240_checked box27686_11_gram241_checked

private def box27686_11_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram238_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_11_gram242_run0 : Option (Grid 12) := box27686_11_gram242_run0Rows.map Grid.ofRows
private theorem box27686_11_gram242_run0_eq : (box27686_11_gram238_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_11_gram242_run0 := by decide +kernel

private theorem box27686_11_gram242_run : box27686_11_gram238_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_11_gram242_run0 :=
  box27686_11_gram242_run0_eq

private def box27686_11_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram242_run0 0 0 1 7 (-89453929917239) false).map Grid.toRows)
private def box27686_11_gram242_left : Option (Grid 12) := box27686_11_gram242_leftRows.map Grid.ofRows
private theorem box27686_11_gram242_left_eq : splitChild? row27686Orientation.signs box27686_11_gram242_run0 0 0 1 7 (-89453929917239) false = box27686_11_gram242_left := by decide +kernel

private def box27686_11_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram242_run0 0 0 1 7 (-89453929917239) true).map Grid.toRows)
private def box27686_11_gram242_right : Option (Grid 12) := box27686_11_gram242_rightRows.map Grid.ofRows
private theorem box27686_11_gram242_right_eq : splitChild? row27686Orientation.signs box27686_11_gram242_run0 0 0 1 7 (-89453929917239) true = box27686_11_gram242_right := by decide +kernel

private def box27686_11_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram242_left.bind (run row27686Orientation.signs 18 0x87a1874181748493987387a19871974191409783817387a19831403187a39143a3714371))).map Grid.toRows)
private def box27686_11_gram243_run0 : Option (Grid 12) := box27686_11_gram243_run0Rows.map Grid.ofRows
private theorem box27686_11_gram243_run0_eq : (box27686_11_gram242_left.bind (run row27686Orientation.signs 18 0x87a1874181748493987387a19871974191409783817387a19831403187a39143a3714371)) = box27686_11_gram243_run0 := by decide +kernel

private theorem box27686_11_gram243_run : box27686_11_gram242_left.bind (run row27686Orientation.signs 18 0x87a1874181748493987387a19871974191409783817387a19831403187a39143a3714371) = box27686_11_gram243_run0 :=
  box27686_11_gram243_run0_eq

def box27686_11_gram243 : Tree 12 := .close 18 0x87a1874181748493987387a19871974191409783817387a19831403187a39143a3714371
private theorem box27686_11_gram243_checked : box27686_11_gram243.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram242_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram243_run (by decide +kernel)

private def box27686_11_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram242_right.bind (run row27686Orientation.signs 32 0xb3989174b193b7839783908381738073703287a180918741984091403210b398917497839083817321738073703287a180918471874198403210917497839083817321738073703287a180918471874198402130321091749783817321738073703287a187418493817387a184718741984021303210849381732173807387a1987184713210b794978384738173217387a19871817387a19741973191402130817387a14031327087a3914375a1a37143717031))).map Grid.toRows)
private def box27686_11_gram244_run0 : Option (Grid 12) := box27686_11_gram244_run0Rows.map Grid.ofRows
private theorem box27686_11_gram244_run0_eq : (box27686_11_gram242_right.bind (run row27686Orientation.signs 32 0xb3989174b193b7839783908381738073703287a180918741984091403210b398917497839083817321738073703287a180918471874198403210917497839083817321738073703287a180918471874198402130321091749783817321738073703287a187418493817387a184718741984021303210849381732173807387a1987184713210b794978384738173217387a19871817387a19741973191402130817387a14031327087a3914375a1a37143717031)) = box27686_11_gram244_run0 := by decide +kernel

private def box27686_11_gram244_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram244_run0.bind (run row27686Orientation.signs 32 0xb3989174b193b7839783908381738073703287a180918741984091403210b398917497839083817321738073703287a180918471874198403210917497839083817321738073703287a180918471874198402130321091749783817321738073703287a187418493817387a18471874198402130))).map Grid.toRows)
private def box27686_11_gram244_run32 : Option (Grid 12) := box27686_11_gram244_run32Rows.map Grid.ofRows
private theorem box27686_11_gram244_run32_eq : (box27686_11_gram244_run0.bind (run row27686Orientation.signs 32 0xb3989174b193b7839783908381738073703287a180918741984091403210b398917497839083817321738073703287a180918471874198403210917497839083817321738073703287a180918471874198402130321091749783817321738073703287a187418493817387a18471874198402130)) = box27686_11_gram244_run32 := by decide +kernel

private def box27686_11_gram244_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram244_run32.bind (run row27686Orientation.signs 26 0xb3989174b193b7839783908381738073703287a180918741984091403210b398917497839083817321738073703287a180918471))).map Grid.toRows)
private def box27686_11_gram244_run64 : Option (Grid 12) := box27686_11_gram244_run64Rows.map Grid.ofRows
private theorem box27686_11_gram244_run64_eq : (box27686_11_gram244_run32.bind (run row27686Orientation.signs 26 0xb3989174b193b7839783908381738073703287a180918741984091403210b398917497839083817321738073703287a180918471)) = box27686_11_gram244_run64 := by decide +kernel

private theorem box27686_11_gram244_run : box27686_11_gram242_right.bind (run row27686Orientation.signs 90 0xb3989174b193b7839783908381738073703287a180918741984091403210b398917497839083817321738073703287a180918471874198403210917497839083817321738073703287a180918471874198402130321091749783817321738073703287a187418493817387a184718741984021303210849381732173807387a1987184713210b794978384738173217387a19871817387a19741973191402130817387a14031327087a3914375a1a37143717031) = box27686_11_gram244_run64 :=
  run_from_eq row27686Orientation.signs 32 58 0xb3989174b193b7839783908381738073703287a180918741984091403210b398917497839083817321738073703287a180918471874198403210917497839083817321738073703287a180918471874198402130321091749783817321738073703287a187418493817387a184718741984021303210849381732173807387a1987184713210b794978384738173217387a19871817387a19741973191402130817387a14031327087a3914375a1a37143717031 box27686_11_gram244_run0_eq (run_from_eq row27686Orientation.signs 32 26 0xb3989174b193b7839783908381738073703287a180918741984091403210b398917497839083817321738073703287a180918471874198403210917497839083817321738073703287a180918471874198402130321091749783817321738073703287a187418493817387a18471874198402130 box27686_11_gram244_run32_eq (box27686_11_gram244_run64_eq))

private def box27686_11_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram244_run64 0 0 3 7 (-22143845714880) false).map Grid.toRows)
private def box27686_11_gram244_left : Option (Grid 12) := box27686_11_gram244_leftRows.map Grid.ofRows
private theorem box27686_11_gram244_left_eq : splitChild? row27686Orientation.signs box27686_11_gram244_run64 0 0 3 7 (-22143845714880) false = box27686_11_gram244_left := by decide +kernel

private def box27686_11_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram244_run64 0 0 3 7 (-22143845714880) true).map Grid.toRows)
private def box27686_11_gram244_right : Option (Grid 12) := box27686_11_gram244_rightRows.map Grid.ofRows
private theorem box27686_11_gram244_right_eq : splitChild? row27686Orientation.signs box27686_11_gram244_run64 0 0 3 7 (-22143845714880) true = box27686_11_gram244_right := by decide +kernel

private def box27686_11_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram244_left.bind (run row27686Orientation.signs 25 0x52b6b573b2735273b75375a1b7815371b398b198b7947184917475a3849397839873b57387a18471a3715371437197419140))).map Grid.toRows)
private def box27686_11_gram245_run0 : Option (Grid 12) := box27686_11_gram245_run0Rows.map Grid.ofRows
private theorem box27686_11_gram245_run0_eq : (box27686_11_gram244_left.bind (run row27686Orientation.signs 25 0x52b6b573b2735273b75375a1b7815371b398b198b7947184917475a3849397839873b57387a18471a3715371437197419140)) = box27686_11_gram245_run0 := by decide +kernel

private theorem box27686_11_gram245_run : box27686_11_gram244_left.bind (run row27686Orientation.signs 25 0x52b6b573b2735273b75375a1b7815371b398b198b7947184917475a3849397839873b57387a18471a3715371437197419140) = box27686_11_gram245_run0 :=
  box27686_11_gram245_run0_eq

def box27686_11_gram245 : Tree 12 := .close 25 0x52b6b573b2735273b75375a1b7815371b398b198b7947184917475a3849397839873b57387a18471a3715371437197419140
private theorem box27686_11_gram245_checked : box27686_11_gram245.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram244_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram245_run (by decide +kernel)

private def box27686_11_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram244_right.bind (run row27686Orientation.signs 26 0x52b6b284b573b2738273527387a1b781b4814281847153718741b398b198b794b18491749783987382738173217387a187419731))).map Grid.toRows)
private def box27686_11_gram246_run0 : Option (Grid 12) := box27686_11_gram246_run0Rows.map Grid.ofRows
private theorem box27686_11_gram246_run0_eq : (box27686_11_gram244_right.bind (run row27686Orientation.signs 26 0x52b6b284b573b2738273527387a1b781b4814281847153718741b398b198b794b18491749783987382738173217387a187419731)) = box27686_11_gram246_run0 := by decide +kernel

private theorem box27686_11_gram246_run : box27686_11_gram244_right.bind (run row27686Orientation.signs 26 0x52b6b284b573b2738273527387a1b781b4814281847153718741b398b198b794b18491749783987382738173217387a187419731) = box27686_11_gram246_run0 :=
  box27686_11_gram246_run0_eq

def box27686_11_gram246 : Tree 12 := .close 26 0x52b6b284b573b2738273527387a1b781b4814281847153718741b398b198b794b18491749783987382738173217387a187419731
private theorem box27686_11_gram246_checked : box27686_11_gram246.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram244_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram246_run (by decide +kernel)

def box27686_11_gram244 : Tree 12 := .split 90 0xb3989174b193b7839783908381738073703287a180918741984091403210b398917497839083817321738073703287a180918471874198403210917497839083817321738073703287a180918471874198402130321091749783817321738073703287a187418493817387a184718741984021303210849381732173807387a1987184713210b794978384738173217387a19871817387a19741973191402130817387a14031327087a3914375a1a37143717031 3 7 (-22143845714880) box27686_11_gram245 box27686_11_gram246
private theorem box27686_11_gram244_checked : box27686_11_gram244.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram242_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram244_run box27686_11_gram244_left_eq box27686_11_gram244_right_eq box27686_11_gram245_checked box27686_11_gram246_checked

def box27686_11_gram242 : Tree 12 := .split 4 0x437575a154a1a471 1 7 (-89453929917239) box27686_11_gram243 box27686_11_gram244
private theorem box27686_11_gram242_checked : box27686_11_gram242.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram238_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram242_run box27686_11_gram242_left_eq box27686_11_gram242_right_eq box27686_11_gram243_checked box27686_11_gram244_checked

def box27686_11_gram238 : Tree 12 := .split 0 0x0 1 10 (89453929917238) box27686_11_gram239 box27686_11_gram242
private theorem box27686_11_gram238_checked : box27686_11_gram238.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram237_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram238_run box27686_11_gram238_left_eq box27686_11_gram238_right_eq box27686_11_gram239_checked box27686_11_gram242_checked

private theorem box27686_11_gram247_run : box27686_11_gram237_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram237_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram237_right

private def box27686_11_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram237_right 0 0 1 10 (89453929917238) false).map Grid.toRows)
private def box27686_11_gram247_left : Option (Grid 12) := box27686_11_gram247_leftRows.map Grid.ofRows
private theorem box27686_11_gram247_left_eq : splitChild? row27686Orientation.signs box27686_11_gram237_right 0 0 1 10 (89453929917238) false = box27686_11_gram247_left := by decide +kernel

private def box27686_11_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram237_right 0 0 1 10 (89453929917238) true).map Grid.toRows)
private def box27686_11_gram247_right : Option (Grid 12) := box27686_11_gram247_rightRows.map Grid.ofRows
private theorem box27686_11_gram247_right_eq : splitChild? row27686Orientation.signs box27686_11_gram237_right 0 0 1 10 (89453929917238) true = box27686_11_gram247_right := by decide +kernel

private def box27686_11_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram247_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_11_gram248_run0 : Option (Grid 12) := box27686_11_gram248_run0Rows.map Grid.ofRows
private theorem box27686_11_gram248_run0_eq : (box27686_11_gram247_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_11_gram248_run0 := by decide +kernel

private theorem box27686_11_gram248_run : box27686_11_gram247_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_11_gram248_run0 :=
  box27686_11_gram248_run0_eq

private def box27686_11_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram248_run0 0 0 1 7 (-89453929917239) false).map Grid.toRows)
private def box27686_11_gram248_left : Option (Grid 12) := box27686_11_gram248_leftRows.map Grid.ofRows
private theorem box27686_11_gram248_left_eq : splitChild? row27686Orientation.signs box27686_11_gram248_run0 0 0 1 7 (-89453929917239) false = box27686_11_gram248_left := by decide +kernel

private def box27686_11_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram248_run0 0 0 1 7 (-89453929917239) true).map Grid.toRows)
private def box27686_11_gram248_right : Option (Grid 12) := box27686_11_gram248_rightRows.map Grid.ofRows
private theorem box27686_11_gram248_right_eq : splitChild? row27686Orientation.signs box27686_11_gram248_run0 0 0 1 7 (-89453929917239) true = box27686_11_gram248_right := by decide +kernel

private def box27686_11_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram248_left.bind (run row27686Orientation.signs 13 0x81748490984084a7807387a1403187a38493a471a37143717031))).map Grid.toRows)
private def box27686_11_gram249_run0 : Option (Grid 12) := box27686_11_gram249_run0Rows.map Grid.ofRows
private theorem box27686_11_gram249_run0_eq : (box27686_11_gram248_left.bind (run row27686Orientation.signs 13 0x81748490984084a7807387a1403187a38493a471a37143717031)) = box27686_11_gram249_run0 := by decide +kernel

private theorem box27686_11_gram249_run : box27686_11_gram248_left.bind (run row27686Orientation.signs 13 0x81748490984084a7807387a1403187a38493a471a37143717031) = box27686_11_gram249_run0 :=
  box27686_11_gram249_run0_eq

def box27686_11_gram249 : Tree 12 := .close 13 0x81748490984084a7807387a1403187a38493a471a37143717031
private theorem box27686_11_gram249_checked : box27686_11_gram249.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram248_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram249_run (by decide +kernel)

private def box27686_11_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram248_right.bind (run row27686Orientation.signs 28 0x91879873917387a1874197317184917484939783817387a18471974198108473817380739143703287a143713270437587a35471a3717031))).map Grid.toRows)
private def box27686_11_gram250_run0 : Option (Grid 12) := box27686_11_gram250_run0Rows.map Grid.ofRows
private theorem box27686_11_gram250_run0_eq : (box27686_11_gram248_right.bind (run row27686Orientation.signs 28 0x91879873917387a1874197317184917484939783817387a18471974198108473817380739143703287a143713270437587a35471a3717031)) = box27686_11_gram250_run0 := by decide +kernel

private theorem box27686_11_gram250_run : box27686_11_gram248_right.bind (run row27686Orientation.signs 28 0x91879873917387a1874197317184917484939783817387a18471974198108473817380739143703287a143713270437587a35471a3717031) = box27686_11_gram250_run0 :=
  box27686_11_gram250_run0_eq

def box27686_11_gram250 : Tree 12 := .close 28 0x91879873917387a1874197317184917484939783817387a18471974198108473817380739143703287a143713270437587a35471a3717031
private theorem box27686_11_gram250_checked : box27686_11_gram250.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram248_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram250_run (by decide +kernel)

def box27686_11_gram248 : Tree 12 := .split 4 0x437575a154a1a471 1 7 (-89453929917239) box27686_11_gram249 box27686_11_gram250
private theorem box27686_11_gram248_checked : box27686_11_gram248.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram247_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram248_run box27686_11_gram248_left_eq box27686_11_gram248_right_eq box27686_11_gram249_checked box27686_11_gram250_checked

private def box27686_11_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram247_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_11_gram251_run0 : Option (Grid 12) := box27686_11_gram251_run0Rows.map Grid.ofRows
private theorem box27686_11_gram251_run0_eq : (box27686_11_gram247_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_11_gram251_run0 := by decide +kernel

private theorem box27686_11_gram251_run : box27686_11_gram247_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_11_gram251_run0 :=
  box27686_11_gram251_run0_eq

private def box27686_11_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram251_run0 0 0 1 7 (-89453929917239) false).map Grid.toRows)
private def box27686_11_gram251_left : Option (Grid 12) := box27686_11_gram251_leftRows.map Grid.ofRows
private theorem box27686_11_gram251_left_eq : splitChild? row27686Orientation.signs box27686_11_gram251_run0 0 0 1 7 (-89453929917239) false = box27686_11_gram251_left := by decide +kernel

private def box27686_11_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram251_run0 0 0 1 7 (-89453929917239) true).map Grid.toRows)
private def box27686_11_gram251_right : Option (Grid 12) := box27686_11_gram251_rightRows.map Grid.ofRows
private theorem box27686_11_gram251_right_eq : splitChild? row27686Orientation.signs box27686_11_gram251_run0 0 0 1 7 (-89453929917239) true = box27686_11_gram251_right := by decide +kernel

private def box27686_11_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram251_left.bind (run row27686Orientation.signs 21 0x8174849387a1439181308091981091749783807387a198108173807387a187a3a3419143a47143717031))).map Grid.toRows)
private def box27686_11_gram252_run0 : Option (Grid 12) := box27686_11_gram252_run0Rows.map Grid.ofRows
private theorem box27686_11_gram252_run0_eq : (box27686_11_gram251_left.bind (run row27686Orientation.signs 21 0x8174849387a1439181308091981091749783807387a198108173807387a187a3a3419143a47143717031)) = box27686_11_gram252_run0 := by decide +kernel

private theorem box27686_11_gram252_run : box27686_11_gram251_left.bind (run row27686Orientation.signs 21 0x8174849387a1439181308091981091749783807387a198108173807387a187a3a3419143a47143717031) = box27686_11_gram252_run0 :=
  box27686_11_gram252_run0_eq

def box27686_11_gram252 : Tree 12 := .close 21 0x8174849387a1439181308091981091749783807387a198108173807387a187a3a3419143a47143717031
private theorem box27686_11_gram252_checked : box27686_11_gram252.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram251_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram252_run (by decide +kernel)

private def box27686_11_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram251_right.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b562b78187413210b398b19852b6b2659174849397839873b573b2735273b75387a14391b7818741973121303210b398b198b7949174849397839873b57391738173217387a14391b7818741973121303210b398b19891749783987391738173217387a1874197319174b193b7839783817387a18741973121303210b39891748173217387a187419840213032108493978381732173807387a198402130817387a18471981084738173807387a13270817387a15371403187a3914375a1a37143717031))).map Grid.toRows)
private def box27686_11_gram253_run0 : Option (Grid 12) := box27686_11_gram253_run0Rows.map Grid.ofRows
private theorem box27686_11_gram253_run0_eq : (box27686_11_gram251_right.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b562b78187413210b398b19852b6b2659174849397839873b573b2735273b75387a14391b7818741973121303210b398b198b7949174849397839873b57391738173217387a14391b7818741973121303210b398b19891749783987391738173217387a1874197319174b193b7839783817387a18741973121303210b39891748173217387a187419840213032108493978381732173807387a198402130817387a18471981084738173807387a13270817387a15371403187a3914375a1a37143717031)) = box27686_11_gram253_run0 := by decide +kernel

private def box27686_11_gram253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram253_run0.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b562b78187413210b398b19852b6b2659174849397839873b573b2735273b75387a14391b7818741973121303210b398b198b7949174849397839873b57391738173217387a14391b7818741973121303210b398b19891749783987391738173217387a1874197319174b193b7839783817387a18741973121303210b398917481732173))).map Grid.toRows)
private def box27686_11_gram253_run32 : Option (Grid 12) := box27686_11_gram253_run32Rows.map Grid.ofRows
private theorem box27686_11_gram253_run32_eq : (box27686_11_gram253_run0.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b562b78187413210b398b19852b6b2659174849397839873b573b2735273b75387a14391b7818741973121303210b398b198b7949174849397839873b57391738173217387a14391b7818741973121303210b398b19891749783987391738173217387a1874197319174b193b7839783817387a18741973121303210b398917481732173)) = box27686_11_gram253_run32 := by decide +kernel

private def box27686_11_gram253_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram253_run32.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b562b78187413210b398b19852b6b2659174849397839873b573b2735273b75387a14391b7818741973121303210b398b198b7949174849397839873b573917381732173))).map Grid.toRows)
private def box27686_11_gram253_run64 : Option (Grid 12) := box27686_11_gram253_run64Rows.map Grid.ofRows
private theorem box27686_11_gram253_run64_eq : (box27686_11_gram253_run32.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b562b78187413210b398b19852b6b2659174849397839873b573b2735273b75387a14391b7818741973121303210b398b198b7949174849397839873b573917381732173)) = box27686_11_gram253_run64 := by decide +kernel

private def box27686_11_gram253_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram253_run64.bind (run row27686Orientation.signs 7 0x52b6b573b2735273b753b562b781))).map Grid.toRows)
private def box27686_11_gram253_run96 : Option (Grid 12) := box27686_11_gram253_run96Rows.map Grid.ofRows
private theorem box27686_11_gram253_run96_eq : (box27686_11_gram253_run64.bind (run row27686Orientation.signs 7 0x52b6b573b2735273b753b562b781)) = box27686_11_gram253_run96 := by decide +kernel

private theorem box27686_11_gram253_run : box27686_11_gram251_right.bind (run row27686Orientation.signs 103 0x52b6b573b2735273b753b562b78187413210b398b19852b6b2659174849397839873b573b2735273b75387a14391b7818741973121303210b398b198b7949174849397839873b57391738173217387a14391b7818741973121303210b398b19891749783987391738173217387a1874197319174b193b7839783817387a18741973121303210b39891748173217387a187419840213032108493978381732173807387a198402130817387a18471981084738173807387a13270817387a15371403187a3914375a1a37143717031) = box27686_11_gram253_run96 :=
  run_from_eq row27686Orientation.signs 32 71 0x52b6b573b2735273b753b562b78187413210b398b19852b6b2659174849397839873b573b2735273b75387a14391b7818741973121303210b398b198b7949174849397839873b57391738173217387a14391b7818741973121303210b398b19891749783987391738173217387a1874197319174b193b7839783817387a18741973121303210b39891748173217387a187419840213032108493978381732173807387a198402130817387a18471981084738173807387a13270817387a15371403187a3914375a1a37143717031 box27686_11_gram253_run0_eq (run_from_eq row27686Orientation.signs 32 39 0x52b6b573b2735273b753b562b78187413210b398b19852b6b2659174849397839873b573b2735273b75387a14391b7818741973121303210b398b198b7949174849397839873b57391738173217387a14391b7818741973121303210b398b19891749783987391738173217387a1874197319174b193b7839783817387a18741973121303210b398917481732173 box27686_11_gram253_run32_eq (run_from_eq row27686Orientation.signs 32 7 0x52b6b573b2735273b753b562b78187413210b398b19852b6b2659174849397839873b573b2735273b75387a14391b7818741973121303210b398b198b7949174849397839873b573917381732173 box27686_11_gram253_run64_eq (box27686_11_gram253_run96_eq)))

def box27686_11_gram253 : Tree 12 := .close 103 0x52b6b573b2735273b753b562b78187413210b398b19852b6b2659174849397839873b573b2735273b75387a14391b7818741973121303210b398b198b7949174849397839873b57391738173217387a14391b7818741973121303210b398b19891749783987391738173217387a1874197319174b193b7839783817387a18741973121303210b39891748173217387a187419840213032108493978381732173807387a198402130817387a18471981084738173807387a13270817387a15371403187a3914375a1a37143717031
private theorem box27686_11_gram253_checked : box27686_11_gram253.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram251_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram253_run (by decide +kernel)

def box27686_11_gram251 : Tree 12 := .split 4 0x437575a154a1a471 1 7 (-89453929917239) box27686_11_gram252 box27686_11_gram253
private theorem box27686_11_gram251_checked : box27686_11_gram251.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram247_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram251_run box27686_11_gram251_left_eq box27686_11_gram251_right_eq box27686_11_gram252_checked box27686_11_gram253_checked

def box27686_11_gram247 : Tree 12 := .split 0 0x0 1 10 (89453929917238) box27686_11_gram248 box27686_11_gram251
private theorem box27686_11_gram247_checked : box27686_11_gram247.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram237_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram247_run box27686_11_gram247_left_eq box27686_11_gram247_right_eq box27686_11_gram248_checked box27686_11_gram251_checked

def box27686_11_gram237 : Tree 12 := .split 0 0x0 3 7 (-10136038120407) box27686_11_gram238 box27686_11_gram247
private theorem box27686_11_gram237_checked : box27686_11_gram237.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram225_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram237_run box27686_11_gram237_left_eq box27686_11_gram237_right_eq box27686_11_gram238_checked box27686_11_gram247_checked

def box27686_11_gram225 : Tree 12 := .split 0 0x0 1 10 (66143816184664) box27686_11_gram226 box27686_11_gram237
theorem box27686_11_gram225_checked : box27686_11_gram225.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram224_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram225_run box27686_11_gram225_left_eq box27686_11_gram225_right_eq box27686_11_gram226_checked box27686_11_gram237_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
