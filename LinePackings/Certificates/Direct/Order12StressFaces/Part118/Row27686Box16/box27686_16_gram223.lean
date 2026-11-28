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
private theorem box27686_16_gram223_run : box27686_16_gram222_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram222_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram222_left

private def box27686_16_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram222_left 0 0 1 7 (-68405297885430) false).map Grid.toRows)
private def box27686_16_gram223_left : Option (Grid 12) := box27686_16_gram223_leftRows.map Grid.ofRows
private theorem box27686_16_gram223_left_eq : splitChild? row27686Orientation.signs box27686_16_gram222_left 0 0 1 7 (-68405297885430) false = box27686_16_gram223_left := by decide +kernel

private def box27686_16_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram222_left 0 0 1 7 (-68405297885430) true).map Grid.toRows)
private def box27686_16_gram223_right : Option (Grid 12) := box27686_16_gram223_rightRows.map Grid.ofRows
private theorem box27686_16_gram223_right_eq : splitChild? row27686Orientation.signs box27686_16_gram222_left 0 0 1 7 (-68405297885430) true = box27686_16_gram223_right := by decide +kernel

private theorem box27686_16_gram224_run : box27686_16_gram223_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram223_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram223_left

private def box27686_16_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram223_left 0 0 1 10 (68405297885429) false).map Grid.toRows)
private def box27686_16_gram224_left : Option (Grid 12) := box27686_16_gram224_leftRows.map Grid.ofRows
private theorem box27686_16_gram224_left_eq : splitChild? row27686Orientation.signs box27686_16_gram223_left 0 0 1 10 (68405297885429) false = box27686_16_gram224_left := by decide +kernel

private def box27686_16_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram223_left 0 0 1 10 (68405297885429) true).map Grid.toRows)
private def box27686_16_gram224_right : Option (Grid 12) := box27686_16_gram224_rightRows.map Grid.ofRows
private theorem box27686_16_gram224_right_eq : splitChild? row27686Orientation.signs box27686_16_gram223_left 0 0 1 10 (68405297885429) true = box27686_16_gram224_right := by decide +kernel

private theorem box27686_16_gram225_run : box27686_16_gram224_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram224_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram224_left

private def box27686_16_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram224_left 0 0 3 7 (-55696100988785) false).map Grid.toRows)
private def box27686_16_gram225_left : Option (Grid 12) := box27686_16_gram225_leftRows.map Grid.ofRows
private theorem box27686_16_gram225_left_eq : splitChild? row27686Orientation.signs box27686_16_gram224_left 0 0 3 7 (-55696100988785) false = box27686_16_gram225_left := by decide +kernel

private def box27686_16_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram224_left 0 0 3 7 (-55696100988785) true).map Grid.toRows)
private def box27686_16_gram225_right : Option (Grid 12) := box27686_16_gram225_rightRows.map Grid.ofRows
private theorem box27686_16_gram225_right_eq : splitChild? row27686Orientation.signs box27686_16_gram224_left 0 0 3 7 (-55696100988785) true = box27686_16_gram225_right := by decide +kernel

private def box27686_16_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram225_left.bind (run row27686Orientation.signs 6 0x714343717341439191749731))).map Grid.toRows)
private def box27686_16_gram226_run0 : Option (Grid 12) := box27686_16_gram226_run0Rows.map Grid.ofRows
private theorem box27686_16_gram226_run0_eq : (box27686_16_gram225_left.bind (run row27686Orientation.signs 6 0x714343717341439191749731)) = box27686_16_gram226_run0 := by decide +kernel

private theorem box27686_16_gram226_run : box27686_16_gram225_left.bind (run row27686Orientation.signs 6 0x714343717341439191749731) = box27686_16_gram226_run0 :=
  box27686_16_gram226_run0_eq

def box27686_16_gram226 : Tree 12 := .close 6 0x714343717341439191749731
private theorem box27686_16_gram226_checked : box27686_16_gram226.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram225_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram226_run (by decide +kernel)

private theorem box27686_16_gram227_run : box27686_16_gram225_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram225_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram225_right

private def box27686_16_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram225_right 0 0 1 7 (-91492429629099) false).map Grid.toRows)
private def box27686_16_gram227_left : Option (Grid 12) := box27686_16_gram227_leftRows.map Grid.ofRows
private theorem box27686_16_gram227_left_eq : splitChild? row27686Orientation.signs box27686_16_gram225_right 0 0 1 7 (-91492429629099) false = box27686_16_gram227_left := by decide +kernel

private def box27686_16_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram225_right 0 0 1 7 (-91492429629099) true).map Grid.toRows)
private def box27686_16_gram227_right : Option (Grid 12) := box27686_16_gram227_rightRows.map Grid.ofRows
private theorem box27686_16_gram227_right_eq : splitChild? row27686Orientation.signs box27686_16_gram225_right 0 0 1 7 (-91492429629099) true = box27686_16_gram227_right := by decide +kernel

private def box27686_16_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram227_left.bind (run row27686Orientation.signs 6 0x714343717341439191749731))).map Grid.toRows)
private def box27686_16_gram228_run0 : Option (Grid 12) := box27686_16_gram228_run0Rows.map Grid.ofRows
private theorem box27686_16_gram228_run0_eq : (box27686_16_gram227_left.bind (run row27686Orientation.signs 6 0x714343717341439191749731)) = box27686_16_gram228_run0 := by decide +kernel

private theorem box27686_16_gram228_run : box27686_16_gram227_left.bind (run row27686Orientation.signs 6 0x714343717341439191749731) = box27686_16_gram228_run0 :=
  box27686_16_gram228_run0_eq

def box27686_16_gram228 : Tree 12 := .close 6 0x714343717341439191749731
private theorem box27686_16_gram228_checked : box27686_16_gram228.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram227_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram228_run (by decide +kernel)

private def box27686_16_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram227_right.bind (run row27686Orientation.signs 5 0x31744371439191749731))).map Grid.toRows)
private def box27686_16_gram229_run0 : Option (Grid 12) := box27686_16_gram229_run0Rows.map Grid.ofRows
private theorem box27686_16_gram229_run0_eq : (box27686_16_gram227_right.bind (run row27686Orientation.signs 5 0x31744371439191749731)) = box27686_16_gram229_run0 := by decide +kernel

private theorem box27686_16_gram229_run : box27686_16_gram227_right.bind (run row27686Orientation.signs 5 0x31744371439191749731) = box27686_16_gram229_run0 :=
  box27686_16_gram229_run0_eq

def box27686_16_gram229 : Tree 12 := .close 5 0x31744371439191749731
private theorem box27686_16_gram229_checked : box27686_16_gram229.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram227_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram229_run (by decide +kernel)

def box27686_16_gram227 : Tree 12 := .split 0 0x0 1 7 (-91492429629099) box27686_16_gram228 box27686_16_gram229
private theorem box27686_16_gram227_checked : box27686_16_gram227.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram225_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram227_run box27686_16_gram227_left_eq box27686_16_gram227_right_eq box27686_16_gram228_checked box27686_16_gram229_checked

def box27686_16_gram225 : Tree 12 := .split 0 0x0 3 7 (-55696100988785) box27686_16_gram226 box27686_16_gram227
private theorem box27686_16_gram225_checked : box27686_16_gram225.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram224_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram225_run box27686_16_gram225_left_eq box27686_16_gram225_right_eq box27686_16_gram226_checked box27686_16_gram227_checked

private theorem box27686_16_gram230_run : box27686_16_gram224_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram224_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram224_right

private def box27686_16_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram224_right 0 0 3 7 (-55696100988785) false).map Grid.toRows)
private def box27686_16_gram230_left : Option (Grid 12) := box27686_16_gram230_leftRows.map Grid.ofRows
private theorem box27686_16_gram230_left_eq : splitChild? row27686Orientation.signs box27686_16_gram224_right 0 0 3 7 (-55696100988785) false = box27686_16_gram230_left := by decide +kernel

private def box27686_16_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram224_right 0 0 3 7 (-55696100988785) true).map Grid.toRows)
private def box27686_16_gram230_right : Option (Grid 12) := box27686_16_gram230_rightRows.map Grid.ofRows
private theorem box27686_16_gram230_right_eq : splitChild? row27686Orientation.signs box27686_16_gram224_right 0 0 3 7 (-55696100988785) true = box27686_16_gram230_right := by decide +kernel

private def box27686_16_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram230_left.bind (run row27686Orientation.signs 6 0x714343717341439191749731))).map Grid.toRows)
private def box27686_16_gram231_run0 : Option (Grid 12) := box27686_16_gram231_run0Rows.map Grid.ofRows
private theorem box27686_16_gram231_run0_eq : (box27686_16_gram230_left.bind (run row27686Orientation.signs 6 0x714343717341439191749731)) = box27686_16_gram231_run0 := by decide +kernel

private theorem box27686_16_gram231_run : box27686_16_gram230_left.bind (run row27686Orientation.signs 6 0x714343717341439191749731) = box27686_16_gram231_run0 :=
  box27686_16_gram231_run0_eq

def box27686_16_gram231 : Tree 12 := .close 6 0x714343717341439191749731
private theorem box27686_16_gram231_checked : box27686_16_gram231.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram230_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram231_run (by decide +kernel)

private theorem box27686_16_gram232_run : box27686_16_gram230_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram230_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram230_right

private def box27686_16_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram230_right 0 0 1 10 (91492429629098) false).map Grid.toRows)
private def box27686_16_gram232_left : Option (Grid 12) := box27686_16_gram232_leftRows.map Grid.ofRows
private theorem box27686_16_gram232_left_eq : splitChild? row27686Orientation.signs box27686_16_gram230_right 0 0 1 10 (91492429629098) false = box27686_16_gram232_left := by decide +kernel

private def box27686_16_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram230_right 0 0 1 10 (91492429629098) true).map Grid.toRows)
private def box27686_16_gram232_right : Option (Grid 12) := box27686_16_gram232_rightRows.map Grid.ofRows
private theorem box27686_16_gram232_right_eq : splitChild? row27686Orientation.signs box27686_16_gram230_right 0 0 1 10 (91492429629098) true = box27686_16_gram232_right := by decide +kernel

private def box27686_16_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram232_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_16_gram233_run0 : Option (Grid 12) := box27686_16_gram233_run0Rows.map Grid.ofRows
private theorem box27686_16_gram233_run0_eq : (box27686_16_gram232_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_16_gram233_run0 := by decide +kernel

private theorem box27686_16_gram233_run : box27686_16_gram232_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_16_gram233_run0 :=
  box27686_16_gram233_run0_eq

private def box27686_16_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram233_run0 0 0 1 7 (-91492429629099) false).map Grid.toRows)
private def box27686_16_gram233_left : Option (Grid 12) := box27686_16_gram233_leftRows.map Grid.ofRows
private theorem box27686_16_gram233_left_eq : splitChild? row27686Orientation.signs box27686_16_gram233_run0 0 0 1 7 (-91492429629099) false = box27686_16_gram233_left := by decide +kernel

private def box27686_16_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram233_run0 0 0 1 7 (-91492429629099) true).map Grid.toRows)
private def box27686_16_gram233_right : Option (Grid 12) := box27686_16_gram233_rightRows.map Grid.ofRows
private theorem box27686_16_gram233_right_eq : splitChild? row27686Orientation.signs box27686_16_gram233_run0 0 0 1 7 (-91492429629099) true = box27686_16_gram233_right := by decide +kernel

private def box27686_16_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram233_left.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_16_gram234_run0 : Option (Grid 12) := box27686_16_gram234_run0Rows.map Grid.ofRows
private theorem box27686_16_gram234_run0_eq : (box27686_16_gram233_left.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_16_gram234_run0 := by decide +kernel

private theorem box27686_16_gram234_run : box27686_16_gram233_left.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_16_gram234_run0 :=
  box27686_16_gram234_run0_eq

def box27686_16_gram234 : Tree 12 := .close 3 0x714343717341
private theorem box27686_16_gram234_checked : box27686_16_gram234.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram233_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram234_run (by decide +kernel)

private def box27686_16_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram233_right.bind (run row27686Orientation.signs 2 0x31744371))).map Grid.toRows)
private def box27686_16_gram235_run0 : Option (Grid 12) := box27686_16_gram235_run0Rows.map Grid.ofRows
private theorem box27686_16_gram235_run0_eq : (box27686_16_gram233_right.bind (run row27686Orientation.signs 2 0x31744371)) = box27686_16_gram235_run0 := by decide +kernel

private theorem box27686_16_gram235_run : box27686_16_gram233_right.bind (run row27686Orientation.signs 2 0x31744371) = box27686_16_gram235_run0 :=
  box27686_16_gram235_run0_eq

def box27686_16_gram235 : Tree 12 := .close 2 0x31744371
private theorem box27686_16_gram235_checked : box27686_16_gram235.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram233_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram235_run (by decide +kernel)

def box27686_16_gram233 : Tree 12 := .split 4 0x437575a154a1a471 1 7 (-91492429629099) box27686_16_gram234 box27686_16_gram235
private theorem box27686_16_gram233_checked : box27686_16_gram233.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram232_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram233_run box27686_16_gram233_left_eq box27686_16_gram233_right_eq box27686_16_gram234_checked box27686_16_gram235_checked

private def box27686_16_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram232_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_16_gram236_run0 : Option (Grid 12) := box27686_16_gram236_run0Rows.map Grid.ofRows
private theorem box27686_16_gram236_run0_eq : (box27686_16_gram232_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_16_gram236_run0 := by decide +kernel

private theorem box27686_16_gram236_run : box27686_16_gram232_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_16_gram236_run0 :=
  box27686_16_gram236_run0_eq

private def box27686_16_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram236_run0 0 0 1 7 (-91492429629099) false).map Grid.toRows)
private def box27686_16_gram236_left : Option (Grid 12) := box27686_16_gram236_leftRows.map Grid.ofRows
private theorem box27686_16_gram236_left_eq : splitChild? row27686Orientation.signs box27686_16_gram236_run0 0 0 1 7 (-91492429629099) false = box27686_16_gram236_left := by decide +kernel

private def box27686_16_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram236_run0 0 0 1 7 (-91492429629099) true).map Grid.toRows)
private def box27686_16_gram236_right : Option (Grid 12) := box27686_16_gram236_rightRows.map Grid.ofRows
private theorem box27686_16_gram236_right_eq : splitChild? row27686Orientation.signs box27686_16_gram236_run0 0 0 1 7 (-91492429629099) true = box27686_16_gram236_right := by decide +kernel

private def box27686_16_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram236_left.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_16_gram237_run0 : Option (Grid 12) := box27686_16_gram237_run0Rows.map Grid.ofRows
private theorem box27686_16_gram237_run0_eq : (box27686_16_gram236_left.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_16_gram237_run0 := by decide +kernel

private theorem box27686_16_gram237_run : box27686_16_gram236_left.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_16_gram237_run0 :=
  box27686_16_gram237_run0_eq

def box27686_16_gram237 : Tree 12 := .close 3 0x714343717341
private theorem box27686_16_gram237_checked : box27686_16_gram237.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram236_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram237_run (by decide +kernel)

private def box27686_16_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram236_right.bind (run row27686Orientation.signs 2 0x31744371))).map Grid.toRows)
private def box27686_16_gram238_run0 : Option (Grid 12) := box27686_16_gram238_run0Rows.map Grid.ofRows
private theorem box27686_16_gram238_run0_eq : (box27686_16_gram236_right.bind (run row27686Orientation.signs 2 0x31744371)) = box27686_16_gram238_run0 := by decide +kernel

private theorem box27686_16_gram238_run : box27686_16_gram236_right.bind (run row27686Orientation.signs 2 0x31744371) = box27686_16_gram238_run0 :=
  box27686_16_gram238_run0_eq

def box27686_16_gram238 : Tree 12 := .close 2 0x31744371
private theorem box27686_16_gram238_checked : box27686_16_gram238.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram236_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram238_run (by decide +kernel)

def box27686_16_gram236 : Tree 12 := .split 4 0x437575a154a1a471 1 7 (-91492429629099) box27686_16_gram237 box27686_16_gram238
private theorem box27686_16_gram236_checked : box27686_16_gram236.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram232_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram236_run box27686_16_gram236_left_eq box27686_16_gram236_right_eq box27686_16_gram237_checked box27686_16_gram238_checked

def box27686_16_gram232 : Tree 12 := .split 0 0x0 1 10 (91492429629098) box27686_16_gram233 box27686_16_gram236
private theorem box27686_16_gram232_checked : box27686_16_gram232.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram230_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram232_run box27686_16_gram232_left_eq box27686_16_gram232_right_eq box27686_16_gram233_checked box27686_16_gram236_checked

def box27686_16_gram230 : Tree 12 := .split 0 0x0 3 7 (-55696100988785) box27686_16_gram231 box27686_16_gram232
private theorem box27686_16_gram230_checked : box27686_16_gram230.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram224_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram230_run box27686_16_gram230_left_eq box27686_16_gram230_right_eq box27686_16_gram231_checked box27686_16_gram232_checked

def box27686_16_gram224 : Tree 12 := .split 0 0x0 1 10 (68405297885429) box27686_16_gram225 box27686_16_gram230
private theorem box27686_16_gram224_checked : box27686_16_gram224.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram223_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram224_run box27686_16_gram224_left_eq box27686_16_gram224_right_eq box27686_16_gram225_checked box27686_16_gram230_checked

private def box27686_16_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram223_right.bind (run row27686Orientation.signs 4 0x2130703232707031))).map Grid.toRows)
private def box27686_16_gram239_run0 : Option (Grid 12) := box27686_16_gram239_run0Rows.map Grid.ofRows
private theorem box27686_16_gram239_run0_eq : (box27686_16_gram223_right.bind (run row27686Orientation.signs 4 0x2130703232707031)) = box27686_16_gram239_run0 := by decide +kernel

private theorem box27686_16_gram239_run : box27686_16_gram223_right.bind (run row27686Orientation.signs 4 0x2130703232707031) = box27686_16_gram239_run0 :=
  box27686_16_gram239_run0_eq

private def box27686_16_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram239_run0 0 0 1 10 (68405297885429) false).map Grid.toRows)
private def box27686_16_gram239_left : Option (Grid 12) := box27686_16_gram239_leftRows.map Grid.ofRows
private theorem box27686_16_gram239_left_eq : splitChild? row27686Orientation.signs box27686_16_gram239_run0 0 0 1 10 (68405297885429) false = box27686_16_gram239_left := by decide +kernel

private def box27686_16_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram239_run0 0 0 1 10 (68405297885429) true).map Grid.toRows)
private def box27686_16_gram239_right : Option (Grid 12) := box27686_16_gram239_rightRows.map Grid.ofRows
private theorem box27686_16_gram239_right_eq : splitChild? row27686Orientation.signs box27686_16_gram239_run0 0 0 1 10 (68405297885429) true = box27686_16_gram239_right := by decide +kernel

private theorem box27686_16_gram240_run : box27686_16_gram239_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram239_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram239_left

private def box27686_16_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram239_left 0 0 3 7 (-55696100988785) false).map Grid.toRows)
private def box27686_16_gram240_left : Option (Grid 12) := box27686_16_gram240_leftRows.map Grid.ofRows
private theorem box27686_16_gram240_left_eq : splitChild? row27686Orientation.signs box27686_16_gram239_left 0 0 3 7 (-55696100988785) false = box27686_16_gram240_left := by decide +kernel

private def box27686_16_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram239_left 0 0 3 7 (-55696100988785) true).map Grid.toRows)
private def box27686_16_gram240_right : Option (Grid 12) := box27686_16_gram240_rightRows.map Grid.ofRows
private theorem box27686_16_gram240_right_eq : splitChild? row27686Orientation.signs box27686_16_gram239_left 0 0 3 7 (-55696100988785) true = box27686_16_gram240_right := by decide +kernel

private def box27686_16_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram240_left.bind (run row27686Orientation.signs 13 0x73212130712032102173703232702130321021a7a27370323270))).map Grid.toRows)
private def box27686_16_gram241_run0 : Option (Grid 12) := box27686_16_gram241_run0Rows.map Grid.ofRows
private theorem box27686_16_gram241_run0_eq : (box27686_16_gram240_left.bind (run row27686Orientation.signs 13 0x73212130712032102173703232702130321021a7a27370323270)) = box27686_16_gram241_run0 := by decide +kernel

private theorem box27686_16_gram241_run : box27686_16_gram240_left.bind (run row27686Orientation.signs 13 0x73212130712032102173703232702130321021a7a27370323270) = box27686_16_gram241_run0 :=
  box27686_16_gram241_run0_eq

def box27686_16_gram241 : Tree 12 := .close 13 0x73212130712032102173703232702130321021a7a27370323270
private theorem box27686_16_gram241_checked : box27686_16_gram241.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram240_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram241_run (by decide +kernel)

private def box27686_16_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram240_right.bind (run row27686Orientation.signs 8 0x73212130321021732130321021733270))).map Grid.toRows)
private def box27686_16_gram242_run0 : Option (Grid 12) := box27686_16_gram242_run0Rows.map Grid.ofRows
private theorem box27686_16_gram242_run0_eq : (box27686_16_gram240_right.bind (run row27686Orientation.signs 8 0x73212130321021732130321021733270)) = box27686_16_gram242_run0 := by decide +kernel

private theorem box27686_16_gram242_run : box27686_16_gram240_right.bind (run row27686Orientation.signs 8 0x73212130321021732130321021733270) = box27686_16_gram242_run0 :=
  box27686_16_gram242_run0_eq

def box27686_16_gram242 : Tree 12 := .close 8 0x73212130321021732130321021733270
private theorem box27686_16_gram242_checked : box27686_16_gram242.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram240_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram242_run (by decide +kernel)

def box27686_16_gram240 : Tree 12 := .split 0 0x0 3 7 (-55696100988785) box27686_16_gram241 box27686_16_gram242
private theorem box27686_16_gram240_checked : box27686_16_gram240.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram239_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram240_run box27686_16_gram240_left_eq box27686_16_gram240_right_eq box27686_16_gram241_checked box27686_16_gram242_checked

private theorem box27686_16_gram243_run : box27686_16_gram239_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram239_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram239_right

private def box27686_16_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram239_right 0 0 3 7 (-55696100988785) false).map Grid.toRows)
private def box27686_16_gram243_left : Option (Grid 12) := box27686_16_gram243_leftRows.map Grid.ofRows
private theorem box27686_16_gram243_left_eq : splitChild? row27686Orientation.signs box27686_16_gram239_right 0 0 3 7 (-55696100988785) false = box27686_16_gram243_left := by decide +kernel

private def box27686_16_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram239_right 0 0 3 7 (-55696100988785) true).map Grid.toRows)
private def box27686_16_gram243_right : Option (Grid 12) := box27686_16_gram243_rightRows.map Grid.ofRows
private theorem box27686_16_gram243_right_eq : splitChild? row27686Orientation.signs box27686_16_gram239_right 0 0 3 7 (-55696100988785) true = box27686_16_gram243_right := by decide +kernel

private def box27686_16_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram243_left.bind (run row27686Orientation.signs 7 0x3271213032102173327070323270))).map Grid.toRows)
private def box27686_16_gram244_run0 : Option (Grid 12) := box27686_16_gram244_run0Rows.map Grid.ofRows
private theorem box27686_16_gram244_run0_eq : (box27686_16_gram243_left.bind (run row27686Orientation.signs 7 0x3271213032102173327070323270)) = box27686_16_gram244_run0 := by decide +kernel

private theorem box27686_16_gram244_run : box27686_16_gram243_left.bind (run row27686Orientation.signs 7 0x3271213032102173327070323270) = box27686_16_gram244_run0 :=
  box27686_16_gram244_run0_eq

def box27686_16_gram244 : Tree 12 := .close 7 0x3271213032102173327070323270
private theorem box27686_16_gram244_checked : box27686_16_gram244.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram243_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram244_run (by decide +kernel)

private def box27686_16_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram243_right.bind (run row27686Orientation.signs 8 0x73212130321021732130321021733270))).map Grid.toRows)
private def box27686_16_gram245_run0 : Option (Grid 12) := box27686_16_gram245_run0Rows.map Grid.ofRows
private theorem box27686_16_gram245_run0_eq : (box27686_16_gram243_right.bind (run row27686Orientation.signs 8 0x73212130321021732130321021733270)) = box27686_16_gram245_run0 := by decide +kernel

private theorem box27686_16_gram245_run : box27686_16_gram243_right.bind (run row27686Orientation.signs 8 0x73212130321021732130321021733270) = box27686_16_gram245_run0 :=
  box27686_16_gram245_run0_eq

def box27686_16_gram245 : Tree 12 := .close 8 0x73212130321021732130321021733270
private theorem box27686_16_gram245_checked : box27686_16_gram245.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram243_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram245_run (by decide +kernel)

def box27686_16_gram243 : Tree 12 := .split 0 0x0 3 7 (-55696100988785) box27686_16_gram244 box27686_16_gram245
private theorem box27686_16_gram243_checked : box27686_16_gram243.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram239_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram243_run box27686_16_gram243_left_eq box27686_16_gram243_right_eq box27686_16_gram244_checked box27686_16_gram245_checked

def box27686_16_gram239 : Tree 12 := .split 4 0x2130703232707031 1 10 (68405297885429) box27686_16_gram240 box27686_16_gram243
private theorem box27686_16_gram239_checked : box27686_16_gram239.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram223_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram239_run box27686_16_gram239_left_eq box27686_16_gram239_right_eq box27686_16_gram240_checked box27686_16_gram243_checked

def box27686_16_gram223 : Tree 12 := .split 0 0x0 1 7 (-68405297885430) box27686_16_gram224 box27686_16_gram239
theorem box27686_16_gram223_checked : box27686_16_gram223.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram222_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram223_run box27686_16_gram223_left_eq box27686_16_gram223_right_eq box27686_16_gram224_checked box27686_16_gram239_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
