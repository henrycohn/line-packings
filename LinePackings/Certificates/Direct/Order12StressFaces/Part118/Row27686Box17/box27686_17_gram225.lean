module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_17_gram225_run : box27686_17_gram224_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram224_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram224_left

private def box27686_17_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram224_left 0 0 1 7 (-68858685215995) false).map Grid.toRows)
private def box27686_17_gram225_left : Option (Grid 12) := box27686_17_gram225_leftRows.map Grid.ofRows
private theorem box27686_17_gram225_left_eq : splitChild? row27686Orientation.signs box27686_17_gram224_left 0 0 1 7 (-68858685215995) false = box27686_17_gram225_left := by decide +kernel

private def box27686_17_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram224_left 0 0 1 7 (-68858685215995) true).map Grid.toRows)
private def box27686_17_gram225_right : Option (Grid 12) := box27686_17_gram225_rightRows.map Grid.ofRows
private theorem box27686_17_gram225_right_eq : splitChild? row27686Orientation.signs box27686_17_gram224_left 0 0 1 7 (-68858685215995) true = box27686_17_gram225_right := by decide +kernel

private theorem box27686_17_gram226_run : box27686_17_gram225_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram225_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram225_left

private def box27686_17_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram225_left 0 0 1 10 (68858685215994) false).map Grid.toRows)
private def box27686_17_gram226_left : Option (Grid 12) := box27686_17_gram226_leftRows.map Grid.ofRows
private theorem box27686_17_gram226_left_eq : splitChild? row27686Orientation.signs box27686_17_gram225_left 0 0 1 10 (68858685215994) false = box27686_17_gram226_left := by decide +kernel

private def box27686_17_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram225_left 0 0 1 10 (68858685215994) true).map Grid.toRows)
private def box27686_17_gram226_right : Option (Grid 12) := box27686_17_gram226_rightRows.map Grid.ofRows
private theorem box27686_17_gram226_right_eq : splitChild? row27686Orientation.signs box27686_17_gram225_left 0 0 1 10 (68858685215994) true = box27686_17_gram226_right := by decide +kernel

private theorem box27686_17_gram227_run : box27686_17_gram226_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram226_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram226_left

private def box27686_17_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram226_left 0 0 3 7 (-55197468148198) false).map Grid.toRows)
private def box27686_17_gram227_left : Option (Grid 12) := box27686_17_gram227_leftRows.map Grid.ofRows
private theorem box27686_17_gram227_left_eq : splitChild? row27686Orientation.signs box27686_17_gram226_left 0 0 3 7 (-55197468148198) false = box27686_17_gram227_left := by decide +kernel

private def box27686_17_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram226_left 0 0 3 7 (-55197468148198) true).map Grid.toRows)
private def box27686_17_gram227_right : Option (Grid 12) := box27686_17_gram227_rightRows.map Grid.ofRows
private theorem box27686_17_gram227_right_eq : splitChild? row27686Orientation.signs box27686_17_gram226_left 0 0 3 7 (-55197468148198) true = box27686_17_gram227_right := by decide +kernel

private def box27686_17_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram227_left.bind (run row27686Orientation.signs 6 0x317443717341439191749731))).map Grid.toRows)
private def box27686_17_gram228_run0 : Option (Grid 12) := box27686_17_gram228_run0Rows.map Grid.ofRows
private theorem box27686_17_gram228_run0_eq : (box27686_17_gram227_left.bind (run row27686Orientation.signs 6 0x317443717341439191749731)) = box27686_17_gram228_run0 := by decide +kernel

private theorem box27686_17_gram228_run : box27686_17_gram227_left.bind (run row27686Orientation.signs 6 0x317443717341439191749731) = box27686_17_gram228_run0 :=
  box27686_17_gram228_run0_eq

def box27686_17_gram228 : Tree 12 := .close 6 0x317443717341439191749731
private theorem box27686_17_gram228_checked : box27686_17_gram228.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram227_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram228_run (by decide +kernel)

private theorem box27686_17_gram229_run : box27686_17_gram227_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram227_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram227_right

private def box27686_17_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram227_right 0 0 1 7 (-91901038730147) false).map Grid.toRows)
private def box27686_17_gram229_left : Option (Grid 12) := box27686_17_gram229_leftRows.map Grid.ofRows
private theorem box27686_17_gram229_left_eq : splitChild? row27686Orientation.signs box27686_17_gram227_right 0 0 1 7 (-91901038730147) false = box27686_17_gram229_left := by decide +kernel

private def box27686_17_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram227_right 0 0 1 7 (-91901038730147) true).map Grid.toRows)
private def box27686_17_gram229_right : Option (Grid 12) := box27686_17_gram229_rightRows.map Grid.ofRows
private theorem box27686_17_gram229_right_eq : splitChild? row27686Orientation.signs box27686_17_gram227_right 0 0 1 7 (-91901038730147) true = box27686_17_gram229_right := by decide +kernel

private def box27686_17_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram229_left.bind (run row27686Orientation.signs 6 0x317471434371439191749731))).map Grid.toRows)
private def box27686_17_gram230_run0 : Option (Grid 12) := box27686_17_gram230_run0Rows.map Grid.ofRows
private theorem box27686_17_gram230_run0_eq : (box27686_17_gram229_left.bind (run row27686Orientation.signs 6 0x317471434371439191749731)) = box27686_17_gram230_run0 := by decide +kernel

private theorem box27686_17_gram230_run : box27686_17_gram229_left.bind (run row27686Orientation.signs 6 0x317471434371439191749731) = box27686_17_gram230_run0 :=
  box27686_17_gram230_run0_eq

def box27686_17_gram230 : Tree 12 := .close 6 0x317471434371439191749731
private theorem box27686_17_gram230_checked : box27686_17_gram230.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram229_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram230_run (by decide +kernel)

private def box27686_17_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram229_right.bind (run row27686Orientation.signs 5 0x31744371439191749731))).map Grid.toRows)
private def box27686_17_gram231_run0 : Option (Grid 12) := box27686_17_gram231_run0Rows.map Grid.ofRows
private theorem box27686_17_gram231_run0_eq : (box27686_17_gram229_right.bind (run row27686Orientation.signs 5 0x31744371439191749731)) = box27686_17_gram231_run0 := by decide +kernel

private theorem box27686_17_gram231_run : box27686_17_gram229_right.bind (run row27686Orientation.signs 5 0x31744371439191749731) = box27686_17_gram231_run0 :=
  box27686_17_gram231_run0_eq

def box27686_17_gram231 : Tree 12 := .close 5 0x31744371439191749731
private theorem box27686_17_gram231_checked : box27686_17_gram231.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram229_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram231_run (by decide +kernel)

def box27686_17_gram229 : Tree 12 := .split 0 0x0 1 7 (-91901038730147) box27686_17_gram230 box27686_17_gram231
private theorem box27686_17_gram229_checked : box27686_17_gram229.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram227_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram229_run box27686_17_gram229_left_eq box27686_17_gram229_right_eq box27686_17_gram230_checked box27686_17_gram231_checked

def box27686_17_gram227 : Tree 12 := .split 0 0x0 3 7 (-55197468148198) box27686_17_gram228 box27686_17_gram229
private theorem box27686_17_gram227_checked : box27686_17_gram227.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram226_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram227_run box27686_17_gram227_left_eq box27686_17_gram227_right_eq box27686_17_gram228_checked box27686_17_gram229_checked

private theorem box27686_17_gram232_run : box27686_17_gram226_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram226_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram226_right

private def box27686_17_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram226_right 0 0 3 7 (-55197468148198) false).map Grid.toRows)
private def box27686_17_gram232_left : Option (Grid 12) := box27686_17_gram232_leftRows.map Grid.ofRows
private theorem box27686_17_gram232_left_eq : splitChild? row27686Orientation.signs box27686_17_gram226_right 0 0 3 7 (-55197468148198) false = box27686_17_gram232_left := by decide +kernel

private def box27686_17_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram226_right 0 0 3 7 (-55197468148198) true).map Grid.toRows)
private def box27686_17_gram232_right : Option (Grid 12) := box27686_17_gram232_rightRows.map Grid.ofRows
private theorem box27686_17_gram232_right_eq : splitChild? row27686Orientation.signs box27686_17_gram226_right 0 0 3 7 (-55197468148198) true = box27686_17_gram232_right := by decide +kernel

private def box27686_17_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram232_left.bind (run row27686Orientation.signs 6 0x317443717341439191749731))).map Grid.toRows)
private def box27686_17_gram233_run0 : Option (Grid 12) := box27686_17_gram233_run0Rows.map Grid.ofRows
private theorem box27686_17_gram233_run0_eq : (box27686_17_gram232_left.bind (run row27686Orientation.signs 6 0x317443717341439191749731)) = box27686_17_gram233_run0 := by decide +kernel

private theorem box27686_17_gram233_run : box27686_17_gram232_left.bind (run row27686Orientation.signs 6 0x317443717341439191749731) = box27686_17_gram233_run0 :=
  box27686_17_gram233_run0_eq

def box27686_17_gram233 : Tree 12 := .close 6 0x317443717341439191749731
private theorem box27686_17_gram233_checked : box27686_17_gram233.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram232_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram233_run (by decide +kernel)

private theorem box27686_17_gram234_run : box27686_17_gram232_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram232_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram232_right

private def box27686_17_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram232_right 0 0 1 10 (91901038730146) false).map Grid.toRows)
private def box27686_17_gram234_left : Option (Grid 12) := box27686_17_gram234_leftRows.map Grid.ofRows
private theorem box27686_17_gram234_left_eq : splitChild? row27686Orientation.signs box27686_17_gram232_right 0 0 1 10 (91901038730146) false = box27686_17_gram234_left := by decide +kernel

private def box27686_17_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram232_right 0 0 1 10 (91901038730146) true).map Grid.toRows)
private def box27686_17_gram234_right : Option (Grid 12) := box27686_17_gram234_rightRows.map Grid.ofRows
private theorem box27686_17_gram234_right_eq : splitChild? row27686Orientation.signs box27686_17_gram232_right 0 0 1 10 (91901038730146) true = box27686_17_gram234_right := by decide +kernel

private def box27686_17_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram234_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_17_gram235_run0 : Option (Grid 12) := box27686_17_gram235_run0Rows.map Grid.ofRows
private theorem box27686_17_gram235_run0_eq : (box27686_17_gram234_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_17_gram235_run0 := by decide +kernel

private theorem box27686_17_gram235_run : box27686_17_gram234_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_17_gram235_run0 :=
  box27686_17_gram235_run0_eq

private def box27686_17_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram235_run0 0 0 1 7 (-91901038730147) false).map Grid.toRows)
private def box27686_17_gram235_left : Option (Grid 12) := box27686_17_gram235_leftRows.map Grid.ofRows
private theorem box27686_17_gram235_left_eq : splitChild? row27686Orientation.signs box27686_17_gram235_run0 0 0 1 7 (-91901038730147) false = box27686_17_gram235_left := by decide +kernel

private def box27686_17_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram235_run0 0 0 1 7 (-91901038730147) true).map Grid.toRows)
private def box27686_17_gram235_right : Option (Grid 12) := box27686_17_gram235_rightRows.map Grid.ofRows
private theorem box27686_17_gram235_right_eq : splitChild? row27686Orientation.signs box27686_17_gram235_run0 0 0 1 7 (-91901038730147) true = box27686_17_gram235_right := by decide +kernel

private def box27686_17_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram235_left.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_17_gram236_run0 : Option (Grid 12) := box27686_17_gram236_run0Rows.map Grid.ofRows
private theorem box27686_17_gram236_run0_eq : (box27686_17_gram235_left.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_17_gram236_run0 := by decide +kernel

private theorem box27686_17_gram236_run : box27686_17_gram235_left.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_17_gram236_run0 :=
  box27686_17_gram236_run0_eq

def box27686_17_gram236 : Tree 12 := .close 3 0x714343717341
private theorem box27686_17_gram236_checked : box27686_17_gram236.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram235_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram236_run (by decide +kernel)

private def box27686_17_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram235_right.bind (run row27686Orientation.signs 2 0x31744371))).map Grid.toRows)
private def box27686_17_gram237_run0 : Option (Grid 12) := box27686_17_gram237_run0Rows.map Grid.ofRows
private theorem box27686_17_gram237_run0_eq : (box27686_17_gram235_right.bind (run row27686Orientation.signs 2 0x31744371)) = box27686_17_gram237_run0 := by decide +kernel

private theorem box27686_17_gram237_run : box27686_17_gram235_right.bind (run row27686Orientation.signs 2 0x31744371) = box27686_17_gram237_run0 :=
  box27686_17_gram237_run0_eq

def box27686_17_gram237 : Tree 12 := .close 2 0x31744371
private theorem box27686_17_gram237_checked : box27686_17_gram237.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram235_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram237_run (by decide +kernel)

def box27686_17_gram235 : Tree 12 := .split 4 0x437575a154a1a471 1 7 (-91901038730147) box27686_17_gram236 box27686_17_gram237
private theorem box27686_17_gram235_checked : box27686_17_gram235.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram234_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram235_run box27686_17_gram235_left_eq box27686_17_gram235_right_eq box27686_17_gram236_checked box27686_17_gram237_checked

private def box27686_17_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram234_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_17_gram238_run0 : Option (Grid 12) := box27686_17_gram238_run0Rows.map Grid.ofRows
private theorem box27686_17_gram238_run0_eq : (box27686_17_gram234_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_17_gram238_run0 := by decide +kernel

private theorem box27686_17_gram238_run : box27686_17_gram234_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_17_gram238_run0 :=
  box27686_17_gram238_run0_eq

private def box27686_17_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram238_run0 0 0 1 7 (-91901038730147) false).map Grid.toRows)
private def box27686_17_gram238_left : Option (Grid 12) := box27686_17_gram238_leftRows.map Grid.ofRows
private theorem box27686_17_gram238_left_eq : splitChild? row27686Orientation.signs box27686_17_gram238_run0 0 0 1 7 (-91901038730147) false = box27686_17_gram238_left := by decide +kernel

private def box27686_17_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram238_run0 0 0 1 7 (-91901038730147) true).map Grid.toRows)
private def box27686_17_gram238_right : Option (Grid 12) := box27686_17_gram238_rightRows.map Grid.ofRows
private theorem box27686_17_gram238_right_eq : splitChild? row27686Orientation.signs box27686_17_gram238_run0 0 0 1 7 (-91901038730147) true = box27686_17_gram238_right := by decide +kernel

private def box27686_17_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram238_left.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_17_gram239_run0 : Option (Grid 12) := box27686_17_gram239_run0Rows.map Grid.ofRows
private theorem box27686_17_gram239_run0_eq : (box27686_17_gram238_left.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_17_gram239_run0 := by decide +kernel

private theorem box27686_17_gram239_run : box27686_17_gram238_left.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_17_gram239_run0 :=
  box27686_17_gram239_run0_eq

def box27686_17_gram239 : Tree 12 := .close 3 0x714343717341
private theorem box27686_17_gram239_checked : box27686_17_gram239.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram238_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram239_run (by decide +kernel)

private def box27686_17_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram238_right.bind (run row27686Orientation.signs 2 0x31744371))).map Grid.toRows)
private def box27686_17_gram240_run0 : Option (Grid 12) := box27686_17_gram240_run0Rows.map Grid.ofRows
private theorem box27686_17_gram240_run0_eq : (box27686_17_gram238_right.bind (run row27686Orientation.signs 2 0x31744371)) = box27686_17_gram240_run0 := by decide +kernel

private theorem box27686_17_gram240_run : box27686_17_gram238_right.bind (run row27686Orientation.signs 2 0x31744371) = box27686_17_gram240_run0 :=
  box27686_17_gram240_run0_eq

def box27686_17_gram240 : Tree 12 := .close 2 0x31744371
private theorem box27686_17_gram240_checked : box27686_17_gram240.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram238_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram240_run (by decide +kernel)

def box27686_17_gram238 : Tree 12 := .split 4 0x437575a154a1a471 1 7 (-91901038730147) box27686_17_gram239 box27686_17_gram240
private theorem box27686_17_gram238_checked : box27686_17_gram238.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram234_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram238_run box27686_17_gram238_left_eq box27686_17_gram238_right_eq box27686_17_gram239_checked box27686_17_gram240_checked

def box27686_17_gram234 : Tree 12 := .split 0 0x0 1 10 (91901038730146) box27686_17_gram235 box27686_17_gram238
private theorem box27686_17_gram234_checked : box27686_17_gram234.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram232_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram234_run box27686_17_gram234_left_eq box27686_17_gram234_right_eq box27686_17_gram235_checked box27686_17_gram238_checked

def box27686_17_gram232 : Tree 12 := .split 0 0x0 3 7 (-55197468148198) box27686_17_gram233 box27686_17_gram234
private theorem box27686_17_gram232_checked : box27686_17_gram232.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram226_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram232_run box27686_17_gram232_left_eq box27686_17_gram232_right_eq box27686_17_gram233_checked box27686_17_gram234_checked

def box27686_17_gram226 : Tree 12 := .split 0 0x0 1 10 (68858685215994) box27686_17_gram227 box27686_17_gram232
private theorem box27686_17_gram226_checked : box27686_17_gram226.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram225_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram226_run box27686_17_gram226_left_eq box27686_17_gram226_right_eq box27686_17_gram227_checked box27686_17_gram232_checked

private def box27686_17_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram225_right.bind (run row27686Orientation.signs 4 0x2130703232707031))).map Grid.toRows)
private def box27686_17_gram241_run0 : Option (Grid 12) := box27686_17_gram241_run0Rows.map Grid.ofRows
private theorem box27686_17_gram241_run0_eq : (box27686_17_gram225_right.bind (run row27686Orientation.signs 4 0x2130703232707031)) = box27686_17_gram241_run0 := by decide +kernel

private theorem box27686_17_gram241_run : box27686_17_gram225_right.bind (run row27686Orientation.signs 4 0x2130703232707031) = box27686_17_gram241_run0 :=
  box27686_17_gram241_run0_eq

private def box27686_17_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram241_run0 0 0 1 10 (68858685215994) false).map Grid.toRows)
private def box27686_17_gram241_left : Option (Grid 12) := box27686_17_gram241_leftRows.map Grid.ofRows
private theorem box27686_17_gram241_left_eq : splitChild? row27686Orientation.signs box27686_17_gram241_run0 0 0 1 10 (68858685215994) false = box27686_17_gram241_left := by decide +kernel

private def box27686_17_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram241_run0 0 0 1 10 (68858685215994) true).map Grid.toRows)
private def box27686_17_gram241_right : Option (Grid 12) := box27686_17_gram241_rightRows.map Grid.ofRows
private theorem box27686_17_gram241_right_eq : splitChild? row27686Orientation.signs box27686_17_gram241_run0 0 0 1 10 (68858685215994) true = box27686_17_gram241_right := by decide +kernel

private theorem box27686_17_gram242_run : box27686_17_gram241_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram241_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram241_left

private def box27686_17_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram241_left 0 0 3 7 (-55197468148198) false).map Grid.toRows)
private def box27686_17_gram242_left : Option (Grid 12) := box27686_17_gram242_leftRows.map Grid.ofRows
private theorem box27686_17_gram242_left_eq : splitChild? row27686Orientation.signs box27686_17_gram241_left 0 0 3 7 (-55197468148198) false = box27686_17_gram242_left := by decide +kernel

private def box27686_17_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram241_left 0 0 3 7 (-55197468148198) true).map Grid.toRows)
private def box27686_17_gram242_right : Option (Grid 12) := box27686_17_gram242_rightRows.map Grid.ofRows
private theorem box27686_17_gram242_right_eq : splitChild? row27686Orientation.signs box27686_17_gram241_left 0 0 3 7 (-55197468148198) true = box27686_17_gram242_right := by decide +kernel

private def box27686_17_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram242_left.bind (run row27686Orientation.signs 14 0x73212130712032102173703232702130321021a7a273703270313270))).map Grid.toRows)
private def box27686_17_gram243_run0 : Option (Grid 12) := box27686_17_gram243_run0Rows.map Grid.ofRows
private theorem box27686_17_gram243_run0_eq : (box27686_17_gram242_left.bind (run row27686Orientation.signs 14 0x73212130712032102173703232702130321021a7a273703270313270)) = box27686_17_gram243_run0 := by decide +kernel

private theorem box27686_17_gram243_run : box27686_17_gram242_left.bind (run row27686Orientation.signs 14 0x73212130712032102173703232702130321021a7a273703270313270) = box27686_17_gram243_run0 :=
  box27686_17_gram243_run0_eq

def box27686_17_gram243 : Tree 12 := .close 14 0x73212130712032102173703232702130321021a7a273703270313270
private theorem box27686_17_gram243_checked : box27686_17_gram243.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram242_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram243_run (by decide +kernel)

private def box27686_17_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram242_right.bind (run row27686Orientation.signs 9 0x732121303210217332712130321021733270))).map Grid.toRows)
private def box27686_17_gram244_run0 : Option (Grid 12) := box27686_17_gram244_run0Rows.map Grid.ofRows
private theorem box27686_17_gram244_run0_eq : (box27686_17_gram242_right.bind (run row27686Orientation.signs 9 0x732121303210217332712130321021733270)) = box27686_17_gram244_run0 := by decide +kernel

private theorem box27686_17_gram244_run : box27686_17_gram242_right.bind (run row27686Orientation.signs 9 0x732121303210217332712130321021733270) = box27686_17_gram244_run0 :=
  box27686_17_gram244_run0_eq

def box27686_17_gram244 : Tree 12 := .close 9 0x732121303210217332712130321021733270
private theorem box27686_17_gram244_checked : box27686_17_gram244.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram242_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram244_run (by decide +kernel)

def box27686_17_gram242 : Tree 12 := .split 0 0x0 3 7 (-55197468148198) box27686_17_gram243 box27686_17_gram244
private theorem box27686_17_gram242_checked : box27686_17_gram242.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram241_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram242_run box27686_17_gram242_left_eq box27686_17_gram242_right_eq box27686_17_gram243_checked box27686_17_gram244_checked

private theorem box27686_17_gram245_run : box27686_17_gram241_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram241_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram241_right

private def box27686_17_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram241_right 0 0 3 7 (-55197468148198) false).map Grid.toRows)
private def box27686_17_gram245_left : Option (Grid 12) := box27686_17_gram245_leftRows.map Grid.ofRows
private theorem box27686_17_gram245_left_eq : splitChild? row27686Orientation.signs box27686_17_gram241_right 0 0 3 7 (-55197468148198) false = box27686_17_gram245_left := by decide +kernel

private def box27686_17_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram241_right 0 0 3 7 (-55197468148198) true).map Grid.toRows)
private def box27686_17_gram245_right : Option (Grid 12) := box27686_17_gram245_rightRows.map Grid.ofRows
private theorem box27686_17_gram245_right_eq : splitChild? row27686Orientation.signs box27686_17_gram241_right 0 0 3 7 (-55197468148198) true = box27686_17_gram245_right := by decide +kernel

private def box27686_17_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram245_left.bind (run row27686Orientation.signs 8 0x32712130321021733270213070323270))).map Grid.toRows)
private def box27686_17_gram246_run0 : Option (Grid 12) := box27686_17_gram246_run0Rows.map Grid.ofRows
private theorem box27686_17_gram246_run0_eq : (box27686_17_gram245_left.bind (run row27686Orientation.signs 8 0x32712130321021733270213070323270)) = box27686_17_gram246_run0 := by decide +kernel

private theorem box27686_17_gram246_run : box27686_17_gram245_left.bind (run row27686Orientation.signs 8 0x32712130321021733270213070323270) = box27686_17_gram246_run0 :=
  box27686_17_gram246_run0_eq

def box27686_17_gram246 : Tree 12 := .close 8 0x32712130321021733270213070323270
private theorem box27686_17_gram246_checked : box27686_17_gram246.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram245_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram246_run (by decide +kernel)

private def box27686_17_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram245_right.bind (run row27686Orientation.signs 9 0x732121303210217332712130321021733270))).map Grid.toRows)
private def box27686_17_gram247_run0 : Option (Grid 12) := box27686_17_gram247_run0Rows.map Grid.ofRows
private theorem box27686_17_gram247_run0_eq : (box27686_17_gram245_right.bind (run row27686Orientation.signs 9 0x732121303210217332712130321021733270)) = box27686_17_gram247_run0 := by decide +kernel

private theorem box27686_17_gram247_run : box27686_17_gram245_right.bind (run row27686Orientation.signs 9 0x732121303210217332712130321021733270) = box27686_17_gram247_run0 :=
  box27686_17_gram247_run0_eq

def box27686_17_gram247 : Tree 12 := .close 9 0x732121303210217332712130321021733270
private theorem box27686_17_gram247_checked : box27686_17_gram247.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram245_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram247_run (by decide +kernel)

def box27686_17_gram245 : Tree 12 := .split 0 0x0 3 7 (-55197468148198) box27686_17_gram246 box27686_17_gram247
private theorem box27686_17_gram245_checked : box27686_17_gram245.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram241_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram245_run box27686_17_gram245_left_eq box27686_17_gram245_right_eq box27686_17_gram246_checked box27686_17_gram247_checked

def box27686_17_gram241 : Tree 12 := .split 4 0x2130703232707031 1 10 (68858685215994) box27686_17_gram242 box27686_17_gram245
private theorem box27686_17_gram241_checked : box27686_17_gram241.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram225_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram241_run box27686_17_gram241_left_eq box27686_17_gram241_right_eq box27686_17_gram242_checked box27686_17_gram245_checked

def box27686_17_gram225 : Tree 12 := .split 0 0x0 1 7 (-68858685215995) box27686_17_gram226 box27686_17_gram241
theorem box27686_17_gram225_checked : box27686_17_gram225.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram224_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram225_run box27686_17_gram225_left_eq box27686_17_gram225_right_eq box27686_17_gram226_checked box27686_17_gram241_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
