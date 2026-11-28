module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_21_gram239_run : box27686_21_gram238_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram238_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram238_left

private def box27686_21_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram238_left 0 0 1 7 (-70675871172964) false).map Grid.toRows)
private def box27686_21_gram239_left : Option (Grid 12) := box27686_21_gram239_leftRows.map Grid.ofRows
private theorem box27686_21_gram239_left_eq : splitChild? row27686Orientation.signs box27686_21_gram238_left 0 0 1 7 (-70675871172964) false = box27686_21_gram239_left := by decide +kernel

private def box27686_21_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram238_left 0 0 1 7 (-70675871172964) true).map Grid.toRows)
private def box27686_21_gram239_right : Option (Grid 12) := box27686_21_gram239_rightRows.map Grid.ofRows
private theorem box27686_21_gram239_right_eq : splitChild? row27686Orientation.signs box27686_21_gram238_left 0 0 1 7 (-70675871172964) true = box27686_21_gram239_right := by decide +kernel

private theorem box27686_21_gram240_run : box27686_21_gram239_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram239_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram239_left

private def box27686_21_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram239_left 0 0 1 10 (70675871172963) false).map Grid.toRows)
private def box27686_21_gram240_left : Option (Grid 12) := box27686_21_gram240_leftRows.map Grid.ofRows
private theorem box27686_21_gram240_left_eq : splitChild? row27686Orientation.signs box27686_21_gram239_left 0 0 1 10 (70675871172963) false = box27686_21_gram240_left := by decide +kernel

private def box27686_21_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram239_left 0 0 1 10 (70675871172963) true).map Grid.toRows)
private def box27686_21_gram240_right : Option (Grid 12) := box27686_21_gram240_rightRows.map Grid.ofRows
private theorem box27686_21_gram240_right_eq : splitChild? row27686Orientation.signs box27686_21_gram239_left 0 0 1 10 (70675871172963) true = box27686_21_gram240_right := by decide +kernel

private theorem box27686_21_gram241_run : box27686_21_gram240_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram240_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram240_left

private def box27686_21_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram240_left 0 0 3 7 (-53188228579910) false).map Grid.toRows)
private def box27686_21_gram241_left : Option (Grid 12) := box27686_21_gram241_leftRows.map Grid.ofRows
private theorem box27686_21_gram241_left_eq : splitChild? row27686Orientation.signs box27686_21_gram240_left 0 0 3 7 (-53188228579910) false = box27686_21_gram241_left := by decide +kernel

private def box27686_21_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram240_left 0 0 3 7 (-53188228579910) true).map Grid.toRows)
private def box27686_21_gram241_right : Option (Grid 12) := box27686_21_gram241_rightRows.map Grid.ofRows
private theorem box27686_21_gram241_right_eq : splitChild? row27686Orientation.signs box27686_21_gram240_left 0 0 3 7 (-53188228579910) true = box27686_21_gram241_right := by decide +kernel

private def box27686_21_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram241_left.bind (run row27686Orientation.signs 3 0x439191749731))).map Grid.toRows)
private def box27686_21_gram242_run0 : Option (Grid 12) := box27686_21_gram242_run0Rows.map Grid.ofRows
private theorem box27686_21_gram242_run0_eq : (box27686_21_gram241_left.bind (run row27686Orientation.signs 3 0x439191749731)) = box27686_21_gram242_run0 := by decide +kernel

private theorem box27686_21_gram242_run : box27686_21_gram241_left.bind (run row27686Orientation.signs 3 0x439191749731) = box27686_21_gram242_run0 :=
  box27686_21_gram242_run0_eq

private def box27686_21_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram242_run0 0 0 1 7 (-93538505663266) false).map Grid.toRows)
private def box27686_21_gram242_left : Option (Grid 12) := box27686_21_gram242_leftRows.map Grid.ofRows
private theorem box27686_21_gram242_left_eq : splitChild? row27686Orientation.signs box27686_21_gram242_run0 0 0 1 7 (-93538505663266) false = box27686_21_gram242_left := by decide +kernel

private def box27686_21_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram242_run0 0 0 1 7 (-93538505663266) true).map Grid.toRows)
private def box27686_21_gram242_right : Option (Grid 12) := box27686_21_gram242_rightRows.map Grid.ofRows
private theorem box27686_21_gram242_right_eq : splitChild? row27686Orientation.signs box27686_21_gram242_run0 0 0 1 7 (-93538505663266) true = box27686_21_gram242_right := by decide +kernel

private def box27686_21_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram242_left.bind (run row27686Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27686_21_gram243_run0 : Option (Grid 12) := box27686_21_gram243_run0Rows.map Grid.ofRows
private theorem box27686_21_gram243_run0_eq : (box27686_21_gram242_left.bind (run row27686Orientation.signs 1 0x7341)) = box27686_21_gram243_run0 := by decide +kernel

private theorem box27686_21_gram243_run : box27686_21_gram242_left.bind (run row27686Orientation.signs 1 0x7341) = box27686_21_gram243_run0 :=
  box27686_21_gram243_run0_eq

def box27686_21_gram243 : Tree 12 := .close 1 0x7341
private theorem box27686_21_gram243_checked : box27686_21_gram243.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram242_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram243_run (by decide +kernel)

private def box27686_21_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram242_right.bind (run row27686Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27686_21_gram244_run0 : Option (Grid 12) := box27686_21_gram244_run0Rows.map Grid.ofRows
private theorem box27686_21_gram244_run0_eq : (box27686_21_gram242_right.bind (run row27686Orientation.signs 1 0x7341)) = box27686_21_gram244_run0 := by decide +kernel

private theorem box27686_21_gram244_run : box27686_21_gram242_right.bind (run row27686Orientation.signs 1 0x7341) = box27686_21_gram244_run0 :=
  box27686_21_gram244_run0_eq

def box27686_21_gram244 : Tree 12 := .close 1 0x7341
private theorem box27686_21_gram244_checked : box27686_21_gram244.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram242_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram244_run (by decide +kernel)

def box27686_21_gram242 : Tree 12 := .split 3 0x439191749731 1 7 (-93538505663266) box27686_21_gram243 box27686_21_gram244
private theorem box27686_21_gram242_checked : box27686_21_gram242.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram241_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram242_run box27686_21_gram242_left_eq box27686_21_gram242_right_eq box27686_21_gram243_checked box27686_21_gram244_checked

private theorem box27686_21_gram245_run : box27686_21_gram241_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram241_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram241_right

private def box27686_21_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram241_right 0 0 1 7 (-93538505663266) false).map Grid.toRows)
private def box27686_21_gram245_left : Option (Grid 12) := box27686_21_gram245_leftRows.map Grid.ofRows
private theorem box27686_21_gram245_left_eq : splitChild? row27686Orientation.signs box27686_21_gram241_right 0 0 1 7 (-93538505663266) false = box27686_21_gram245_left := by decide +kernel

private def box27686_21_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram241_right 0 0 1 7 (-93538505663266) true).map Grid.toRows)
private def box27686_21_gram245_right : Option (Grid 12) := box27686_21_gram245_rightRows.map Grid.ofRows
private theorem box27686_21_gram245_right_eq : splitChild? row27686Orientation.signs box27686_21_gram241_right 0 0 1 7 (-93538505663266) true = box27686_21_gram245_right := by decide +kernel

private def box27686_21_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram245_left.bind (run row27686Orientation.signs 14 0x9173974191739741917397419173974191739741917487a3a3719731))).map Grid.toRows)
private def box27686_21_gram246_run0 : Option (Grid 12) := box27686_21_gram246_run0Rows.map Grid.ofRows
private theorem box27686_21_gram246_run0_eq : (box27686_21_gram245_left.bind (run row27686Orientation.signs 14 0x9173974191739741917397419173974191739741917487a3a3719731)) = box27686_21_gram246_run0 := by decide +kernel

private theorem box27686_21_gram246_run : box27686_21_gram245_left.bind (run row27686Orientation.signs 14 0x9173974191739741917397419173974191739741917487a3a3719731) = box27686_21_gram246_run0 :=
  box27686_21_gram246_run0_eq

private def box27686_21_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram246_run0 0 0 1 10 (47813236682661) false).map Grid.toRows)
private def box27686_21_gram246_left : Option (Grid 12) := box27686_21_gram246_leftRows.map Grid.ofRows
private theorem box27686_21_gram246_left_eq : splitChild? row27686Orientation.signs box27686_21_gram246_run0 0 0 1 10 (47813236682661) false = box27686_21_gram246_left := by decide +kernel

private def box27686_21_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram246_run0 0 0 1 10 (47813236682661) true).map Grid.toRows)
private def box27686_21_gram246_right : Option (Grid 12) := box27686_21_gram246_rightRows.map Grid.ofRows
private theorem box27686_21_gram246_right_eq : splitChild? row27686Orientation.signs box27686_21_gram246_run0 0 0 1 10 (47813236682661) true = box27686_21_gram246_right := by decide +kernel

private def box27686_21_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram246_left.bind (run row27686Orientation.signs 10 0x8174849387a19871437143a7817387a1a471a371))).map Grid.toRows)
private def box27686_21_gram247_run0 : Option (Grid 12) := box27686_21_gram247_run0Rows.map Grid.ofRows
private theorem box27686_21_gram247_run0_eq : (box27686_21_gram246_left.bind (run row27686Orientation.signs 10 0x8174849387a19871437143a7817387a1a471a371)) = box27686_21_gram247_run0 := by decide +kernel

private theorem box27686_21_gram247_run : box27686_21_gram246_left.bind (run row27686Orientation.signs 10 0x8174849387a19871437143a7817387a1a471a371) = box27686_21_gram247_run0 :=
  box27686_21_gram247_run0_eq

def box27686_21_gram247 : Tree 12 := .close 10 0x8174849387a19871437143a7817387a1a471a371
private theorem box27686_21_gram247_checked : box27686_21_gram247.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram246_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram247_run (by decide +kernel)

private def box27686_21_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram246_right.bind (run row27686Orientation.signs 27 0x71939783987387a1734197317184917481748493978387a184a1987184714371734184a5437585739173817387a175a154a1a4719741))).map Grid.toRows)
private def box27686_21_gram248_run0 : Option (Grid 12) := box27686_21_gram248_run0Rows.map Grid.ofRows
private theorem box27686_21_gram248_run0_eq : (box27686_21_gram246_right.bind (run row27686Orientation.signs 27 0x71939783987387a1734197317184917481748493978387a184a1987184714371734184a5437585739173817387a175a154a1a4719741)) = box27686_21_gram248_run0 := by decide +kernel

private theorem box27686_21_gram248_run : box27686_21_gram246_right.bind (run row27686Orientation.signs 27 0x71939783987387a1734197317184917481748493978387a184a1987184714371734184a5437585739173817387a175a154a1a4719741) = box27686_21_gram248_run0 :=
  box27686_21_gram248_run0_eq

def box27686_21_gram248 : Tree 12 := .close 27 0x71939783987387a1734197317184917481748493978387a184a1987184714371734184a5437585739173817387a175a154a1a4719741
private theorem box27686_21_gram248_checked : box27686_21_gram248.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram246_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram248_run (by decide +kernel)

def box27686_21_gram246 : Tree 12 := .split 14 0x9173974191739741917397419173974191739741917487a3a3719731 1 10 (47813236682661) box27686_21_gram247 box27686_21_gram248
private theorem box27686_21_gram246_checked : box27686_21_gram246.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram245_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram246_run box27686_21_gram246_left_eq box27686_21_gram246_right_eq box27686_21_gram247_checked box27686_21_gram248_checked

private def box27686_21_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram245_right.bind (run row27686Orientation.signs 29 0x817487a171848174849387a143717341438184719840849381738073703287a14381987184719741327084a79174817387a1a471973187317031))).map Grid.toRows)
private def box27686_21_gram249_run0 : Option (Grid 12) := box27686_21_gram249_run0Rows.map Grid.ofRows
private theorem box27686_21_gram249_run0_eq : (box27686_21_gram245_right.bind (run row27686Orientation.signs 29 0x817487a171848174849387a143717341438184719840849381738073703287a14381987184719741327084a79174817387a1a471973187317031)) = box27686_21_gram249_run0 := by decide +kernel

private theorem box27686_21_gram249_run : box27686_21_gram245_right.bind (run row27686Orientation.signs 29 0x817487a171848174849387a143717341438184719840849381738073703287a14381987184719741327084a79174817387a1a471973187317031) = box27686_21_gram249_run0 :=
  box27686_21_gram249_run0_eq

def box27686_21_gram249 : Tree 12 := .close 29 0x817487a171848174849387a143717341438184719840849381738073703287a14381987184719741327084a79174817387a1a471973187317031
private theorem box27686_21_gram249_checked : box27686_21_gram249.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram245_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram249_run (by decide +kernel)

def box27686_21_gram245 : Tree 12 := .split 0 0x0 1 7 (-93538505663266) box27686_21_gram246 box27686_21_gram249
private theorem box27686_21_gram245_checked : box27686_21_gram245.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram241_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram245_run box27686_21_gram245_left_eq box27686_21_gram245_right_eq box27686_21_gram246_checked box27686_21_gram249_checked

def box27686_21_gram241 : Tree 12 := .split 0 0x0 3 7 (-53188228579910) box27686_21_gram242 box27686_21_gram245
private theorem box27686_21_gram241_checked : box27686_21_gram241.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram240_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram241_run box27686_21_gram241_left_eq box27686_21_gram241_right_eq box27686_21_gram242_checked box27686_21_gram245_checked

private theorem box27686_21_gram250_run : box27686_21_gram240_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram240_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram240_right

private def box27686_21_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram240_right 0 0 3 7 (-53188228579910) false).map Grid.toRows)
private def box27686_21_gram250_left : Option (Grid 12) := box27686_21_gram250_leftRows.map Grid.ofRows
private theorem box27686_21_gram250_left_eq : splitChild? row27686Orientation.signs box27686_21_gram240_right 0 0 3 7 (-53188228579910) false = box27686_21_gram250_left := by decide +kernel

private def box27686_21_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram240_right 0 0 3 7 (-53188228579910) true).map Grid.toRows)
private def box27686_21_gram250_right : Option (Grid 12) := box27686_21_gram250_rightRows.map Grid.ofRows
private theorem box27686_21_gram250_right_eq : splitChild? row27686Orientation.signs box27686_21_gram240_right 0 0 3 7 (-53188228579910) true = box27686_21_gram250_right := by decide +kernel

private theorem box27686_21_gram251_run : box27686_21_gram250_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram250_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram250_left

private def box27686_21_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram250_left 0 0 1 10 (93538505663265) false).map Grid.toRows)
private def box27686_21_gram251_left : Option (Grid 12) := box27686_21_gram251_leftRows.map Grid.ofRows
private theorem box27686_21_gram251_left_eq : splitChild? row27686Orientation.signs box27686_21_gram250_left 0 0 1 10 (93538505663265) false = box27686_21_gram251_left := by decide +kernel

private def box27686_21_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram250_left 0 0 1 10 (93538505663265) true).map Grid.toRows)
private def box27686_21_gram251_right : Option (Grid 12) := box27686_21_gram251_rightRows.map Grid.ofRows
private theorem box27686_21_gram251_right_eq : splitChild? row27686Orientation.signs box27686_21_gram250_left 0 0 1 10 (93538505663265) true = box27686_21_gram251_right := by decide +kernel

private def box27686_21_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram251_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_21_gram252_run0 : Option (Grid 12) := box27686_21_gram252_run0Rows.map Grid.ofRows
private theorem box27686_21_gram252_run0_eq : (box27686_21_gram251_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_21_gram252_run0 := by decide +kernel

private theorem box27686_21_gram252_run : box27686_21_gram251_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_21_gram252_run0 :=
  box27686_21_gram252_run0_eq

private def box27686_21_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram252_run0 0 0 1 7 (-93538505663266) false).map Grid.toRows)
private def box27686_21_gram252_left : Option (Grid 12) := box27686_21_gram252_leftRows.map Grid.ofRows
private theorem box27686_21_gram252_left_eq : splitChild? row27686Orientation.signs box27686_21_gram252_run0 0 0 1 7 (-93538505663266) false = box27686_21_gram252_left := by decide +kernel

private def box27686_21_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram252_run0 0 0 1 7 (-93538505663266) true).map Grid.toRows)
private def box27686_21_gram252_right : Option (Grid 12) := box27686_21_gram252_rightRows.map Grid.ofRows
private theorem box27686_21_gram252_right_eq : splitChild? row27686Orientation.signs box27686_21_gram252_run0 0 0 1 7 (-93538505663266) true = box27686_21_gram252_right := by decide +kernel

private def box27686_21_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram252_left.bind (run row27686Orientation.signs 1 0x7431))).map Grid.toRows)
private def box27686_21_gram253_run0 : Option (Grid 12) := box27686_21_gram253_run0Rows.map Grid.ofRows
private theorem box27686_21_gram253_run0_eq : (box27686_21_gram252_left.bind (run row27686Orientation.signs 1 0x7431)) = box27686_21_gram253_run0 := by decide +kernel

private theorem box27686_21_gram253_run : box27686_21_gram252_left.bind (run row27686Orientation.signs 1 0x7431) = box27686_21_gram253_run0 :=
  box27686_21_gram253_run0_eq

def box27686_21_gram253 : Tree 12 := .close 1 0x7431
private theorem box27686_21_gram253_checked : box27686_21_gram253.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram252_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram253_run (by decide +kernel)

private def box27686_21_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram252_right.bind (run row27686Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27686_21_gram254_run0 : Option (Grid 12) := box27686_21_gram254_run0Rows.map Grid.ofRows
private theorem box27686_21_gram254_run0_eq : (box27686_21_gram252_right.bind (run row27686Orientation.signs 1 0x7341)) = box27686_21_gram254_run0 := by decide +kernel

private theorem box27686_21_gram254_run : box27686_21_gram252_right.bind (run row27686Orientation.signs 1 0x7341) = box27686_21_gram254_run0 :=
  box27686_21_gram254_run0_eq

def box27686_21_gram254 : Tree 12 := .close 1 0x7341
private theorem box27686_21_gram254_checked : box27686_21_gram254.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram252_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram254_run (by decide +kernel)

def box27686_21_gram252 : Tree 12 := .split 4 0x437575a154a1a471 1 7 (-93538505663266) box27686_21_gram253 box27686_21_gram254
private theorem box27686_21_gram252_checked : box27686_21_gram252.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram251_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram252_run box27686_21_gram252_left_eq box27686_21_gram252_right_eq box27686_21_gram253_checked box27686_21_gram254_checked

private def box27686_21_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram251_right.bind (run row27686Orientation.signs 6 0x31744371437575a154a1a471))).map Grid.toRows)
private def box27686_21_gram255_run0 : Option (Grid 12) := box27686_21_gram255_run0Rows.map Grid.ofRows
private theorem box27686_21_gram255_run0_eq : (box27686_21_gram251_right.bind (run row27686Orientation.signs 6 0x31744371437575a154a1a471)) = box27686_21_gram255_run0 := by decide +kernel

private theorem box27686_21_gram255_run : box27686_21_gram251_right.bind (run row27686Orientation.signs 6 0x31744371437575a154a1a471) = box27686_21_gram255_run0 :=
  box27686_21_gram255_run0_eq

def box27686_21_gram255 : Tree 12 := .close 6 0x31744371437575a154a1a471
private theorem box27686_21_gram255_checked : box27686_21_gram255.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram251_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram255_run (by decide +kernel)

def box27686_21_gram251 : Tree 12 := .split 0 0x0 1 10 (93538505663265) box27686_21_gram252 box27686_21_gram255
private theorem box27686_21_gram251_checked : box27686_21_gram251.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram250_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram251_run box27686_21_gram251_left_eq box27686_21_gram251_right_eq box27686_21_gram252_checked box27686_21_gram255_checked

private theorem box27686_21_gram256_run : box27686_21_gram250_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram250_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram250_right

private def box27686_21_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram250_right 0 0 1 10 (93538505663265) false).map Grid.toRows)
private def box27686_21_gram256_left : Option (Grid 12) := box27686_21_gram256_leftRows.map Grid.ofRows
private theorem box27686_21_gram256_left_eq : splitChild? row27686Orientation.signs box27686_21_gram250_right 0 0 1 10 (93538505663265) false = box27686_21_gram256_left := by decide +kernel

private def box27686_21_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram250_right 0 0 1 10 (93538505663265) true).map Grid.toRows)
private def box27686_21_gram256_right : Option (Grid 12) := box27686_21_gram256_rightRows.map Grid.ofRows
private theorem box27686_21_gram256_right_eq : splitChild? row27686Orientation.signs box27686_21_gram250_right 0 0 1 10 (93538505663265) true = box27686_21_gram256_right := by decide +kernel

private def box27686_21_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram256_left.bind (run row27686Orientation.signs 6 0x437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_21_gram257_run0 : Option (Grid 12) := box27686_21_gram257_run0Rows.map Grid.ofRows
private theorem box27686_21_gram257_run0_eq : (box27686_21_gram256_left.bind (run row27686Orientation.signs 6 0x437587a375a154a1a471a371)) = box27686_21_gram257_run0 := by decide +kernel

private theorem box27686_21_gram257_run : box27686_21_gram256_left.bind (run row27686Orientation.signs 6 0x437587a375a154a1a471a371) = box27686_21_gram257_run0 :=
  box27686_21_gram257_run0_eq

private def box27686_21_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram257_run0 0 0 1 7 (-93538505663266) false).map Grid.toRows)
private def box27686_21_gram257_left : Option (Grid 12) := box27686_21_gram257_leftRows.map Grid.ofRows
private theorem box27686_21_gram257_left_eq : splitChild? row27686Orientation.signs box27686_21_gram257_run0 0 0 1 7 (-93538505663266) false = box27686_21_gram257_left := by decide +kernel

private def box27686_21_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram257_run0 0 0 1 7 (-93538505663266) true).map Grid.toRows)
private def box27686_21_gram257_right : Option (Grid 12) := box27686_21_gram257_rightRows.map Grid.ofRows
private theorem box27686_21_gram257_right_eq : splitChild? row27686Orientation.signs box27686_21_gram257_run0 0 0 1 7 (-93538505663266) true = box27686_21_gram257_right := by decide +kernel

private def box27686_21_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram257_left.bind (run row27686Orientation.signs 12 0x8174849387a198108173807387a187a39143437173417031))).map Grid.toRows)
private def box27686_21_gram258_run0 : Option (Grid 12) := box27686_21_gram258_run0Rows.map Grid.ofRows
private theorem box27686_21_gram258_run0_eq : (box27686_21_gram257_left.bind (run row27686Orientation.signs 12 0x8174849387a198108173807387a187a39143437173417031)) = box27686_21_gram258_run0 := by decide +kernel

private theorem box27686_21_gram258_run : box27686_21_gram257_left.bind (run row27686Orientation.signs 12 0x8174849387a198108173807387a187a39143437173417031) = box27686_21_gram258_run0 :=
  box27686_21_gram258_run0_eq

def box27686_21_gram258 : Tree 12 := .close 12 0x8174849387a198108173807387a187a39143437173417031
private theorem box27686_21_gram258_checked : box27686_21_gram258.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram257_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram258_run (by decide +kernel)

private def box27686_21_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram257_right.bind (run row27686Orientation.signs 32 0x81a7a187a18471848174849387a1a47184714371874171848174849387a1a4818471437171848174849387a1984084938173807387a198718471734184738173914387a1437173417031))).map Grid.toRows)
private def box27686_21_gram259_run0 : Option (Grid 12) := box27686_21_gram259_run0Rows.map Grid.ofRows
private theorem box27686_21_gram259_run0_eq : (box27686_21_gram257_right.bind (run row27686Orientation.signs 32 0x81a7a187a18471848174849387a1a47184714371874171848174849387a1a4818471437171848174849387a1984084938173807387a198718471734184738173914387a1437173417031)) = box27686_21_gram259_run0 := by decide +kernel

private def box27686_21_gram259_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram259_run0.bind (run row27686Orientation.signs 5 0x81a7a187a18471848174))).map Grid.toRows)
private def box27686_21_gram259_run32 : Option (Grid 12) := box27686_21_gram259_run32Rows.map Grid.ofRows
private theorem box27686_21_gram259_run32_eq : (box27686_21_gram259_run0.bind (run row27686Orientation.signs 5 0x81a7a187a18471848174)) = box27686_21_gram259_run32 := by decide +kernel

private theorem box27686_21_gram259_run : box27686_21_gram257_right.bind (run row27686Orientation.signs 37 0x81a7a187a18471848174849387a1a47184714371874171848174849387a1a4818471437171848174849387a1984084938173807387a198718471734184738173914387a1437173417031) = box27686_21_gram259_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x81a7a187a18471848174849387a1a47184714371874171848174849387a1a4818471437171848174849387a1984084938173807387a198718471734184738173914387a1437173417031 box27686_21_gram259_run0_eq (box27686_21_gram259_run32_eq)

def box27686_21_gram259 : Tree 12 := .close 37 0x81a7a187a18471848174849387a1a47184714371874171848174849387a1a4818471437171848174849387a1984084938173807387a198718471734184738173914387a1437173417031
private theorem box27686_21_gram259_checked : box27686_21_gram259.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram257_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram259_run (by decide +kernel)

def box27686_21_gram257 : Tree 12 := .split 6 0x437587a375a154a1a471a371 1 7 (-93538505663266) box27686_21_gram258 box27686_21_gram259
private theorem box27686_21_gram257_checked : box27686_21_gram257.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram256_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram257_run box27686_21_gram257_left_eq box27686_21_gram257_right_eq box27686_21_gram258_checked box27686_21_gram259_checked

private def box27686_21_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram256_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_21_gram260_run0 : Option (Grid 12) := box27686_21_gram260_run0Rows.map Grid.ofRows
private theorem box27686_21_gram260_run0_eq : (box27686_21_gram256_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_21_gram260_run0 := by decide +kernel

private theorem box27686_21_gram260_run : box27686_21_gram256_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_21_gram260_run0 :=
  box27686_21_gram260_run0_eq

private def box27686_21_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram260_run0 0 0 1 7 (-93538505663266) false).map Grid.toRows)
private def box27686_21_gram260_left : Option (Grid 12) := box27686_21_gram260_leftRows.map Grid.ofRows
private theorem box27686_21_gram260_left_eq : splitChild? row27686Orientation.signs box27686_21_gram260_run0 0 0 1 7 (-93538505663266) false = box27686_21_gram260_left := by decide +kernel

private def box27686_21_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram260_run0 0 0 1 7 (-93538505663266) true).map Grid.toRows)
private def box27686_21_gram260_right : Option (Grid 12) := box27686_21_gram260_rightRows.map Grid.ofRows
private theorem box27686_21_gram260_right_eq : splitChild? row27686Orientation.signs box27686_21_gram260_run0 0 0 1 7 (-93538505663266) true = box27686_21_gram260_right := by decide +kernel

private def box27686_21_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram260_left.bind (run row27686Orientation.signs 32 0x73a871a8a387817487a1874173a8817387a184a18741817387a184a18471817387a1817387a1817387a1817387a187938493817387a1974090838173809187939873917398719740807387a19741a3417031403187a39143a471a37143717341))).map Grid.toRows)
private def box27686_21_gram261_run0 : Option (Grid 12) := box27686_21_gram261_run0Rows.map Grid.ofRows
private theorem box27686_21_gram261_run0_eq : (box27686_21_gram260_left.bind (run row27686Orientation.signs 32 0x73a871a8a387817487a1874173a8817387a184a18741817387a184a18471817387a1817387a1817387a1817387a187938493817387a1974090838173809187939873917398719740807387a19741a3417031403187a39143a471a37143717341)) = box27686_21_gram261_run0 := by decide +kernel

private def box27686_21_gram261_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram261_run0.bind (run row27686Orientation.signs 16 0x73a871a8a387817487a1874173a8817387a184a18741817387a184a184718173))).map Grid.toRows)
private def box27686_21_gram261_run32 : Option (Grid 12) := box27686_21_gram261_run32Rows.map Grid.ofRows
private theorem box27686_21_gram261_run32_eq : (box27686_21_gram261_run0.bind (run row27686Orientation.signs 16 0x73a871a8a387817487a1874173a8817387a184a18741817387a184a184718173)) = box27686_21_gram261_run32 := by decide +kernel

private theorem box27686_21_gram261_run : box27686_21_gram260_left.bind (run row27686Orientation.signs 48 0x73a871a8a387817487a1874173a8817387a184a18741817387a184a18471817387a1817387a1817387a1817387a187938493817387a1974090838173809187939873917398719740807387a19741a3417031403187a39143a471a37143717341) = box27686_21_gram261_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x73a871a8a387817487a1874173a8817387a184a18741817387a184a18471817387a1817387a1817387a1817387a187938493817387a1974090838173809187939873917398719740807387a19741a3417031403187a39143a471a37143717341 box27686_21_gram261_run0_eq (box27686_21_gram261_run32_eq)

private def box27686_21_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram261_run32 0 0 1 10 (104969822908416) false).map Grid.toRows)
private def box27686_21_gram261_left : Option (Grid 12) := box27686_21_gram261_leftRows.map Grid.ofRows
private theorem box27686_21_gram261_left_eq : splitChild? row27686Orientation.signs box27686_21_gram261_run32 0 0 1 10 (104969822908416) false = box27686_21_gram261_left := by decide +kernel

private def box27686_21_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram261_run32 0 0 1 10 (104969822908416) true).map Grid.toRows)
private def box27686_21_gram261_right : Option (Grid 12) := box27686_21_gram261_rightRows.map Grid.ofRows
private theorem box27686_21_gram261_right_eq : splitChild? row27686Orientation.signs box27686_21_gram261_run32 0 0 1 10 (104969822908416) true = box27686_21_gram261_right := by decide +kernel

private def box27686_21_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram261_left.bind (run row27686Orientation.signs 3 0x87a3a3718741))).map Grid.toRows)
private def box27686_21_gram262_run0 : Option (Grid 12) := box27686_21_gram262_run0Rows.map Grid.ofRows
private theorem box27686_21_gram262_run0_eq : (box27686_21_gram261_left.bind (run row27686Orientation.signs 3 0x87a3a3718741)) = box27686_21_gram262_run0 := by decide +kernel

private theorem box27686_21_gram262_run : box27686_21_gram261_left.bind (run row27686Orientation.signs 3 0x87a3a3718741) = box27686_21_gram262_run0 :=
  box27686_21_gram262_run0_eq

def box27686_21_gram262 : Tree 12 := .close 3 0x87a3a3718741
private theorem box27686_21_gram262_checked : box27686_21_gram262.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram261_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram262_run (by decide +kernel)

private def box27686_21_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram261_right.bind (run row27686Orientation.signs 3 0x317471434371))).map Grid.toRows)
private def box27686_21_gram263_run0 : Option (Grid 12) := box27686_21_gram263_run0Rows.map Grid.ofRows
private theorem box27686_21_gram263_run0_eq : (box27686_21_gram261_right.bind (run row27686Orientation.signs 3 0x317471434371)) = box27686_21_gram263_run0 := by decide +kernel

private theorem box27686_21_gram263_run : box27686_21_gram261_right.bind (run row27686Orientation.signs 3 0x317471434371) = box27686_21_gram263_run0 :=
  box27686_21_gram263_run0_eq

def box27686_21_gram263 : Tree 12 := .close 3 0x317471434371
private theorem box27686_21_gram263_checked : box27686_21_gram263.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram261_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram263_run (by decide +kernel)

def box27686_21_gram261 : Tree 12 := .split 48 0x73a871a8a387817487a1874173a8817387a184a18741817387a184a18471817387a1817387a1817387a1817387a187938493817387a1974090838173809187939873917398719740807387a19741a3417031403187a39143a471a37143717341 1 10 (104969822908416) box27686_21_gram262 box27686_21_gram263
private theorem box27686_21_gram261_checked : box27686_21_gram261.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram260_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram261_run box27686_21_gram261_left_eq box27686_21_gram261_right_eq box27686_21_gram262_checked box27686_21_gram263_checked

private def box27686_21_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram260_right.bind (run row27686Orientation.signs 25 0x2173213032102173213032102173213032102130321021733210217321303210217321304031327075a375a1437173417031))).map Grid.toRows)
private def box27686_21_gram264_run0 : Option (Grid 12) := box27686_21_gram264_run0Rows.map Grid.ofRows
private theorem box27686_21_gram264_run0_eq : (box27686_21_gram260_right.bind (run row27686Orientation.signs 25 0x2173213032102173213032102173213032102130321021733210217321303210217321304031327075a375a1437173417031)) = box27686_21_gram264_run0 := by decide +kernel

private theorem box27686_21_gram264_run : box27686_21_gram260_right.bind (run row27686Orientation.signs 25 0x2173213032102173213032102173213032102130321021733210217321303210217321304031327075a375a1437173417031) = box27686_21_gram264_run0 :=
  box27686_21_gram264_run0_eq

private def box27686_21_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram264_run0 0 0 1 7 (-82107188418115) false).map Grid.toRows)
private def box27686_21_gram264_left : Option (Grid 12) := box27686_21_gram264_leftRows.map Grid.ofRows
private theorem box27686_21_gram264_left_eq : splitChild? row27686Orientation.signs box27686_21_gram264_run0 0 0 1 7 (-82107188418115) false = box27686_21_gram264_left := by decide +kernel

private def box27686_21_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram264_run0 0 0 1 7 (-82107188418115) true).map Grid.toRows)
private def box27686_21_gram264_right : Option (Grid 12) := box27686_21_gram264_rightRows.map Grid.ofRows
private theorem box27686_21_gram264_right_eq : splitChild? row27686Orientation.signs box27686_21_gram264_run0 0 0 1 7 (-82107188418115) true = box27686_21_gram264_right := by decide +kernel

private def box27686_21_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram264_left.bind (run row27686Orientation.signs 2 0x31744371))).map Grid.toRows)
private def box27686_21_gram265_run0 : Option (Grid 12) := box27686_21_gram265_run0Rows.map Grid.ofRows
private theorem box27686_21_gram265_run0_eq : (box27686_21_gram264_left.bind (run row27686Orientation.signs 2 0x31744371)) = box27686_21_gram265_run0 := by decide +kernel

private theorem box27686_21_gram265_run : box27686_21_gram264_left.bind (run row27686Orientation.signs 2 0x31744371) = box27686_21_gram265_run0 :=
  box27686_21_gram265_run0_eq

def box27686_21_gram265 : Tree 12 := .close 2 0x31744371
private theorem box27686_21_gram265_checked : box27686_21_gram265.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram264_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram265_run (by decide +kernel)

private def box27686_21_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram264_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6b376b7947394987396739743b792769263527632862197402130321086b963b9b398b38773948793987392738273527381732173967263526152763270328741632197402130632092103210b79470949274917484935273817321739743904361526052703298715371974150419731403191402130321087a375a3527321739143904375a15471a37153714371734121303210))).map Grid.toRows)
private def box27686_21_gram266_run0 : Option (Grid 12) := box27686_21_gram266_run0Rows.map Grid.ofRows
private theorem box27686_21_gram266_run0_eq : (box27686_21_gram264_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6b376b7947394987396739743b792769263527632862197402130321086b963b9b398b38773948793987392738273527381732173967263526152763270328741632197402130632092103210b79470949274917484935273817321739743904361526052703298715371974150419731403191402130321087a375a3527321739143904375a15471a37153714371734121303210)) = box27686_21_gram266_run0 := by decide +kernel

private def box27686_21_gram266_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram266_run0.bind (run row27686Orientation.signs 32 0x63b8b39898b6b376b7947394987396739743b792769263527632862197402130321086b963b9b398b38773948793987392738273527381732173967263526152763270328741632197402130632092103210b794709492749174))).map Grid.toRows)
private def box27686_21_gram266_run32 : Option (Grid 12) := box27686_21_gram266_run32Rows.map Grid.ofRows
private theorem box27686_21_gram266_run32_eq : (box27686_21_gram266_run0.bind (run row27686Orientation.signs 32 0x63b8b39898b6b376b7947394987396739743b792769263527632862197402130321086b963b9b398b38773948793987392738273527381732173967263526152763270328741632197402130632092103210b794709492749174)) = box27686_21_gram266_run32 := by decide +kernel

private def box27686_21_gram266_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram266_run32.bind (run row27686Orientation.signs 13 0x63b8b39898b6b376b7947394987396739743b792769263527632))).map Grid.toRows)
private def box27686_21_gram266_run64 : Option (Grid 12) := box27686_21_gram266_run64Rows.map Grid.ofRows
private theorem box27686_21_gram266_run64_eq : (box27686_21_gram266_run32.bind (run row27686Orientation.signs 13 0x63b8b39898b6b376b7947394987396739743b792769263527632)) = box27686_21_gram266_run64 := by decide +kernel

private theorem box27686_21_gram266_run : box27686_21_gram264_right.bind (run row27686Orientation.signs 77 0x63b8b39898b6b376b7947394987396739743b792769263527632862197402130321086b963b9b398b38773948793987392738273527381732173967263526152763270328741632197402130632092103210b79470949274917484935273817321739743904361526052703298715371974150419731403191402130321087a375a3527321739143904375a15471a37153714371734121303210) = box27686_21_gram266_run64 :=
  run_from_eq row27686Orientation.signs 32 45 0x63b8b39898b6b376b7947394987396739743b792769263527632862197402130321086b963b9b398b38773948793987392738273527381732173967263526152763270328741632197402130632092103210b79470949274917484935273817321739743904361526052703298715371974150419731403191402130321087a375a3527321739143904375a15471a37153714371734121303210 box27686_21_gram266_run0_eq (run_from_eq row27686Orientation.signs 32 13 0x63b8b39898b6b376b7947394987396739743b792769263527632862197402130321086b963b9b398b38773948793987392738273527381732173967263526152763270328741632197402130632092103210b794709492749174 box27686_21_gram266_run32_eq (box27686_21_gram266_run64_eq))

def box27686_21_gram266 : Tree 12 := .close 77 0x63b8b39898b6b376b7947394987396739743b792769263527632862197402130321086b963b9b398b38773948793987392738273527381732173967263526152763270328741632197402130632092103210b79470949274917484935273817321739743904361526052703298715371974150419731403191402130321087a375a3527321739143904375a15471a37153714371734121303210
private theorem box27686_21_gram266_checked : box27686_21_gram266.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram264_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram266_run (by decide +kernel)

def box27686_21_gram264 : Tree 12 := .split 25 0x2173213032102173213032102173213032102130321021733210217321303210217321304031327075a375a1437173417031 1 7 (-82107188418115) box27686_21_gram265 box27686_21_gram266
private theorem box27686_21_gram264_checked : box27686_21_gram264.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram260_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram264_run box27686_21_gram264_left_eq box27686_21_gram264_right_eq box27686_21_gram265_checked box27686_21_gram266_checked

def box27686_21_gram260 : Tree 12 := .split 4 0x437575a154a1a471 1 7 (-93538505663266) box27686_21_gram261 box27686_21_gram264
private theorem box27686_21_gram260_checked : box27686_21_gram260.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram256_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram260_run box27686_21_gram260_left_eq box27686_21_gram260_right_eq box27686_21_gram261_checked box27686_21_gram264_checked

def box27686_21_gram256 : Tree 12 := .split 0 0x0 1 10 (93538505663265) box27686_21_gram257 box27686_21_gram260
private theorem box27686_21_gram256_checked : box27686_21_gram256.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram250_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram256_run box27686_21_gram256_left_eq box27686_21_gram256_right_eq box27686_21_gram257_checked box27686_21_gram260_checked

def box27686_21_gram250 : Tree 12 := .split 0 0x0 3 7 (-53188228579910) box27686_21_gram251 box27686_21_gram256
private theorem box27686_21_gram250_checked : box27686_21_gram250.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram240_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram250_run box27686_21_gram250_left_eq box27686_21_gram250_right_eq box27686_21_gram251_checked box27686_21_gram256_checked

def box27686_21_gram240 : Tree 12 := .split 0 0x0 1 10 (70675871172963) box27686_21_gram241 box27686_21_gram250
private theorem box27686_21_gram240_checked : box27686_21_gram240.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram239_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram240_run box27686_21_gram240_left_eq box27686_21_gram240_right_eq box27686_21_gram241_checked box27686_21_gram250_checked

private def box27686_21_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram239_right.bind (run row27686Orientation.signs 6 0x213070323270703232707031))).map Grid.toRows)
private def box27686_21_gram267_run0 : Option (Grid 12) := box27686_21_gram267_run0Rows.map Grid.ofRows
private theorem box27686_21_gram267_run0_eq : (box27686_21_gram239_right.bind (run row27686Orientation.signs 6 0x213070323270703232707031)) = box27686_21_gram267_run0 := by decide +kernel

private theorem box27686_21_gram267_run : box27686_21_gram239_right.bind (run row27686Orientation.signs 6 0x213070323270703232707031) = box27686_21_gram267_run0 :=
  box27686_21_gram267_run0_eq

private def box27686_21_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram267_run0 0 0 1 10 (70675871172963) false).map Grid.toRows)
private def box27686_21_gram267_left : Option (Grid 12) := box27686_21_gram267_leftRows.map Grid.ofRows
private theorem box27686_21_gram267_left_eq : splitChild? row27686Orientation.signs box27686_21_gram267_run0 0 0 1 10 (70675871172963) false = box27686_21_gram267_left := by decide +kernel

private def box27686_21_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram267_run0 0 0 1 10 (70675871172963) true).map Grid.toRows)
private def box27686_21_gram267_right : Option (Grid 12) := box27686_21_gram267_rightRows.map Grid.ofRows
private theorem box27686_21_gram267_right_eq : splitChild? row27686Orientation.signs box27686_21_gram267_run0 0 0 1 10 (70675871172963) true = box27686_21_gram267_right := by decide +kernel

private theorem box27686_21_gram268_run : box27686_21_gram267_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram267_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram267_left

private def box27686_21_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram267_left 0 0 3 7 (-53188228579910) false).map Grid.toRows)
private def box27686_21_gram268_left : Option (Grid 12) := box27686_21_gram268_leftRows.map Grid.ofRows
private theorem box27686_21_gram268_left_eq : splitChild? row27686Orientation.signs box27686_21_gram267_left 0 0 3 7 (-53188228579910) false = box27686_21_gram268_left := by decide +kernel

private def box27686_21_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram267_left 0 0 3 7 (-53188228579910) true).map Grid.toRows)
private def box27686_21_gram268_right : Option (Grid 12) := box27686_21_gram268_rightRows.map Grid.ofRows
private theorem box27686_21_gram268_right_eq : splitChild? row27686Orientation.signs box27686_21_gram267_left 0 0 3 7 (-53188228579910) true = box27686_21_gram268_right := by decide +kernel

private def box27686_21_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram268_left.bind (run row27686Orientation.signs 10 0x7321213032102173321021732130321021a7a273))).map Grid.toRows)
private def box27686_21_gram269_run0 : Option (Grid 12) := box27686_21_gram269_run0Rows.map Grid.ofRows
private theorem box27686_21_gram269_run0_eq : (box27686_21_gram268_left.bind (run row27686Orientation.signs 10 0x7321213032102173321021732130321021a7a273)) = box27686_21_gram269_run0 := by decide +kernel

private theorem box27686_21_gram269_run : box27686_21_gram268_left.bind (run row27686Orientation.signs 10 0x7321213032102173321021732130321021a7a273) = box27686_21_gram269_run0 :=
  box27686_21_gram269_run0_eq

def box27686_21_gram269 : Tree 12 := .close 10 0x7321213032102173321021732130321021a7a273
private theorem box27686_21_gram269_checked : box27686_21_gram269.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram268_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram269_run (by decide +kernel)

private def box27686_21_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram268_right.bind (run row27686Orientation.signs 21 0x731071327032327170317321213032102173713232717321213032102173713232712130321021733270))).map Grid.toRows)
private def box27686_21_gram270_run0 : Option (Grid 12) := box27686_21_gram270_run0Rows.map Grid.ofRows
private theorem box27686_21_gram270_run0_eq : (box27686_21_gram268_right.bind (run row27686Orientation.signs 21 0x731071327032327170317321213032102173713232717321213032102173713232712130321021733270)) = box27686_21_gram270_run0 := by decide +kernel

private theorem box27686_21_gram270_run : box27686_21_gram268_right.bind (run row27686Orientation.signs 21 0x731071327032327170317321213032102173713232717321213032102173713232712130321021733270) = box27686_21_gram270_run0 :=
  box27686_21_gram270_run0_eq

def box27686_21_gram270 : Tree 12 := .close 21 0x731071327032327170317321213032102173713232717321213032102173713232712130321021733270
private theorem box27686_21_gram270_checked : box27686_21_gram270.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram268_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram270_run (by decide +kernel)

def box27686_21_gram268 : Tree 12 := .split 0 0x0 3 7 (-53188228579910) box27686_21_gram269 box27686_21_gram270
private theorem box27686_21_gram268_checked : box27686_21_gram268.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram267_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram268_run box27686_21_gram268_left_eq box27686_21_gram268_right_eq box27686_21_gram269_checked box27686_21_gram270_checked

private theorem box27686_21_gram271_run : box27686_21_gram267_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram267_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram267_right

private def box27686_21_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram267_right 0 0 3 7 (-53188228579910) false).map Grid.toRows)
private def box27686_21_gram271_left : Option (Grid 12) := box27686_21_gram271_leftRows.map Grid.ofRows
private theorem box27686_21_gram271_left_eq : splitChild? row27686Orientation.signs box27686_21_gram267_right 0 0 3 7 (-53188228579910) false = box27686_21_gram271_left := by decide +kernel

private def box27686_21_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram267_right 0 0 3 7 (-53188228579910) true).map Grid.toRows)
private def box27686_21_gram271_right : Option (Grid 12) := box27686_21_gram271_rightRows.map Grid.ofRows
private theorem box27686_21_gram271_right_eq : splitChild? row27686Orientation.signs box27686_21_gram267_right 0 0 3 7 (-53188228579910) true = box27686_21_gram271_right := by decide +kernel

private def box27686_21_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram271_left.bind (run row27686Orientation.signs 8 0x73212130321021733210217332707032))).map Grid.toRows)
private def box27686_21_gram272_run0 : Option (Grid 12) := box27686_21_gram272_run0Rows.map Grid.ofRows
private theorem box27686_21_gram272_run0_eq : (box27686_21_gram271_left.bind (run row27686Orientation.signs 8 0x73212130321021733210217332707032)) = box27686_21_gram272_run0 := by decide +kernel

private theorem box27686_21_gram272_run : box27686_21_gram271_left.bind (run row27686Orientation.signs 8 0x73212130321021733210217332707032) = box27686_21_gram272_run0 :=
  box27686_21_gram272_run0_eq

def box27686_21_gram272 : Tree 12 := .close 8 0x73212130321021733210217332707032
private theorem box27686_21_gram272_checked : box27686_21_gram272.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram271_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram272_run (by decide +kernel)

private def box27686_21_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram271_right.bind (run row27686Orientation.signs 21 0x731071327032327170317321213032102173713232717321213032102173713232712130321021733270))).map Grid.toRows)
private def box27686_21_gram273_run0 : Option (Grid 12) := box27686_21_gram273_run0Rows.map Grid.ofRows
private theorem box27686_21_gram273_run0_eq : (box27686_21_gram271_right.bind (run row27686Orientation.signs 21 0x731071327032327170317321213032102173713232717321213032102173713232712130321021733270)) = box27686_21_gram273_run0 := by decide +kernel

private theorem box27686_21_gram273_run : box27686_21_gram271_right.bind (run row27686Orientation.signs 21 0x731071327032327170317321213032102173713232717321213032102173713232712130321021733270) = box27686_21_gram273_run0 :=
  box27686_21_gram273_run0_eq

def box27686_21_gram273 : Tree 12 := .close 21 0x731071327032327170317321213032102173713232717321213032102173713232712130321021733270
private theorem box27686_21_gram273_checked : box27686_21_gram273.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram271_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram273_run (by decide +kernel)

def box27686_21_gram271 : Tree 12 := .split 0 0x0 3 7 (-53188228579910) box27686_21_gram272 box27686_21_gram273
private theorem box27686_21_gram271_checked : box27686_21_gram271.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram267_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram271_run box27686_21_gram271_left_eq box27686_21_gram271_right_eq box27686_21_gram272_checked box27686_21_gram273_checked

def box27686_21_gram267 : Tree 12 := .split 6 0x213070323270703232707031 1 10 (70675871172963) box27686_21_gram268 box27686_21_gram271
private theorem box27686_21_gram267_checked : box27686_21_gram267.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram239_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram267_run box27686_21_gram267_left_eq box27686_21_gram267_right_eq box27686_21_gram268_checked box27686_21_gram271_checked

def box27686_21_gram239 : Tree 12 := .split 0 0x0 1 7 (-70675871172964) box27686_21_gram240 box27686_21_gram267
theorem box27686_21_gram239_checked : box27686_21_gram239.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram238_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram239_run box27686_21_gram239_left_eq box27686_21_gram239_right_eq box27686_21_gram240_checked box27686_21_gram267_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
