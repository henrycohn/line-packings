module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27135Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27135Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27135 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27135_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27135Pattern row27135Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box27135_15_start : Option (Grid 12) := box27135_15_startRows.map Grid.ofRows
private theorem box27135_15_start_eq : (some (angleStart row27135Pattern row27135Cuts (209329421742506, 209698857649439))) = box27135_15_start := by decide +kernel

private def box27135_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_15_start.bind (run row27135Orientation.signs 10 0x21303210213032102130321064a9a04390412130))).map Grid.toRows)
private def box27135_15_gram0_run0 : Option (Grid 12) := box27135_15_gram0_run0Rows.map Grid.ofRows
private theorem box27135_15_gram0_run0_eq : (box27135_15_start.bind (run row27135Orientation.signs 10 0x21303210213032102130321064a9a04390412130)) = box27135_15_gram0_run0 := by decide +kernel

private theorem box27135_15_gram0_run : box27135_15_start.bind (run row27135Orientation.signs 10 0x21303210213032102130321064a9a04390412130) = box27135_15_gram0_run0 :=
  box27135_15_gram0_run0_eq

private def box27135_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_15_gram0_run0 0 0 0 9 (-60183130001448) false).map Grid.toRows)
private def box27135_15_gram0_left : Option (Grid 12) := box27135_15_gram0_leftRows.map Grid.ofRows
private theorem box27135_15_gram0_left_eq : splitChild? row27135Orientation.signs box27135_15_gram0_run0 0 0 0 9 (-60183130001448) false = box27135_15_gram0_left := by decide +kernel

private def box27135_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_15_gram0_run0 0 0 0 9 (-60183130001448) true).map Grid.toRows)
private def box27135_15_gram0_right : Option (Grid 12) := box27135_15_gram0_rightRows.map Grid.ofRows
private theorem box27135_15_gram0_right_eq : splitChild? row27135Orientation.signs box27135_15_gram0_run0 0 0 0 9 (-60183130001448) true = box27135_15_gram0_right := by decide +kernel

private theorem box27135_15_gram1_run : box27135_15_gram0_left.bind (run row27135Orientation.signs 0 0x0) = box27135_15_gram0_left :=
  run_from_zero row27135Orientation.signs 0 box27135_15_gram0_left

private def box27135_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_15_gram0_left 0 0 4 6 (-104701788894060) false).map Grid.toRows)
private def box27135_15_gram1_left : Option (Grid 12) := box27135_15_gram1_leftRows.map Grid.ofRows
private theorem box27135_15_gram1_left_eq : splitChild? row27135Orientation.signs box27135_15_gram0_left 0 0 4 6 (-104701788894060) false = box27135_15_gram1_left := by decide +kernel

private def box27135_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_15_gram0_left 0 0 4 6 (-104701788894060) true).map Grid.toRows)
private def box27135_15_gram1_right : Option (Grid 12) := box27135_15_gram1_rightRows.map Grid.ofRows
private theorem box27135_15_gram1_right_eq : splitChild? row27135Orientation.signs box27135_15_gram0_left 0 0 4 6 (-104701788894060) true = box27135_15_gram1_right := by decide +kernel

private def box27135_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_15_gram1_left.bind (run row27135Orientation.signs 8 0x64a9a69464a9a69464a9a69464a9a694))).map Grid.toRows)
private def box27135_15_gram2_run0 : Option (Grid 12) := box27135_15_gram2_run0Rows.map Grid.ofRows
private theorem box27135_15_gram2_run0_eq : (box27135_15_gram1_left.bind (run row27135Orientation.signs 8 0x64a9a69464a9a69464a9a69464a9a694)) = box27135_15_gram2_run0 := by decide +kernel

private theorem box27135_15_gram2_run : box27135_15_gram1_left.bind (run row27135Orientation.signs 8 0x64a9a69464a9a69464a9a69464a9a694) = box27135_15_gram2_run0 :=
  box27135_15_gram2_run0_eq

def box27135_15_gram2 : Tree 12 := .close 8 0x64a9a69464a9a69464a9a69464a9a694
private theorem box27135_15_gram2_checked : box27135_15_gram2.checkToFrom row27135Orientation.signs (fun _ => false) box27135_15_gram1_left = true :=
  Tree.checkToFrom_close_eq box27135_15_gram2_run (by decide +kernel)

private theorem box27135_15_gram3_run : box27135_15_gram1_right.bind (run row27135Orientation.signs 0 0x0) = box27135_15_gram1_right :=
  run_from_zero row27135Orientation.signs 0 box27135_15_gram1_right

private def box27135_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_15_gram1_right 0 0 0 9 (-109065037210248) false).map Grid.toRows)
private def box27135_15_gram3_left : Option (Grid 12) := box27135_15_gram3_leftRows.map Grid.ofRows
private theorem box27135_15_gram3_left_eq : splitChild? row27135Orientation.signs box27135_15_gram1_right 0 0 0 9 (-109065037210248) false = box27135_15_gram3_left := by decide +kernel

private def box27135_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_15_gram1_right 0 0 0 9 (-109065037210248) true).map Grid.toRows)
private def box27135_15_gram3_right : Option (Grid 12) := box27135_15_gram3_rightRows.map Grid.ofRows
private theorem box27135_15_gram3_right_eq : splitChild? row27135Orientation.signs box27135_15_gram1_right 0 0 0 9 (-109065037210248) true = box27135_15_gram3_right := by decide +kernel

private def box27135_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_15_gram3_left.bind (run row27135Orientation.signs 1 0x6094))).map Grid.toRows)
private def box27135_15_gram4_run0 : Option (Grid 12) := box27135_15_gram4_run0Rows.map Grid.ofRows
private theorem box27135_15_gram4_run0_eq : (box27135_15_gram3_left.bind (run row27135Orientation.signs 1 0x6094)) = box27135_15_gram4_run0 := by decide +kernel

private theorem box27135_15_gram4_run : box27135_15_gram3_left.bind (run row27135Orientation.signs 1 0x6094) = box27135_15_gram4_run0 :=
  box27135_15_gram4_run0_eq

private def box27135_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_15_gram4_run0 0 0 4 6 (-67289080423831) false).map Grid.toRows)
private def box27135_15_gram4_left : Option (Grid 12) := box27135_15_gram4_leftRows.map Grid.ofRows
private theorem box27135_15_gram4_left_eq : splitChild? row27135Orientation.signs box27135_15_gram4_run0 0 0 4 6 (-67289080423831) false = box27135_15_gram4_left := by decide +kernel

private def box27135_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_15_gram4_run0 0 0 4 6 (-67289080423831) true).map Grid.toRows)
private def box27135_15_gram4_right : Option (Grid 12) := box27135_15_gram4_rightRows.map Grid.ofRows
private theorem box27135_15_gram4_right_eq : splitChild? row27135Orientation.signs box27135_15_gram4_run0 0 0 4 6 (-67289080423831) true = box27135_15_gram4_right := by decide +kernel

private def box27135_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_15_gram4_left.bind (run row27135Orientation.signs 1 0xa694))).map Grid.toRows)
private def box27135_15_gram5_run0 : Option (Grid 12) := box27135_15_gram5_run0Rows.map Grid.ofRows
private theorem box27135_15_gram5_run0_eq : (box27135_15_gram4_left.bind (run row27135Orientation.signs 1 0xa694)) = box27135_15_gram5_run0 := by decide +kernel

private theorem box27135_15_gram5_run : box27135_15_gram4_left.bind (run row27135Orientation.signs 1 0xa694) = box27135_15_gram5_run0 :=
  box27135_15_gram5_run0_eq

private def box27135_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_15_gram5_run0 0 0 0 9 (-130711680418302) false).map Grid.toRows)
private def box27135_15_gram5_left : Option (Grid 12) := box27135_15_gram5_leftRows.map Grid.ofRows
private theorem box27135_15_gram5_left_eq : splitChild? row27135Orientation.signs box27135_15_gram5_run0 0 0 0 9 (-130711680418302) false = box27135_15_gram5_left := by decide +kernel

private def box27135_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_15_gram5_run0 0 0 0 9 (-130711680418302) true).map Grid.toRows)
private def box27135_15_gram5_right : Option (Grid 12) := box27135_15_gram5_rightRows.map Grid.ofRows
private theorem box27135_15_gram5_right_eq : splitChild? row27135Orientation.signs box27135_15_gram5_run0 0 0 0 9 (-130711680418302) true = box27135_15_gram5_right := by decide +kernel

private def box27135_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_15_gram5_left.bind (run row27135Orientation.signs 1 0x9140))).map Grid.toRows)
private def box27135_15_gram6_run0 : Option (Grid 12) := box27135_15_gram6_run0Rows.map Grid.ofRows
private theorem box27135_15_gram6_run0_eq : (box27135_15_gram5_left.bind (run row27135Orientation.signs 1 0x9140)) = box27135_15_gram6_run0 := by decide +kernel

private theorem box27135_15_gram6_run : box27135_15_gram5_left.bind (run row27135Orientation.signs 1 0x9140) = box27135_15_gram6_run0 :=
  box27135_15_gram6_run0_eq

def box27135_15_gram6 : Tree 12 := .close 1 0x9140
private theorem box27135_15_gram6_checked : box27135_15_gram6.checkToFrom row27135Orientation.signs (fun _ => false) box27135_15_gram5_left = true :=
  Tree.checkToFrom_close_eq box27135_15_gram6_run (by decide +kernel)

private theorem box27135_15_gram7_run : box27135_15_gram5_right.bind (run row27135Orientation.signs 0 0x0) = box27135_15_gram5_right :=
  run_from_zero row27135Orientation.signs 0 box27135_15_gram5_right

private def box27135_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_15_gram5_right 0 0 4 6 (-85995434658946) false).map Grid.toRows)
private def box27135_15_gram7_left : Option (Grid 12) := box27135_15_gram7_leftRows.map Grid.ofRows
private theorem box27135_15_gram7_left_eq : splitChild? row27135Orientation.signs box27135_15_gram5_right 0 0 4 6 (-85995434658946) false = box27135_15_gram7_left := by decide +kernel

private def box27135_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_15_gram5_right 0 0 4 6 (-85995434658946) true).map Grid.toRows)
private def box27135_15_gram7_right : Option (Grid 12) := box27135_15_gram7_rightRows.map Grid.ofRows
private theorem box27135_15_gram7_right_eq : splitChild? row27135Orientation.signs box27135_15_gram5_right 0 0 4 6 (-85995434658946) true = box27135_15_gram7_right := by decide +kernel

private def box27135_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_15_gram7_left.bind (run row27135Orientation.signs 8 0xa094906260a4a062a264429692a6a694))).map Grid.toRows)
private def box27135_15_gram8_run0 : Option (Grid 12) := box27135_15_gram8_run0Rows.map Grid.ofRows
private theorem box27135_15_gram8_run0_eq : (box27135_15_gram7_left.bind (run row27135Orientation.signs 8 0xa094906260a4a062a264429692a6a694)) = box27135_15_gram8_run0 := by decide +kernel

private theorem box27135_15_gram8_run : box27135_15_gram7_left.bind (run row27135Orientation.signs 8 0xa094906260a4a062a264429692a6a694) = box27135_15_gram8_run0 :=
  box27135_15_gram8_run0_eq

def box27135_15_gram8 : Tree 12 := .close 8 0xa094906260a4a062a264429692a6a694
private theorem box27135_15_gram8_checked : box27135_15_gram8.checkToFrom row27135Orientation.signs (fun _ => false) box27135_15_gram7_left = true :=
  Tree.checkToFrom_close_eq box27135_15_gram8_run (by decide +kernel)

private def box27135_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_15_gram7_right.bind (run row27135Orientation.signs 8 0x906260a4a094906292a6a6946094a064))).map Grid.toRows)
private def box27135_15_gram9_run0 : Option (Grid 12) := box27135_15_gram9_run0Rows.map Grid.ofRows
private theorem box27135_15_gram9_run0_eq : (box27135_15_gram7_right.bind (run row27135Orientation.signs 8 0x906260a4a094906292a6a6946094a064)) = box27135_15_gram9_run0 := by decide +kernel

private theorem box27135_15_gram9_run : box27135_15_gram7_right.bind (run row27135Orientation.signs 8 0x906260a4a094906292a6a6946094a064) = box27135_15_gram9_run0 :=
  box27135_15_gram9_run0_eq

def box27135_15_gram9 : Tree 12 := .close 8 0x906260a4a094906292a6a6946094a064
private theorem box27135_15_gram9_checked : box27135_15_gram9.checkToFrom row27135Orientation.signs (fun _ => false) box27135_15_gram7_right = true :=
  Tree.checkToFrom_close_eq box27135_15_gram9_run (by decide +kernel)

def box27135_15_gram7 : Tree 12 := .split 0 0x0 4 6 (-85995434658946) box27135_15_gram8 box27135_15_gram9
private theorem box27135_15_gram7_checked : box27135_15_gram7.checkToFrom row27135Orientation.signs (fun _ => false) box27135_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box27135_15_gram7_run box27135_15_gram7_left_eq box27135_15_gram7_right_eq box27135_15_gram8_checked box27135_15_gram9_checked

def box27135_15_gram5 : Tree 12 := .split 1 0xa694 0 9 (-130711680418302) box27135_15_gram6 box27135_15_gram7
private theorem box27135_15_gram5_checked : box27135_15_gram5.checkToFrom row27135Orientation.signs (fun _ => false) box27135_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box27135_15_gram5_run box27135_15_gram5_left_eq box27135_15_gram5_right_eq box27135_15_gram6_checked box27135_15_gram7_checked

private def box27135_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_15_gram4_right.bind (run row27135Orientation.signs 2 0x61946094))).map Grid.toRows)
private def box27135_15_gram10_run0 : Option (Grid 12) := box27135_15_gram10_run0Rows.map Grid.ofRows
private theorem box27135_15_gram10_run0_eq : (box27135_15_gram4_right.bind (run row27135Orientation.signs 2 0x61946094)) = box27135_15_gram10_run0 := by decide +kernel

private theorem box27135_15_gram10_run : box27135_15_gram4_right.bind (run row27135Orientation.signs 2 0x61946094) = box27135_15_gram10_run0 :=
  box27135_15_gram10_run0_eq

private def box27135_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_15_gram10_run0 0 0 0 9 (-133505990814648) false).map Grid.toRows)
private def box27135_15_gram10_left : Option (Grid 12) := box27135_15_gram10_leftRows.map Grid.ofRows
private theorem box27135_15_gram10_left_eq : splitChild? row27135Orientation.signs box27135_15_gram10_run0 0 0 0 9 (-133505990814648) false = box27135_15_gram10_left := by decide +kernel

private def box27135_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_15_gram10_run0 0 0 0 9 (-133505990814648) true).map Grid.toRows)
private def box27135_15_gram10_right : Option (Grid 12) := box27135_15_gram10_rightRows.map Grid.ofRows
private theorem box27135_15_gram10_right_eq : splitChild? row27135Orientation.signs box27135_15_gram10_run0 0 0 0 9 (-133505990814648) true = box27135_15_gram10_right := by decide +kernel

private def box27135_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_15_gram10_left.bind (run row27135Orientation.signs 1 0x9140))).map Grid.toRows)
private def box27135_15_gram11_run0 : Option (Grid 12) := box27135_15_gram11_run0Rows.map Grid.ofRows
private theorem box27135_15_gram11_run0_eq : (box27135_15_gram10_left.bind (run row27135Orientation.signs 1 0x9140)) = box27135_15_gram11_run0 := by decide +kernel

private theorem box27135_15_gram11_run : box27135_15_gram10_left.bind (run row27135Orientation.signs 1 0x9140) = box27135_15_gram11_run0 :=
  box27135_15_gram11_run0_eq

def box27135_15_gram11 : Tree 12 := .close 1 0x9140
private theorem box27135_15_gram11_checked : box27135_15_gram11.checkToFrom row27135Orientation.signs (fun _ => false) box27135_15_gram10_left = true :=
  Tree.checkToFrom_close_eq box27135_15_gram11_run (by decide +kernel)

private def box27135_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_15_gram10_right.bind (run row27135Orientation.signs 2 0xa1939340))).map Grid.toRows)
private def box27135_15_gram12_run0 : Option (Grid 12) := box27135_15_gram12_run0Rows.map Grid.ofRows
private theorem box27135_15_gram12_run0_eq : (box27135_15_gram10_right.bind (run row27135Orientation.signs 2 0xa1939340)) = box27135_15_gram12_run0 := by decide +kernel

private theorem box27135_15_gram12_run : box27135_15_gram10_right.bind (run row27135Orientation.signs 2 0xa1939340) = box27135_15_gram12_run0 :=
  box27135_15_gram12_run0_eq

private def box27135_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_15_gram12_run0 0 0 4 6 (-48582726188717) false).map Grid.toRows)
private def box27135_15_gram12_left : Option (Grid 12) := box27135_15_gram12_leftRows.map Grid.ofRows
private theorem box27135_15_gram12_left_eq : splitChild? row27135Orientation.signs box27135_15_gram12_run0 0 0 4 6 (-48582726188717) false = box27135_15_gram12_left := by decide +kernel

private def box27135_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_15_gram12_run0 0 0 4 6 (-48582726188717) true).map Grid.toRows)
private def box27135_15_gram12_right : Option (Grid 12) := box27135_15_gram12_rightRows.map Grid.ofRows
private theorem box27135_15_gram12_right_eq : splitChild? row27135Orientation.signs box27135_15_gram12_run0 0 0 4 6 (-48582726188717) true = box27135_15_gram12_right := by decide +kernel

private def box27135_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_15_gram12_left.bind (run row27135Orientation.signs 2 0xa064a694))).map Grid.toRows)
private def box27135_15_gram13_run0 : Option (Grid 12) := box27135_15_gram13_run0Rows.map Grid.ofRows
private theorem box27135_15_gram13_run0_eq : (box27135_15_gram12_left.bind (run row27135Orientation.signs 2 0xa064a694)) = box27135_15_gram13_run0 := by decide +kernel

private theorem box27135_15_gram13_run : box27135_15_gram12_left.bind (run row27135Orientation.signs 2 0xa064a694) = box27135_15_gram13_run0 :=
  box27135_15_gram13_run0_eq

private def box27135_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_15_gram13_run0 0 0 0 9 (-121285514012448) false).map Grid.toRows)
private def box27135_15_gram13_left : Option (Grid 12) := box27135_15_gram13_leftRows.map Grid.ofRows
private theorem box27135_15_gram13_left_eq : splitChild? row27135Orientation.signs box27135_15_gram13_run0 0 0 0 9 (-121285514012448) false = box27135_15_gram13_left := by decide +kernel

private def box27135_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_15_gram13_run0 0 0 0 9 (-121285514012448) true).map Grid.toRows)
private def box27135_15_gram13_right : Option (Grid 12) := box27135_15_gram13_rightRows.map Grid.ofRows
private theorem box27135_15_gram13_right_eq : splitChild? row27135Orientation.signs box27135_15_gram13_run0 0 0 0 9 (-121285514012448) true = box27135_15_gram13_right := by decide +kernel

private def box27135_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_15_gram13_left.bind (run row27135Orientation.signs 6 0x90629231216061a460949340))).map Grid.toRows)
private def box27135_15_gram14_run0 : Option (Grid 12) := box27135_15_gram14_run0Rows.map Grid.ofRows
private theorem box27135_15_gram14_run0_eq : (box27135_15_gram13_left.bind (run row27135Orientation.signs 6 0x90629231216061a460949340)) = box27135_15_gram14_run0 := by decide +kernel

private theorem box27135_15_gram14_run : box27135_15_gram13_left.bind (run row27135Orientation.signs 6 0x90629231216061a460949340) = box27135_15_gram14_run0 :=
  box27135_15_gram14_run0_eq

def box27135_15_gram14 : Tree 12 := .close 6 0x90629231216061a460949340
private theorem box27135_15_gram14_checked : box27135_15_gram14.checkToFrom row27135Orientation.signs (fun _ => false) box27135_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box27135_15_gram14_run (by decide +kernel)

private def box27135_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_15_gram13_right.bind (run row27135Orientation.signs 1 0xa094))).map Grid.toRows)
private def box27135_15_gram15_run0 : Option (Grid 12) := box27135_15_gram15_run0Rows.map Grid.ofRows
private theorem box27135_15_gram15_run0_eq : (box27135_15_gram13_right.bind (run row27135Orientation.signs 1 0xa094)) = box27135_15_gram15_run0 := by decide +kernel

private theorem box27135_15_gram15_run : box27135_15_gram13_right.bind (run row27135Orientation.signs 1 0xa094) = box27135_15_gram15_run0 :=
  box27135_15_gram15_run0_eq

private def box27135_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_15_gram15_run0 0 0 4 6 (-57935903306274) false).map Grid.toRows)
private def box27135_15_gram15_left : Option (Grid 12) := box27135_15_gram15_leftRows.map Grid.ofRows
private theorem box27135_15_gram15_left_eq : splitChild? row27135Orientation.signs box27135_15_gram15_run0 0 0 4 6 (-57935903306274) false = box27135_15_gram15_left := by decide +kernel

private def box27135_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_15_gram15_run0 0 0 4 6 (-57935903306274) true).map Grid.toRows)
private def box27135_15_gram15_right : Option (Grid 12) := box27135_15_gram15_rightRows.map Grid.ofRows
private theorem box27135_15_gram15_right_eq : splitChild? row27135Orientation.signs box27135_15_gram15_run0 0 0 4 6 (-57935903306274) true = box27135_15_gram15_right := by decide +kernel

private def box27135_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_15_gram15_left.bind (run row27135Orientation.signs 5 0x20966094906292a6a694))).map Grid.toRows)
private def box27135_15_gram16_run0 : Option (Grid 12) := box27135_15_gram16_run0Rows.map Grid.ofRows
private theorem box27135_15_gram16_run0_eq : (box27135_15_gram15_left.bind (run row27135Orientation.signs 5 0x20966094906292a6a694)) = box27135_15_gram16_run0 := by decide +kernel

private theorem box27135_15_gram16_run : box27135_15_gram15_left.bind (run row27135Orientation.signs 5 0x20966094906292a6a694) = box27135_15_gram16_run0 :=
  box27135_15_gram16_run0_eq

def box27135_15_gram16 : Tree 12 := .close 5 0x20966094906292a6a694
private theorem box27135_15_gram16_checked : box27135_15_gram16.checkToFrom row27135Orientation.signs (fun _ => false) box27135_15_gram15_left = true :=
  Tree.checkToFrom_close_eq box27135_15_gram16_run (by decide +kernel)

private def box27135_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_15_gram15_right.bind (run row27135Orientation.signs 7 0x642042a64296a26092a6a6946094))).map Grid.toRows)
private def box27135_15_gram17_run0 : Option (Grid 12) := box27135_15_gram17_run0Rows.map Grid.ofRows
private theorem box27135_15_gram17_run0_eq : (box27135_15_gram15_right.bind (run row27135Orientation.signs 7 0x642042a64296a26092a6a6946094)) = box27135_15_gram17_run0 := by decide +kernel

private theorem box27135_15_gram17_run : box27135_15_gram15_right.bind (run row27135Orientation.signs 7 0x642042a64296a26092a6a6946094) = box27135_15_gram17_run0 :=
  box27135_15_gram17_run0_eq

def box27135_15_gram17 : Tree 12 := .close 7 0x642042a64296a26092a6a6946094
private theorem box27135_15_gram17_checked : box27135_15_gram17.checkToFrom row27135Orientation.signs (fun _ => false) box27135_15_gram15_right = true :=
  Tree.checkToFrom_close_eq box27135_15_gram17_run (by decide +kernel)

def box27135_15_gram15 : Tree 12 := .split 1 0xa094 4 6 (-57935903306274) box27135_15_gram16 box27135_15_gram17
private theorem box27135_15_gram15_checked : box27135_15_gram15.checkToFrom row27135Orientation.signs (fun _ => false) box27135_15_gram13_right = true :=
  Tree.checkToFrom_split_eq box27135_15_gram15_run box27135_15_gram15_left_eq box27135_15_gram15_right_eq box27135_15_gram16_checked box27135_15_gram17_checked

def box27135_15_gram13 : Tree 12 := .split 2 0xa064a694 0 9 (-121285514012448) box27135_15_gram14 box27135_15_gram15
private theorem box27135_15_gram13_checked : box27135_15_gram13.checkToFrom row27135Orientation.signs (fun _ => false) box27135_15_gram12_left = true :=
  Tree.checkToFrom_split_eq box27135_15_gram13_run box27135_15_gram13_left_eq box27135_15_gram13_right_eq box27135_15_gram14_checked box27135_15_gram15_checked

private def box27135_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_15_gram12_right.bind (run row27135Orientation.signs 27 0x90629231327073402130329691a470647062764292314231a140421032109364a064a6932160634061406310429661a4a69463946094))).map Grid.toRows)
private def box27135_15_gram18_run0 : Option (Grid 12) := box27135_15_gram18_run0Rows.map Grid.ofRows
private theorem box27135_15_gram18_run0_eq : (box27135_15_gram12_right.bind (run row27135Orientation.signs 27 0x90629231327073402130329691a470647062764292314231a140421032109364a064a6932160634061406310429661a4a69463946094)) = box27135_15_gram18_run0 := by decide +kernel

private theorem box27135_15_gram18_run : box27135_15_gram12_right.bind (run row27135Orientation.signs 27 0x90629231327073402130329691a470647062764292314231a140421032109364a064a6932160634061406310429661a4a69463946094) = box27135_15_gram18_run0 :=
  box27135_15_gram18_run0_eq

def box27135_15_gram18 : Tree 12 := .close 27 0x90629231327073402130329691a470647062764292314231a140421032109364a064a6932160634061406310429661a4a69463946094
private theorem box27135_15_gram18_checked : box27135_15_gram18.checkToFrom row27135Orientation.signs (fun _ => false) box27135_15_gram12_right = true :=
  Tree.checkToFrom_close_eq box27135_15_gram18_run (by decide +kernel)

def box27135_15_gram12 : Tree 12 := .split 2 0xa1939340 4 6 (-48582726188717) box27135_15_gram13 box27135_15_gram18
private theorem box27135_15_gram12_checked : box27135_15_gram12.checkToFrom row27135Orientation.signs (fun _ => false) box27135_15_gram10_right = true :=
  Tree.checkToFrom_split_eq box27135_15_gram12_run box27135_15_gram12_left_eq box27135_15_gram12_right_eq box27135_15_gram13_checked box27135_15_gram18_checked

def box27135_15_gram10 : Tree 12 := .split 2 0x61946094 0 9 (-133505990814648) box27135_15_gram11 box27135_15_gram12
private theorem box27135_15_gram10_checked : box27135_15_gram10.checkToFrom row27135Orientation.signs (fun _ => false) box27135_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box27135_15_gram10_run box27135_15_gram10_left_eq box27135_15_gram10_right_eq box27135_15_gram11_checked box27135_15_gram12_checked

def box27135_15_gram4 : Tree 12 := .split 1 0x6094 4 6 (-67289080423831) box27135_15_gram5 box27135_15_gram10
private theorem box27135_15_gram4_checked : box27135_15_gram4.checkToFrom row27135Orientation.signs (fun _ => false) box27135_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box27135_15_gram4_run box27135_15_gram4_left_eq box27135_15_gram4_right_eq box27135_15_gram5_checked box27135_15_gram10_checked

private def box27135_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_15_gram3_right.bind (run row27135Orientation.signs 2 0x50a4a094))).map Grid.toRows)
private def box27135_15_gram19_run0 : Option (Grid 12) := box27135_15_gram19_run0Rows.map Grid.ofRows
private theorem box27135_15_gram19_run0_eq : (box27135_15_gram3_right.bind (run row27135Orientation.signs 2 0x50a4a094)) = box27135_15_gram19_run0 := by decide +kernel

private theorem box27135_15_gram19_run : box27135_15_gram3_right.bind (run row27135Orientation.signs 2 0x50a4a094) = box27135_15_gram19_run0 :=
  box27135_15_gram19_run0_eq

private def box27135_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_15_gram19_run0 0 0 4 6 (-67289080423831) false).map Grid.toRows)
private def box27135_15_gram19_left : Option (Grid 12) := box27135_15_gram19_leftRows.map Grid.ofRows
private theorem box27135_15_gram19_left_eq : splitChild? row27135Orientation.signs box27135_15_gram19_run0 0 0 4 6 (-67289080423831) false = box27135_15_gram19_left := by decide +kernel

private def box27135_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_15_gram19_run0 0 0 4 6 (-67289080423831) true).map Grid.toRows)
private def box27135_15_gram19_right : Option (Grid 12) := box27135_15_gram19_rightRows.map Grid.ofRows
private theorem box27135_15_gram19_right_eq : splitChild? row27135Orientation.signs box27135_15_gram19_run0 0 0 4 6 (-67289080423831) true = box27135_15_gram19_right := by decide +kernel

private def box27135_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_15_gram19_left.bind (run row27135Orientation.signs 3 0x92a676a4a694))).map Grid.toRows)
private def box27135_15_gram20_run0 : Option (Grid 12) := box27135_15_gram20_run0Rows.map Grid.ofRows
private theorem box27135_15_gram20_run0_eq : (box27135_15_gram19_left.bind (run row27135Orientation.signs 3 0x92a676a4a694)) = box27135_15_gram20_run0 := by decide +kernel

private theorem box27135_15_gram20_run : box27135_15_gram19_left.bind (run row27135Orientation.signs 3 0x92a676a4a694) = box27135_15_gram20_run0 :=
  box27135_15_gram20_run0_eq

private def box27135_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_15_gram20_run0 0 0 0 9 (-84624083605848) false).map Grid.toRows)
private def box27135_15_gram20_left : Option (Grid 12) := box27135_15_gram20_leftRows.map Grid.ofRows
private theorem box27135_15_gram20_left_eq : splitChild? row27135Orientation.signs box27135_15_gram20_run0 0 0 0 9 (-84624083605848) false = box27135_15_gram20_left := by decide +kernel

private def box27135_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_15_gram20_run0 0 0 0 9 (-84624083605848) true).map Grid.toRows)
private def box27135_15_gram20_right : Option (Grid 12) := box27135_15_gram20_rightRows.map Grid.ofRows
private theorem box27135_15_gram20_right_eq : splitChild? row27135Orientation.signs box27135_15_gram20_run0 0 0 0 9 (-84624083605848) true = box27135_15_gram20_right := by decide +kernel

private def box27135_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_15_gram20_left.bind (run row27135Orientation.signs 8 0x639454a0934093105210a09450919140))).map Grid.toRows)
private def box27135_15_gram21_run0 : Option (Grid 12) := box27135_15_gram21_run0Rows.map Grid.ofRows
private theorem box27135_15_gram21_run0_eq : (box27135_15_gram20_left.bind (run row27135Orientation.signs 8 0x639454a0934093105210a09450919140)) = box27135_15_gram21_run0 := by decide +kernel

private theorem box27135_15_gram21_run : box27135_15_gram20_left.bind (run row27135Orientation.signs 8 0x639454a0934093105210a09450919140) = box27135_15_gram21_run0 :=
  box27135_15_gram21_run0_eq

private def box27135_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_15_gram21_run0 0 0 4 6 (-85995434658946) false).map Grid.toRows)
private def box27135_15_gram21_left : Option (Grid 12) := box27135_15_gram21_leftRows.map Grid.ofRows
private theorem box27135_15_gram21_left_eq : splitChild? row27135Orientation.signs box27135_15_gram21_run0 0 0 4 6 (-85995434658946) false = box27135_15_gram21_left := by decide +kernel

private def box27135_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_15_gram21_run0 0 0 4 6 (-85995434658946) true).map Grid.toRows)
private def box27135_15_gram21_right : Option (Grid 12) := box27135_15_gram21_rightRows.map Grid.ofRows
private theorem box27135_15_gram21_right_eq : splitChild? row27135Orientation.signs box27135_15_gram21_run0 0 0 4 6 (-85995434658946) true = box27135_15_gram21_right := by decide +kernel

private def box27135_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_15_gram21_left.bind (run row27135Orientation.signs 14 0x60a776a46094a07460747042742070a997a642a6429676a460a4a694))).map Grid.toRows)
private def box27135_15_gram22_run0 : Option (Grid 12) := box27135_15_gram22_run0Rows.map Grid.ofRows
private theorem box27135_15_gram22_run0_eq : (box27135_15_gram21_left.bind (run row27135Orientation.signs 14 0x60a776a46094a07460747042742070a997a642a6429676a460a4a694)) = box27135_15_gram22_run0 := by decide +kernel

private theorem box27135_15_gram22_run : box27135_15_gram21_left.bind (run row27135Orientation.signs 14 0x60a776a46094a07460747042742070a997a642a6429676a460a4a694) = box27135_15_gram22_run0 :=
  box27135_15_gram22_run0_eq

def box27135_15_gram22 : Tree 12 := .close 14 0x60a776a46094a07460747042742070a997a642a6429676a460a4a694
private theorem box27135_15_gram22_checked : box27135_15_gram22.checkToFrom row27135Orientation.signs (fun _ => false) box27135_15_gram21_left = true :=
  Tree.checkToFrom_close_eq box27135_15_gram22_run (by decide +kernel)

private def box27135_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_15_gram21_right.bind (run row27135Orientation.signs 12 0x906260424231325052b692a642a6429665a4a69460946043))).map Grid.toRows)
private def box27135_15_gram23_run0 : Option (Grid 12) := box27135_15_gram23_run0Rows.map Grid.ofRows
private theorem box27135_15_gram23_run0_eq : (box27135_15_gram21_right.bind (run row27135Orientation.signs 12 0x906260424231325052b692a642a6429665a4a69460946043)) = box27135_15_gram23_run0 := by decide +kernel

private theorem box27135_15_gram23_run : box27135_15_gram21_right.bind (run row27135Orientation.signs 12 0x906260424231325052b692a642a6429665a4a69460946043) = box27135_15_gram23_run0 :=
  box27135_15_gram23_run0_eq

def box27135_15_gram23 : Tree 12 := .close 12 0x906260424231325052b692a642a6429665a4a69460946043
private theorem box27135_15_gram23_checked : box27135_15_gram23.checkToFrom row27135Orientation.signs (fun _ => false) box27135_15_gram21_right = true :=
  Tree.checkToFrom_close_eq box27135_15_gram23_run (by decide +kernel)

def box27135_15_gram21 : Tree 12 := .split 8 0x639454a0934093105210a09450919140 4 6 (-85995434658946) box27135_15_gram22 box27135_15_gram23
private theorem box27135_15_gram21_checked : box27135_15_gram21.checkToFrom row27135Orientation.signs (fun _ => false) box27135_15_gram20_left = true :=
  Tree.checkToFrom_split_eq box27135_15_gram21_run box27135_15_gram21_left_eq box27135_15_gram21_right_eq box27135_15_gram22_checked box27135_15_gram23_checked

private def box27135_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_15_gram20_right.bind (run row27135Orientation.signs 19 0xa672a23121607640a1406140213032a66094706461436043634060a4a3946394a09493409310))).map Grid.toRows)
private def box27135_15_gram24_run0 : Option (Grid 12) := box27135_15_gram24_run0Rows.map Grid.ofRows
private theorem box27135_15_gram24_run0_eq : (box27135_15_gram20_right.bind (run row27135Orientation.signs 19 0xa672a23121607640a1406140213032a66094706461436043634060a4a3946394a09493409310)) = box27135_15_gram24_run0 := by decide +kernel

private theorem box27135_15_gram24_run : box27135_15_gram20_right.bind (run row27135Orientation.signs 19 0xa672a23121607640a1406140213032a66094706461436043634060a4a3946394a09493409310) = box27135_15_gram24_run0 :=
  box27135_15_gram24_run0_eq

def box27135_15_gram24 : Tree 12 := .close 19 0xa672a23121607640a1406140213032a66094706461436043634060a4a3946394a09493409310
private theorem box27135_15_gram24_checked : box27135_15_gram24.checkToFrom row27135Orientation.signs (fun _ => false) box27135_15_gram20_right = true :=
  Tree.checkToFrom_close_eq box27135_15_gram24_run (by decide +kernel)

def box27135_15_gram20 : Tree 12 := .split 3 0x92a676a4a694 0 9 (-84624083605848) box27135_15_gram21 box27135_15_gram24
private theorem box27135_15_gram20_checked : box27135_15_gram20.checkToFrom row27135Orientation.signs (fun _ => false) box27135_15_gram19_left = true :=
  Tree.checkToFrom_split_eq box27135_15_gram20_run box27135_15_gram20_left_eq box27135_15_gram20_right_eq box27135_15_gram21_checked box27135_15_gram24_checked

private theorem box27135_15_gram25_run : box27135_15_gram19_right.bind (run row27135Orientation.signs 0 0x0) = box27135_15_gram19_right :=
  run_from_zero row27135Orientation.signs 0 box27135_15_gram19_right

private def box27135_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_15_gram19_right 0 0 0 9 (-84624083605848) false).map Grid.toRows)
private def box27135_15_gram25_left : Option (Grid 12) := box27135_15_gram25_leftRows.map Grid.ofRows
private theorem box27135_15_gram25_left_eq : splitChild? row27135Orientation.signs box27135_15_gram19_right 0 0 0 9 (-84624083605848) false = box27135_15_gram25_left := by decide +kernel

private def box27135_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_15_gram19_right 0 0 0 9 (-84624083605848) true).map Grid.toRows)
private def box27135_15_gram25_right : Option (Grid 12) := box27135_15_gram25_rightRows.map Grid.ofRows
private theorem box27135_15_gram25_right_eq : splitChild? row27135Orientation.signs box27135_15_gram19_right 0 0 0 9 (-84624083605848) true = box27135_15_gram25_right := by decide +kernel

private def box27135_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_15_gram25_left.bind (run row27135Orientation.signs 5 0x93409310609450919140))).map Grid.toRows)
private def box27135_15_gram26_run0 : Option (Grid 12) := box27135_15_gram26_run0Rows.map Grid.ofRows
private theorem box27135_15_gram26_run0_eq : (box27135_15_gram25_left.bind (run row27135Orientation.signs 5 0x93409310609450919140)) = box27135_15_gram26_run0 := by decide +kernel

private theorem box27135_15_gram26_run : box27135_15_gram25_left.bind (run row27135Orientation.signs 5 0x93409310609450919140) = box27135_15_gram26_run0 :=
  box27135_15_gram26_run0_eq

private def box27135_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_15_gram26_run0 0 0 4 6 (-48582726188717) false).map Grid.toRows)
private def box27135_15_gram26_left : Option (Grid 12) := box27135_15_gram26_leftRows.map Grid.ofRows
private theorem box27135_15_gram26_left_eq : splitChild? row27135Orientation.signs box27135_15_gram26_run0 0 0 4 6 (-48582726188717) false = box27135_15_gram26_left := by decide +kernel

private def box27135_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_15_gram26_run0 0 0 4 6 (-48582726188717) true).map Grid.toRows)
private def box27135_15_gram26_right : Option (Grid 12) := box27135_15_gram26_rightRows.map Grid.ofRows
private theorem box27135_15_gram26_right_eq : splitChild? row27135Orientation.signs box27135_15_gram26_run0 0 0 4 6 (-48582726188717) true = box27135_15_gram26_right := by decide +kernel

private def box27135_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_15_gram26_left.bind (run row27135Orientation.signs 9 0x21303250521052b665a3a36492a6a6946394))).map Grid.toRows)
private def box27135_15_gram27_run0 : Option (Grid 12) := box27135_15_gram27_run0Rows.map Grid.ofRows
private theorem box27135_15_gram27_run0_eq : (box27135_15_gram26_left.bind (run row27135Orientation.signs 9 0x21303250521052b665a3a36492a6a6946394)) = box27135_15_gram27_run0 := by decide +kernel

private theorem box27135_15_gram27_run : box27135_15_gram26_left.bind (run row27135Orientation.signs 9 0x21303250521052b665a3a36492a6a6946394) = box27135_15_gram27_run0 :=
  box27135_15_gram27_run0_eq

private def box27135_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_15_gram27_run0 0 0 0 9 (-96844560408048) false).map Grid.toRows)
private def box27135_15_gram27_left : Option (Grid 12) := box27135_15_gram27_leftRows.map Grid.ofRows
private theorem box27135_15_gram27_left_eq : splitChild? row27135Orientation.signs box27135_15_gram27_run0 0 0 0 9 (-96844560408048) false = box27135_15_gram27_left := by decide +kernel

private def box27135_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_15_gram27_run0 0 0 0 9 (-96844560408048) true).map Grid.toRows)
private def box27135_15_gram27_right : Option (Grid 12) := box27135_15_gram27_rightRows.map Grid.ofRows
private theorem box27135_15_gram27_right_eq : splitChild? row27135Orientation.signs box27135_15_gram27_run0 0 0 0 9 (-96844560408048) true = box27135_15_gram27_right := by decide +kernel

private def box27135_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_15_gram27_left.bind (run row27135Orientation.signs 12 0x604242314290925032505210429660945391509193409140))).map Grid.toRows)
private def box27135_15_gram28_run0 : Option (Grid 12) := box27135_15_gram28_run0Rows.map Grid.ofRows
private theorem box27135_15_gram28_run0_eq : (box27135_15_gram27_left.bind (run row27135Orientation.signs 12 0x604242314290925032505210429660945391509193409140)) = box27135_15_gram28_run0 := by decide +kernel

private theorem box27135_15_gram28_run : box27135_15_gram27_left.bind (run row27135Orientation.signs 12 0x604242314290925032505210429660945391509193409140) = box27135_15_gram28_run0 :=
  box27135_15_gram28_run0_eq

def box27135_15_gram28 : Tree 12 := .close 12 0x604242314290925032505210429660945391509193409140
private theorem box27135_15_gram28_checked : box27135_15_gram28.checkToFrom row27135Orientation.signs (fun _ => false) box27135_15_gram27_left = true :=
  Tree.checkToFrom_close_eq box27135_15_gram28_run (by decide +kernel)

private def box27135_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_15_gram27_right.bind (run row27135Orientation.signs 19 0x9062604242314290925032502130521060a952b64296a09465a3539150919250325091405210))).map Grid.toRows)
private def box27135_15_gram29_run0 : Option (Grid 12) := box27135_15_gram29_run0Rows.map Grid.ofRows
private theorem box27135_15_gram29_run0_eq : (box27135_15_gram27_right.bind (run row27135Orientation.signs 19 0x9062604242314290925032502130521060a952b64296a09465a3539150919250325091405210)) = box27135_15_gram29_run0 := by decide +kernel

private theorem box27135_15_gram29_run : box27135_15_gram27_right.bind (run row27135Orientation.signs 19 0x9062604242314290925032502130521060a952b64296a09465a3539150919250325091405210) = box27135_15_gram29_run0 :=
  box27135_15_gram29_run0_eq

def box27135_15_gram29 : Tree 12 := .close 19 0x9062604242314290925032502130521060a952b64296a09465a3539150919250325091405210
private theorem box27135_15_gram29_checked : box27135_15_gram29.checkToFrom row27135Orientation.signs (fun _ => false) box27135_15_gram27_right = true :=
  Tree.checkToFrom_close_eq box27135_15_gram29_run (by decide +kernel)

def box27135_15_gram27 : Tree 12 := .split 9 0x21303250521052b665a3a36492a6a6946394 0 9 (-96844560408048) box27135_15_gram28 box27135_15_gram29
private theorem box27135_15_gram27_checked : box27135_15_gram27.checkToFrom row27135Orientation.signs (fun _ => false) box27135_15_gram26_left = true :=
  Tree.checkToFrom_split_eq box27135_15_gram27_run box27135_15_gram27_left_eq box27135_15_gram27_right_eq box27135_15_gram28_checked box27135_15_gram29_checked

private theorem box27135_15_gram30_run : box27135_15_gram26_right.bind (run row27135Orientation.signs 0 0x0) = box27135_15_gram26_right :=
  run_from_zero row27135Orientation.signs 0 box27135_15_gram26_right

private def box27135_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_15_gram26_right 0 0 0 9 (-96844560408048) false).map Grid.toRows)
private def box27135_15_gram30_left : Option (Grid 12) := box27135_15_gram30_leftRows.map Grid.ofRows
private theorem box27135_15_gram30_left_eq : splitChild? row27135Orientation.signs box27135_15_gram26_right 0 0 0 9 (-96844560408048) false = box27135_15_gram30_left := by decide +kernel

private def box27135_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_15_gram26_right 0 0 0 9 (-96844560408048) true).map Grid.toRows)
private def box27135_15_gram30_right : Option (Grid 12) := box27135_15_gram30_rightRows.map Grid.ofRows
private theorem box27135_15_gram30_right_eq : splitChild? row27135Orientation.signs box27135_15_gram26_right 0 0 0 9 (-96844560408048) true = box27135_15_gram30_right := by decide +kernel

private def box27135_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_15_gram30_left.bind (run row27135Orientation.signs 15 0x95a3543154a052105391509195a3539195a3a394a0946094539193409140))).map Grid.toRows)
private def box27135_15_gram31_run0 : Option (Grid 12) := box27135_15_gram31_run0Rows.map Grid.ofRows
private theorem box27135_15_gram31_run0_eq : (box27135_15_gram30_left.bind (run row27135Orientation.signs 15 0x95a3543154a052105391509195a3539195a3a394a0946094539193409140)) = box27135_15_gram31_run0 := by decide +kernel

private theorem box27135_15_gram31_run : box27135_15_gram30_left.bind (run row27135Orientation.signs 15 0x95a3543154a052105391509195a3539195a3a394a0946094539193409140) = box27135_15_gram31_run0 :=
  box27135_15_gram31_run0_eq

private def box27135_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_15_gram31_run0 0 0 4 6 (-39229549071160) false).map Grid.toRows)
private def box27135_15_gram31_left : Option (Grid 12) := box27135_15_gram31_leftRows.map Grid.ofRows
private theorem box27135_15_gram31_left_eq : splitChild? row27135Orientation.signs box27135_15_gram31_run0 0 0 4 6 (-39229549071160) false = box27135_15_gram31_left := by decide +kernel

private def box27135_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_15_gram31_run0 0 0 4 6 (-39229549071160) true).map Grid.toRows)
private def box27135_15_gram31_right : Option (Grid 12) := box27135_15_gram31_rightRows.map Grid.ofRows
private theorem box27135_15_gram31_right_eq : splitChild? row27135Orientation.signs box27135_15_gram31_run0 0 0 4 6 (-39229549071160) true = box27135_15_gram31_right := by decide +kernel

private def box27135_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_15_gram31_left.bind (run row27135Orientation.signs 6 0x9062925052b665a4a6946094))).map Grid.toRows)
private def box27135_15_gram32_run0 : Option (Grid 12) := box27135_15_gram32_run0Rows.map Grid.ofRows
private theorem box27135_15_gram32_run0_eq : (box27135_15_gram31_left.bind (run row27135Orientation.signs 6 0x9062925052b665a4a6946094)) = box27135_15_gram32_run0 := by decide +kernel

private theorem box27135_15_gram32_run : box27135_15_gram31_left.bind (run row27135Orientation.signs 6 0x9062925052b665a4a6946094) = box27135_15_gram32_run0 :=
  box27135_15_gram32_run0_eq

def box27135_15_gram32 : Tree 12 := .close 6 0x9062925052b665a4a6946094
private theorem box27135_15_gram32_checked : box27135_15_gram32.checkToFrom row27135Orientation.signs (fun _ => false) box27135_15_gram31_left = true :=
  Tree.checkToFrom_close_eq box27135_15_gram32_run (by decide +kernel)

private def box27135_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_15_gram31_right.bind (run row27135Orientation.signs 15 0x20a7706470627642423142a0a2602160325052b64296a694619460946540))).map Grid.toRows)
private def box27135_15_gram33_run0 : Option (Grid 12) := box27135_15_gram33_run0Rows.map Grid.ofRows
private theorem box27135_15_gram33_run0_eq : (box27135_15_gram31_right.bind (run row27135Orientation.signs 15 0x20a7706470627642423142a0a2602160325052b64296a694619460946540)) = box27135_15_gram33_run0 := by decide +kernel

private theorem box27135_15_gram33_run : box27135_15_gram31_right.bind (run row27135Orientation.signs 15 0x20a7706470627642423142a0a2602160325052b64296a694619460946540) = box27135_15_gram33_run0 :=
  box27135_15_gram33_run0_eq

def box27135_15_gram33 : Tree 12 := .close 15 0x20a7706470627642423142a0a2602160325052b64296a694619460946540
private theorem box27135_15_gram33_checked : box27135_15_gram33.checkToFrom row27135Orientation.signs (fun _ => false) box27135_15_gram31_right = true :=
  Tree.checkToFrom_close_eq box27135_15_gram33_run (by decide +kernel)

def box27135_15_gram31 : Tree 12 := .split 15 0x95a3543154a052105391509195a3539195a3a394a0946094539193409140 4 6 (-39229549071160) box27135_15_gram32 box27135_15_gram33
private theorem box27135_15_gram31_checked : box27135_15_gram31.checkToFrom row27135Orientation.signs (fun _ => false) box27135_15_gram30_left = true :=
  Tree.checkToFrom_split_eq box27135_15_gram31_run box27135_15_gram31_left_eq box27135_15_gram31_right_eq box27135_15_gram32_checked box27135_15_gram33_checked

private def box27135_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_15_gram30_right.bind (run row27135Orientation.signs 9 0x521054a070a4a394a0945391509193409140))).map Grid.toRows)
private def box27135_15_gram34_run0 : Option (Grid 12) := box27135_15_gram34_run0Rows.map Grid.ofRows
private theorem box27135_15_gram34_run0_eq : (box27135_15_gram30_right.bind (run row27135Orientation.signs 9 0x521054a070a4a394a0945391509193409140)) = box27135_15_gram34_run0 := by decide +kernel

private theorem box27135_15_gram34_run : box27135_15_gram30_right.bind (run row27135Orientation.signs 9 0x521054a070a4a394a0945391509193409140) = box27135_15_gram34_run0 :=
  box27135_15_gram34_run0_eq

private def box27135_15_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_15_gram34_run0 0 0 4 6 (-39229549071160) false).map Grid.toRows)
private def box27135_15_gram34_left : Option (Grid 12) := box27135_15_gram34_leftRows.map Grid.ofRows
private theorem box27135_15_gram34_left_eq : splitChild? row27135Orientation.signs box27135_15_gram34_run0 0 0 4 6 (-39229549071160) false = box27135_15_gram34_left := by decide +kernel

private def box27135_15_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_15_gram34_run0 0 0 4 6 (-39229549071160) true).map Grid.toRows)
private def box27135_15_gram34_right : Option (Grid 12) := box27135_15_gram34_rightRows.map Grid.ofRows
private theorem box27135_15_gram34_right_eq : splitChild? row27135Orientation.signs box27135_15_gram34_run0 0 0 4 6 (-39229549071160) true = box27135_15_gram34_right := by decide +kernel

private def box27135_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_15_gram34_left.bind (run row27135Orientation.signs 6 0x9062925052b665a4a6946094))).map Grid.toRows)
private def box27135_15_gram35_run0 : Option (Grid 12) := box27135_15_gram35_run0Rows.map Grid.ofRows
private theorem box27135_15_gram35_run0_eq : (box27135_15_gram34_left.bind (run row27135Orientation.signs 6 0x9062925052b665a4a6946094)) = box27135_15_gram35_run0 := by decide +kernel

private theorem box27135_15_gram35_run : box27135_15_gram34_left.bind (run row27135Orientation.signs 6 0x9062925052b665a4a6946094) = box27135_15_gram35_run0 :=
  box27135_15_gram35_run0_eq

def box27135_15_gram35 : Tree 12 := .close 6 0x9062925052b665a4a6946094
private theorem box27135_15_gram35_checked : box27135_15_gram35.checkToFrom row27135Orientation.signs (fun _ => false) box27135_15_gram34_left = true :=
  Tree.checkToFrom_close_eq box27135_15_gram35_run (by decide +kernel)

private def box27135_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_15_gram34_right.bind (run row27135Orientation.signs 15 0x20a77064a26332507640762052b665a3706263407620a694639460947064))).map Grid.toRows)
private def box27135_15_gram36_run0 : Option (Grid 12) := box27135_15_gram36_run0Rows.map Grid.ofRows
private theorem box27135_15_gram36_run0_eq : (box27135_15_gram34_right.bind (run row27135Orientation.signs 15 0x20a77064a26332507640762052b665a3706263407620a694639460947064)) = box27135_15_gram36_run0 := by decide +kernel

private theorem box27135_15_gram36_run : box27135_15_gram34_right.bind (run row27135Orientation.signs 15 0x20a77064a26332507640762052b665a3706263407620a694639460947064) = box27135_15_gram36_run0 :=
  box27135_15_gram36_run0_eq

def box27135_15_gram36 : Tree 12 := .close 15 0x20a77064a26332507640762052b665a3706263407620a694639460947064
private theorem box27135_15_gram36_checked : box27135_15_gram36.checkToFrom row27135Orientation.signs (fun _ => false) box27135_15_gram34_right = true :=
  Tree.checkToFrom_close_eq box27135_15_gram36_run (by decide +kernel)

def box27135_15_gram34 : Tree 12 := .split 9 0x521054a070a4a394a0945391509193409140 4 6 (-39229549071160) box27135_15_gram35 box27135_15_gram36
private theorem box27135_15_gram34_checked : box27135_15_gram34.checkToFrom row27135Orientation.signs (fun _ => false) box27135_15_gram30_right = true :=
  Tree.checkToFrom_split_eq box27135_15_gram34_run box27135_15_gram34_left_eq box27135_15_gram34_right_eq box27135_15_gram35_checked box27135_15_gram36_checked

def box27135_15_gram30 : Tree 12 := .split 0 0x0 0 9 (-96844560408048) box27135_15_gram31 box27135_15_gram34
private theorem box27135_15_gram30_checked : box27135_15_gram30.checkToFrom row27135Orientation.signs (fun _ => false) box27135_15_gram26_right = true :=
  Tree.checkToFrom_split_eq box27135_15_gram30_run box27135_15_gram30_left_eq box27135_15_gram30_right_eq box27135_15_gram31_checked box27135_15_gram34_checked

def box27135_15_gram26 : Tree 12 := .split 5 0x93409310609450919140 4 6 (-48582726188717) box27135_15_gram27 box27135_15_gram30
private theorem box27135_15_gram26_checked : box27135_15_gram26.checkToFrom row27135Orientation.signs (fun _ => false) box27135_15_gram25_left = true :=
  Tree.checkToFrom_split_eq box27135_15_gram26_run box27135_15_gram26_left_eq box27135_15_gram26_right_eq box27135_15_gram27_checked box27135_15_gram30_checked

private def box27135_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_15_gram25_right.bind (run row27135Orientation.signs 4 0x5210504154a0a094))).map Grid.toRows)
private def box27135_15_gram37_run0 : Option (Grid 12) := box27135_15_gram37_run0Rows.map Grid.ofRows
private theorem box27135_15_gram37_run0_eq : (box27135_15_gram25_right.bind (run row27135Orientation.signs 4 0x5210504154a0a094)) = box27135_15_gram37_run0 := by decide +kernel

private theorem box27135_15_gram37_run : box27135_15_gram25_right.bind (run row27135Orientation.signs 4 0x5210504154a0a094) = box27135_15_gram37_run0 :=
  box27135_15_gram37_run0_eq

private def box27135_15_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_15_gram37_run0 0 0 4 6 (-48582726188717) false).map Grid.toRows)
private def box27135_15_gram37_left : Option (Grid 12) := box27135_15_gram37_leftRows.map Grid.ofRows
private theorem box27135_15_gram37_left_eq : splitChild? row27135Orientation.signs box27135_15_gram37_run0 0 0 4 6 (-48582726188717) false = box27135_15_gram37_left := by decide +kernel

private def box27135_15_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_15_gram37_run0 0 0 4 6 (-48582726188717) true).map Grid.toRows)
private def box27135_15_gram37_right : Option (Grid 12) := box27135_15_gram37_rightRows.map Grid.ofRows
private theorem box27135_15_gram37_right_eq : splitChild? row27135Orientation.signs box27135_15_gram37_run0 0 0 4 6 (-48582726188717) true = box27135_15_gram37_right := by decide +kernel

private def box27135_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_15_gram37_left.bind (run row27135Orientation.signs 12 0x6074764260424231423042969250325060a952b665a4a694))).map Grid.toRows)
private def box27135_15_gram38_run0 : Option (Grid 12) := box27135_15_gram38_run0Rows.map Grid.ofRows
private theorem box27135_15_gram38_run0_eq : (box27135_15_gram37_left.bind (run row27135Orientation.signs 12 0x6074764260424231423042969250325060a952b665a4a694)) = box27135_15_gram38_run0 := by decide +kernel

private theorem box27135_15_gram38_run : box27135_15_gram37_left.bind (run row27135Orientation.signs 12 0x6074764260424231423042969250325060a952b665a4a694) = box27135_15_gram38_run0 :=
  box27135_15_gram38_run0_eq

def box27135_15_gram38 : Tree 12 := .close 12 0x6074764260424231423042969250325060a952b665a4a694
private theorem box27135_15_gram38_checked : box27135_15_gram38.checkToFrom row27135Orientation.signs (fun _ => false) box27135_15_gram37_left = true :=
  Tree.checkToFrom_close_eq box27135_15_gram38_run (by decide +kernel)

private def box27135_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_15_gram37_right.bind (run row27135Orientation.signs 2 0xa6946094))).map Grid.toRows)
private def box27135_15_gram39_run0 : Option (Grid 12) := box27135_15_gram39_run0Rows.map Grid.ofRows
private theorem box27135_15_gram39_run0_eq : (box27135_15_gram37_right.bind (run row27135Orientation.signs 2 0xa6946094)) = box27135_15_gram39_run0 := by decide +kernel

private theorem box27135_15_gram39_run : box27135_15_gram37_right.bind (run row27135Orientation.signs 2 0xa6946094) = box27135_15_gram39_run0 :=
  box27135_15_gram39_run0_eq

private def box27135_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_15_gram39_run0 0 0 0 9 (-72403606803648) false).map Grid.toRows)
private def box27135_15_gram39_left : Option (Grid 12) := box27135_15_gram39_leftRows.map Grid.ofRows
private theorem box27135_15_gram39_left_eq : splitChild? row27135Orientation.signs box27135_15_gram39_run0 0 0 0 9 (-72403606803648) false = box27135_15_gram39_left := by decide +kernel

private def box27135_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_15_gram39_run0 0 0 0 9 (-72403606803648) true).map Grid.toRows)
private def box27135_15_gram39_right : Option (Grid 12) := box27135_15_gram39_rightRows.map Grid.ofRows
private theorem box27135_15_gram39_right_eq : splitChild? row27135Orientation.signs box27135_15_gram39_run0 0 0 0 9 (-72403606803648) true = box27135_15_gram39_right := by decide +kernel

private def box27135_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_15_gram39_left.bind (run row27135Orientation.signs 12 0x5210509195a3534154a070a4a394a0946094934091409310))).map Grid.toRows)
private def box27135_15_gram40_run0 : Option (Grid 12) := box27135_15_gram40_run0Rows.map Grid.ofRows
private theorem box27135_15_gram40_run0_eq : (box27135_15_gram39_left.bind (run row27135Orientation.signs 12 0x5210509195a3534154a070a4a394a0946094934091409310)) = box27135_15_gram40_run0 := by decide +kernel

private theorem box27135_15_gram40_run : box27135_15_gram39_left.bind (run row27135Orientation.signs 12 0x5210509195a3534154a070a4a394a0946094934091409310) = box27135_15_gram40_run0 :=
  box27135_15_gram40_run0_eq

private def box27135_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_15_gram40_run0 0 0 4 6 (-39229549071160) false).map Grid.toRows)
private def box27135_15_gram40_left : Option (Grid 12) := box27135_15_gram40_leftRows.map Grid.ofRows
private theorem box27135_15_gram40_left_eq : splitChild? row27135Orientation.signs box27135_15_gram40_run0 0 0 4 6 (-39229549071160) false = box27135_15_gram40_left := by decide +kernel

private def box27135_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_15_gram40_run0 0 0 4 6 (-39229549071160) true).map Grid.toRows)
private def box27135_15_gram40_right : Option (Grid 12) := box27135_15_gram40_rightRows.map Grid.ofRows
private theorem box27135_15_gram40_right_eq : splitChild? row27135Orientation.signs box27135_15_gram40_run0 0 0 4 6 (-39229549071160) true = box27135_15_gram40_right := by decide +kernel

private def box27135_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_15_gram40_left.bind (run row27135Orientation.signs 18 0xa076a094609460747064604390627642423142909250325060a952b6429665a4a6946394))).map Grid.toRows)
private def box27135_15_gram41_run0 : Option (Grid 12) := box27135_15_gram41_run0Rows.map Grid.ofRows
private theorem box27135_15_gram41_run0_eq : (box27135_15_gram40_left.bind (run row27135Orientation.signs 18 0xa076a094609460747064604390627642423142909250325060a952b6429665a4a6946394)) = box27135_15_gram41_run0 := by decide +kernel

private theorem box27135_15_gram41_run : box27135_15_gram40_left.bind (run row27135Orientation.signs 18 0xa076a094609460747064604390627642423142909250325060a952b6429665a4a6946394) = box27135_15_gram41_run0 :=
  box27135_15_gram41_run0_eq

def box27135_15_gram41 : Tree 12 := .close 18 0xa076a094609460747064604390627642423142909250325060a952b6429665a4a6946394
private theorem box27135_15_gram41_checked : box27135_15_gram41.checkToFrom row27135Orientation.signs (fun _ => false) box27135_15_gram40_left = true :=
  Tree.checkToFrom_close_eq box27135_15_gram41_run (by decide +kernel)

private def box27135_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_15_gram40_right.bind (run row27135Orientation.signs 10 0x90a4a072a2637062325052b665a4a69463946094))).map Grid.toRows)
private def box27135_15_gram42_run0 : Option (Grid 12) := box27135_15_gram42_run0Rows.map Grid.ofRows
private theorem box27135_15_gram42_run0_eq : (box27135_15_gram40_right.bind (run row27135Orientation.signs 10 0x90a4a072a2637062325052b665a4a69463946094)) = box27135_15_gram42_run0 := by decide +kernel

private theorem box27135_15_gram42_run : box27135_15_gram40_right.bind (run row27135Orientation.signs 10 0x90a4a072a2637062325052b665a4a69463946094) = box27135_15_gram42_run0 :=
  box27135_15_gram42_run0_eq

def box27135_15_gram42 : Tree 12 := .close 10 0x90a4a072a2637062325052b665a4a69463946094
private theorem box27135_15_gram42_checked : box27135_15_gram42.checkToFrom row27135Orientation.signs (fun _ => false) box27135_15_gram40_right = true :=
  Tree.checkToFrom_close_eq box27135_15_gram42_run (by decide +kernel)

def box27135_15_gram40 : Tree 12 := .split 12 0x5210509195a3534154a070a4a394a0946094934091409310 4 6 (-39229549071160) box27135_15_gram41 box27135_15_gram42
private theorem box27135_15_gram40_checked : box27135_15_gram40.checkToFrom row27135Orientation.signs (fun _ => false) box27135_15_gram39_left = true :=
  Tree.checkToFrom_split_eq box27135_15_gram40_run box27135_15_gram40_left_eq box27135_15_gram40_right_eq box27135_15_gram41_checked box27135_15_gram42_checked

private def box27135_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_15_gram39_right.bind (run row27135Orientation.signs 13 0x92533250521052b6a19565a45341504154a0a14070a4a0949340))).map Grid.toRows)
private def box27135_15_gram43_run0 : Option (Grid 12) := box27135_15_gram43_run0Rows.map Grid.ofRows
private theorem box27135_15_gram43_run0_eq : (box27135_15_gram39_right.bind (run row27135Orientation.signs 13 0x92533250521052b6a19565a45341504154a0a14070a4a0949340)) = box27135_15_gram43_run0 := by decide +kernel

private theorem box27135_15_gram43_run : box27135_15_gram39_right.bind (run row27135Orientation.signs 13 0x92533250521052b6a19565a45341504154a0a14070a4a0949340) = box27135_15_gram43_run0 :=
  box27135_15_gram43_run0_eq

private def box27135_15_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_15_gram43_run0 0 0 4 6 (-39229549071160) false).map Grid.toRows)
private def box27135_15_gram43_left : Option (Grid 12) := box27135_15_gram43_leftRows.map Grid.ofRows
private theorem box27135_15_gram43_left_eq : splitChild? row27135Orientation.signs box27135_15_gram43_run0 0 0 4 6 (-39229549071160) false = box27135_15_gram43_left := by decide +kernel

private def box27135_15_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_15_gram43_run0 0 0 4 6 (-39229549071160) true).map Grid.toRows)
private def box27135_15_gram43_right : Option (Grid 12) := box27135_15_gram43_rightRows.map Grid.ofRows
private theorem box27135_15_gram43_right_eq : splitChild? row27135Orientation.signs box27135_15_gram43_run0 0 0 4 6 (-39229549071160) true = box27135_15_gram43_right := by decide +kernel

private def box27135_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_15_gram43_left.bind (run row27135Orientation.signs 12 0x9062604242319250325060a952b642a6429665a4a694a231))).map Grid.toRows)
private def box27135_15_gram44_run0 : Option (Grid 12) := box27135_15_gram44_run0Rows.map Grid.ofRows
private theorem box27135_15_gram44_run0_eq : (box27135_15_gram43_left.bind (run row27135Orientation.signs 12 0x9062604242319250325060a952b642a6429665a4a694a231)) = box27135_15_gram44_run0 := by decide +kernel

private theorem box27135_15_gram44_run : box27135_15_gram43_left.bind (run row27135Orientation.signs 12 0x9062604242319250325060a952b642a6429665a4a694a231) = box27135_15_gram44_run0 :=
  box27135_15_gram44_run0_eq

def box27135_15_gram44 : Tree 12 := .close 12 0x9062604242319250325060a952b642a6429665a4a694a231
private theorem box27135_15_gram44_checked : box27135_15_gram44.checkToFrom row27135Orientation.signs (fun _ => false) box27135_15_gram43_left = true :=
  Tree.checkToFrom_close_eq box27135_15_gram44_run (by decide +kernel)

private def box27135_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_15_gram43_right.bind (run row27135Orientation.signs 9 0x90a4a072a2313250521052b665a4a6942130))).map Grid.toRows)
private def box27135_15_gram45_run0 : Option (Grid 12) := box27135_15_gram45_run0Rows.map Grid.ofRows
private theorem box27135_15_gram45_run0_eq : (box27135_15_gram43_right.bind (run row27135Orientation.signs 9 0x90a4a072a2313250521052b665a4a6942130)) = box27135_15_gram45_run0 := by decide +kernel

private theorem box27135_15_gram45_run : box27135_15_gram43_right.bind (run row27135Orientation.signs 9 0x90a4a072a2313250521052b665a4a6942130) = box27135_15_gram45_run0 :=
  box27135_15_gram45_run0_eq

def box27135_15_gram45 : Tree 12 := .close 9 0x90a4a072a2313250521052b665a4a6942130
private theorem box27135_15_gram45_checked : box27135_15_gram45.checkToFrom row27135Orientation.signs (fun _ => false) box27135_15_gram43_right = true :=
  Tree.checkToFrom_close_eq box27135_15_gram45_run (by decide +kernel)

def box27135_15_gram43 : Tree 12 := .split 13 0x92533250521052b6a19565a45341504154a0a14070a4a0949340 4 6 (-39229549071160) box27135_15_gram44 box27135_15_gram45
private theorem box27135_15_gram43_checked : box27135_15_gram43.checkToFrom row27135Orientation.signs (fun _ => false) box27135_15_gram39_right = true :=
  Tree.checkToFrom_split_eq box27135_15_gram43_run box27135_15_gram43_left_eq box27135_15_gram43_right_eq box27135_15_gram44_checked box27135_15_gram45_checked

def box27135_15_gram39 : Tree 12 := .split 2 0xa6946094 0 9 (-72403606803648) box27135_15_gram40 box27135_15_gram43
private theorem box27135_15_gram39_checked : box27135_15_gram39.checkToFrom row27135Orientation.signs (fun _ => false) box27135_15_gram37_right = true :=
  Tree.checkToFrom_split_eq box27135_15_gram39_run box27135_15_gram39_left_eq box27135_15_gram39_right_eq box27135_15_gram40_checked box27135_15_gram43_checked

def box27135_15_gram37 : Tree 12 := .split 4 0x5210504154a0a094 4 6 (-48582726188717) box27135_15_gram38 box27135_15_gram39
private theorem box27135_15_gram37_checked : box27135_15_gram37.checkToFrom row27135Orientation.signs (fun _ => false) box27135_15_gram25_right = true :=
  Tree.checkToFrom_split_eq box27135_15_gram37_run box27135_15_gram37_left_eq box27135_15_gram37_right_eq box27135_15_gram38_checked box27135_15_gram39_checked

def box27135_15_gram25 : Tree 12 := .split 0 0x0 0 9 (-84624083605848) box27135_15_gram26 box27135_15_gram37
private theorem box27135_15_gram25_checked : box27135_15_gram25.checkToFrom row27135Orientation.signs (fun _ => false) box27135_15_gram19_right = true :=
  Tree.checkToFrom_split_eq box27135_15_gram25_run box27135_15_gram25_left_eq box27135_15_gram25_right_eq box27135_15_gram26_checked box27135_15_gram37_checked

def box27135_15_gram19 : Tree 12 := .split 2 0x50a4a094 4 6 (-67289080423831) box27135_15_gram20 box27135_15_gram25
private theorem box27135_15_gram19_checked : box27135_15_gram19.checkToFrom row27135Orientation.signs (fun _ => false) box27135_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box27135_15_gram19_run box27135_15_gram19_left_eq box27135_15_gram19_right_eq box27135_15_gram20_checked box27135_15_gram25_checked

def box27135_15_gram3 : Tree 12 := .split 0 0x0 0 9 (-109065037210248) box27135_15_gram4 box27135_15_gram19
private theorem box27135_15_gram3_checked : box27135_15_gram3.checkToFrom row27135Orientation.signs (fun _ => false) box27135_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box27135_15_gram3_run box27135_15_gram3_left_eq box27135_15_gram3_right_eq box27135_15_gram4_checked box27135_15_gram19_checked

def box27135_15_gram1 : Tree 12 := .split 0 0x0 4 6 (-104701788894060) box27135_15_gram2 box27135_15_gram3
private theorem box27135_15_gram1_checked : box27135_15_gram1.checkToFrom row27135Orientation.signs (fun _ => false) box27135_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box27135_15_gram1_run box27135_15_gram1_left_eq box27135_15_gram1_right_eq box27135_15_gram2_checked box27135_15_gram3_checked

private def box27135_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_15_gram0_right.bind (run row27135Orientation.signs 32 0x90a5a394a094a0535341504195a054909540934090a5a094a0535341504195a05490954090a5a094504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094a05390a5a094534150415490935090a5a0945091))).map Grid.toRows)
private def box27135_15_gram46_run0 : Option (Grid 12) := box27135_15_gram46_run0Rows.map Grid.ofRows
private theorem box27135_15_gram46_run0_eq : (box27135_15_gram0_right.bind (run row27135Orientation.signs 32 0x90a5a394a094a0535341504195a054909540934090a5a094a0535341504195a05490954090a5a094504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094a05390a5a094534150415490935090a5a0945091)) = box27135_15_gram46_run0 := by decide +kernel

private def box27135_15_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_15_gram46_run0.bind (run row27135Orientation.signs 32 0x90a5a394a094a0535341504195a054909540934090a5a094a0535341504195a05490954090a5a094504195a0549090a5a094a0535341504195a0549090a5a094504195a05490))).map Grid.toRows)
private def box27135_15_gram46_run32 : Option (Grid 12) := box27135_15_gram46_run32Rows.map Grid.ofRows
private theorem box27135_15_gram46_run32_eq : (box27135_15_gram46_run0.bind (run row27135Orientation.signs 32 0x90a5a394a094a0535341504195a054909540934090a5a094a0535341504195a05490954090a5a094504195a0549090a5a094a0535341504195a0549090a5a094504195a05490)) = box27135_15_gram46_run32 := by decide +kernel

private def box27135_15_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_15_gram46_run32.bind (run row27135Orientation.signs 3 0x90a5a394a094))).map Grid.toRows)
private def box27135_15_gram46_run64 : Option (Grid 12) := box27135_15_gram46_run64Rows.map Grid.ofRows
private theorem box27135_15_gram46_run64_eq : (box27135_15_gram46_run32.bind (run row27135Orientation.signs 3 0x90a5a394a094)) = box27135_15_gram46_run64 := by decide +kernel

private theorem box27135_15_gram46_run : box27135_15_gram0_right.bind (run row27135Orientation.signs 67 0x90a5a394a094a0535341504195a054909540934090a5a094a0535341504195a05490954090a5a094504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094a05390a5a094534150415490935090a5a0945091) = box27135_15_gram46_run64 :=
  run_from_eq row27135Orientation.signs 32 35 0x90a5a394a094a0535341504195a054909540934090a5a094a0535341504195a05490954090a5a094504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094a05390a5a094534150415490935090a5a0945091 box27135_15_gram46_run0_eq (run_from_eq row27135Orientation.signs 32 3 0x90a5a394a094a0535341504195a054909540934090a5a094a0535341504195a05490954090a5a094504195a0549090a5a094a0535341504195a0549090a5a094504195a05490 box27135_15_gram46_run32_eq (box27135_15_gram46_run64_eq))

private def box27135_15_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_15_gram46_run64 0 0 4 6 (-104509481350598) false).map Grid.toRows)
private def box27135_15_gram46_left : Option (Grid 12) := box27135_15_gram46_leftRows.map Grid.ofRows
private theorem box27135_15_gram46_left_eq : splitChild? row27135Orientation.signs box27135_15_gram46_run64 0 0 4 6 (-104509481350598) false = box27135_15_gram46_left := by decide +kernel

private def box27135_15_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_15_gram46_run64 0 0 4 6 (-104509481350598) true).map Grid.toRows)
private def box27135_15_gram46_right : Option (Grid 12) := box27135_15_gram46_rightRows.map Grid.ofRows
private theorem box27135_15_gram46_right_eq : splitChild? row27135Orientation.signs box27135_15_gram46_run64 0 0 4 6 (-104509481350598) true = box27135_15_gram46_right := by decide +kernel

private def box27135_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_15_gram46_left.bind (run row27135Orientation.signs 3 0x60a4a6946094))).map Grid.toRows)
private def box27135_15_gram47_run0 : Option (Grid 12) := box27135_15_gram47_run0Rows.map Grid.ofRows
private theorem box27135_15_gram47_run0_eq : (box27135_15_gram46_left.bind (run row27135Orientation.signs 3 0x60a4a6946094)) = box27135_15_gram47_run0 := by decide +kernel

private theorem box27135_15_gram47_run : box27135_15_gram46_left.bind (run row27135Orientation.signs 3 0x60a4a6946094) = box27135_15_gram47_run0 :=
  box27135_15_gram47_run0_eq

def box27135_15_gram47 : Tree 12 := .close 3 0x60a4a6946094
private theorem box27135_15_gram47_checked : box27135_15_gram47.checkToFrom row27135Orientation.signs (fun _ => false) box27135_15_gram46_left = true :=
  Tree.checkToFrom_close_eq box27135_15_gram47_run (by decide +kernel)

private def box27135_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_15_gram46_right.bind (run row27135Orientation.signs 28 0xa095a094509495a0954050a990a5a095a09495a0954050a990a5a095a094504195a05490954050a990a5a094a0535341504195a054909540))).map Grid.toRows)
private def box27135_15_gram48_run0 : Option (Grid 12) := box27135_15_gram48_run0Rows.map Grid.ofRows
private theorem box27135_15_gram48_run0_eq : (box27135_15_gram46_right.bind (run row27135Orientation.signs 28 0xa095a094509495a0954050a990a5a095a09495a0954050a990a5a095a094504195a05490954050a990a5a094a0535341504195a054909540)) = box27135_15_gram48_run0 := by decide +kernel

private theorem box27135_15_gram48_run : box27135_15_gram46_right.bind (run row27135Orientation.signs 28 0xa095a094509495a0954050a990a5a095a09495a0954050a990a5a095a094504195a05490954050a990a5a094a0535341504195a054909540) = box27135_15_gram48_run0 :=
  box27135_15_gram48_run0_eq

def box27135_15_gram48 : Tree 12 := .close 28 0xa095a094509495a0954050a990a5a095a09495a0954050a990a5a095a094504195a05490954050a990a5a094a0535341504195a054909540
private theorem box27135_15_gram48_checked : box27135_15_gram48.checkToFrom row27135Orientation.signs (fun _ => false) box27135_15_gram46_right = true :=
  Tree.checkToFrom_close_eq box27135_15_gram48_run (by decide +kernel)

def box27135_15_gram46 : Tree 12 := .split 67 0x90a5a394a094a0535341504195a054909540934090a5a094a0535341504195a05490954090a5a094504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094a05390a5a094534150415490935090a5a0945091 4 6 (-104509481350598) box27135_15_gram47 box27135_15_gram48
private theorem box27135_15_gram46_checked : box27135_15_gram46.checkToFrom row27135Orientation.signs (fun _ => false) box27135_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box27135_15_gram46_run box27135_15_gram46_left_eq box27135_15_gram46_right_eq box27135_15_gram47_checked box27135_15_gram48_checked

def box27135_15_gram0 : Tree 12 := .split 10 0x21303210213032102130321064a9a04390412130 0 9 (-60183130001448) box27135_15_gram1 box27135_15_gram46
private theorem box27135_15_gram0_checked : box27135_15_gram0.checkToFrom row27135Orientation.signs (fun _ => false) box27135_15_start = true :=
  Tree.checkToFrom_split_eq box27135_15_gram0_run box27135_15_gram0_left_eq box27135_15_gram0_right_eq box27135_15_gram1_checked box27135_15_gram46_checked

def box27135_15 : CoherenceTree 12 := .box box27135_15_gram0

theorem box27135_15_checked : box27135_15.withAngles row27135Pattern row27135Orientation.signs row27135Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27135Pattern) (s := row27135Orientation.signs) (cuts := row27135Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27135_15_gram0)
    box27135_15_start_eq box27135_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
