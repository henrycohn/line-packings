module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Box15.Bounds

/-! # Gram checks for row 26369 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26369_15_gram1_run : box26369_15_gram0_left.bind (run row26369Orientation.signs 0 0x0) = box26369_15_gram0_left :=
  run_from_zero row26369Orientation.signs 0 box26369_15_gram0_left

private def box26369_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram0_left 0 0 4 7 (-119787614801521) false).map Grid.toRows)
private def box26369_15_gram1_left : Option (Grid 12) := box26369_15_gram1_leftRows.map Grid.ofRows
private theorem box26369_15_gram1_left_eq : splitChild? row26369Orientation.signs box26369_15_gram0_left 0 0 4 7 (-119787614801521) false = box26369_15_gram1_left := by decide +kernel

private def box26369_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram0_left 0 0 4 7 (-119787614801521) true).map Grid.toRows)
private def box26369_15_gram1_right : Option (Grid 12) := box26369_15_gram1_rightRows.map Grid.ofRows
private theorem box26369_15_gram1_right_eq : splitChild? row26369Orientation.signs box26369_15_gram0_left 0 0 4 7 (-119787614801521) true = box26369_15_gram1_right := by decide +kernel

private def box26369_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram1_left.bind (run row26369Orientation.signs 1 0x7340))).map Grid.toRows)
private def box26369_15_gram2_run0 : Option (Grid 12) := box26369_15_gram2_run0Rows.map Grid.ofRows
private theorem box26369_15_gram2_run0_eq : (box26369_15_gram1_left.bind (run row26369Orientation.signs 1 0x7340)) = box26369_15_gram2_run0 := by decide +kernel

private theorem box26369_15_gram2_run : box26369_15_gram1_left.bind (run row26369Orientation.signs 1 0x7340) = box26369_15_gram2_run0 :=
  box26369_15_gram2_run0_eq

private def box26369_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram2_run0 0 0 0 7 (74831993377561) false).map Grid.toRows)
private def box26369_15_gram2_left : Option (Grid 12) := box26369_15_gram2_leftRows.map Grid.ofRows
private theorem box26369_15_gram2_left_eq : splitChild? row26369Orientation.signs box26369_15_gram2_run0 0 0 0 7 (74831993377561) false = box26369_15_gram2_left := by decide +kernel

private def box26369_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram2_run0 0 0 0 7 (74831993377561) true).map Grid.toRows)
private def box26369_15_gram2_right : Option (Grid 12) := box26369_15_gram2_rightRows.map Grid.ofRows
private theorem box26369_15_gram2_right_eq : splitChild? row26369Orientation.signs box26369_15_gram2_run0 0 0 0 7 (74831993377561) true = box26369_15_gram2_right := by decide +kernel

private def box26369_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram2_left.bind (run row26369Orientation.signs 8 0x70949072704192707194907474307130))).map Grid.toRows)
private def box26369_15_gram3_run0 : Option (Grid 12) := box26369_15_gram3_run0Rows.map Grid.ofRows
private theorem box26369_15_gram3_run0_eq : (box26369_15_gram2_left.bind (run row26369Orientation.signs 8 0x70949072704192707194907474307130)) = box26369_15_gram3_run0 := by decide +kernel

private theorem box26369_15_gram3_run : box26369_15_gram2_left.bind (run row26369Orientation.signs 8 0x70949072704192707194907474307130) = box26369_15_gram3_run0 :=
  box26369_15_gram3_run0_eq

def box26369_15_gram3 : Tree 12 := .close 8 0x70949072704192707194907474307130
private theorem box26369_15_gram3_checked : box26369_15_gram3.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box26369_15_gram3_run (by decide +kernel)

private theorem box26369_15_gram4_run : box26369_15_gram2_right.bind (run row26369Orientation.signs 0 0x0) = box26369_15_gram2_right :=
  run_from_zero row26369Orientation.signs 0 box26369_15_gram2_right

private def box26369_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram2_right 0 0 4 7 (-157075370694879) false).map Grid.toRows)
private def box26369_15_gram4_left : Option (Grid 12) := box26369_15_gram4_leftRows.map Grid.ofRows
private theorem box26369_15_gram4_left_eq : splitChild? row26369Orientation.signs box26369_15_gram2_right 0 0 4 7 (-157075370694879) false = box26369_15_gram4_left := by decide +kernel

private def box26369_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram2_right 0 0 4 7 (-157075370694879) true).map Grid.toRows)
private def box26369_15_gram4_right : Option (Grid 12) := box26369_15_gram4_rightRows.map Grid.ofRows
private theorem box26369_15_gram4_right_eq : splitChild? row26369Orientation.signs box26369_15_gram2_right 0 0 4 7 (-157075370694879) true = box26369_15_gram4_right := by decide +kernel

private def box26369_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram4_left.bind (run row26369Orientation.signs 6 0x719591847593847371437340))).map Grid.toRows)
private def box26369_15_gram5_run0 : Option (Grid 12) := box26369_15_gram5_run0Rows.map Grid.ofRows
private theorem box26369_15_gram5_run0_eq : (box26369_15_gram4_left.bind (run row26369Orientation.signs 6 0x719591847593847371437340)) = box26369_15_gram5_run0 := by decide +kernel

private theorem box26369_15_gram5_run : box26369_15_gram4_left.bind (run row26369Orientation.signs 6 0x719591847593847371437340) = box26369_15_gram5_run0 :=
  box26369_15_gram5_run0_eq

def box26369_15_gram5 : Tree 12 := .close 6 0x719591847593847371437340
private theorem box26369_15_gram5_checked : box26369_15_gram5.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram4_left = true :=
  Tree.checkToFrom_close_eq box26369_15_gram5_run (by decide +kernel)

private def box26369_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram4_right.bind (run row26369Orientation.signs 3 0x927442312160))).map Grid.toRows)
private def box26369_15_gram6_run0 : Option (Grid 12) := box26369_15_gram6_run0Rows.map Grid.ofRows
private theorem box26369_15_gram6_run0_eq : (box26369_15_gram4_right.bind (run row26369Orientation.signs 3 0x927442312160)) = box26369_15_gram6_run0 := by decide +kernel

private theorem box26369_15_gram6_run : box26369_15_gram4_right.bind (run row26369Orientation.signs 3 0x927442312160) = box26369_15_gram6_run0 :=
  box26369_15_gram6_run0_eq

private def box26369_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram6_run0 0 0 0 7 (97309804089540) false).map Grid.toRows)
private def box26369_15_gram6_left : Option (Grid 12) := box26369_15_gram6_leftRows.map Grid.ofRows
private theorem box26369_15_gram6_left_eq : splitChild? row26369Orientation.signs box26369_15_gram6_run0 0 0 0 7 (97309804089540) false = box26369_15_gram6_left := by decide +kernel

private def box26369_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram6_run0 0 0 0 7 (97309804089540) true).map Grid.toRows)
private def box26369_15_gram6_right : Option (Grid 12) := box26369_15_gram6_rightRows.map Grid.ofRows
private theorem box26369_15_gram6_right_eq : splitChild? row26369Orientation.signs box26369_15_gram6_run0 0 0 0 7 (97309804089540) true = box26369_15_gram6_right := by decide +kernel

private def box26369_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram6_left.bind (run row26369Orientation.signs 3 0x709490749072))).map Grid.toRows)
private def box26369_15_gram7_run0 : Option (Grid 12) := box26369_15_gram7_run0Rows.map Grid.ofRows
private theorem box26369_15_gram7_run0_eq : (box26369_15_gram6_left.bind (run row26369Orientation.signs 3 0x709490749072)) = box26369_15_gram7_run0 := by decide +kernel

private theorem box26369_15_gram7_run : box26369_15_gram6_left.bind (run row26369Orientation.signs 3 0x709490749072) = box26369_15_gram7_run0 :=
  box26369_15_gram7_run0_eq

def box26369_15_gram7 : Tree 12 := .close 3 0x709490749072
private theorem box26369_15_gram7_checked : box26369_15_gram7.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram6_left = true :=
  Tree.checkToFrom_close_eq box26369_15_gram7_run (by decide +kernel)

private def box26369_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram6_right.bind (run row26369Orientation.signs 6 0x709490749083807390727340))).map Grid.toRows)
private def box26369_15_gram8_run0 : Option (Grid 12) := box26369_15_gram8_run0Rows.map Grid.ofRows
private theorem box26369_15_gram8_run0_eq : (box26369_15_gram6_right.bind (run row26369Orientation.signs 6 0x709490749083807390727340)) = box26369_15_gram8_run0 := by decide +kernel

private theorem box26369_15_gram8_run : box26369_15_gram6_right.bind (run row26369Orientation.signs 6 0x709490749083807390727340) = box26369_15_gram8_run0 :=
  box26369_15_gram8_run0_eq

def box26369_15_gram8 : Tree 12 := .close 6 0x709490749083807390727340
private theorem box26369_15_gram8_checked : box26369_15_gram8.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram6_right = true :=
  Tree.checkToFrom_close_eq box26369_15_gram8_run (by decide +kernel)

def box26369_15_gram6 : Tree 12 := .split 3 0x927442312160 0 7 (97309804089540) box26369_15_gram7 box26369_15_gram8
private theorem box26369_15_gram6_checked : box26369_15_gram6.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box26369_15_gram6_run box26369_15_gram6_left_eq box26369_15_gram6_right_eq box26369_15_gram7_checked box26369_15_gram8_checked

def box26369_15_gram4 : Tree 12 := .split 0 0x0 4 7 (-157075370694879) box26369_15_gram5 box26369_15_gram6
private theorem box26369_15_gram4_checked : box26369_15_gram4.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box26369_15_gram4_run box26369_15_gram4_left_eq box26369_15_gram4_right_eq box26369_15_gram5_checked box26369_15_gram6_checked

def box26369_15_gram2 : Tree 12 := .split 1 0x7340 0 7 (74831993377561) box26369_15_gram3 box26369_15_gram4
private theorem box26369_15_gram2_checked : box26369_15_gram2.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box26369_15_gram2_run box26369_15_gram2_left_eq box26369_15_gram2_right_eq box26369_15_gram3_checked box26369_15_gram4_checked

private theorem box26369_15_gram9_run : box26369_15_gram1_right.bind (run row26369Orientation.signs 0 0x0) = box26369_15_gram1_right :=
  run_from_zero row26369Orientation.signs 0 box26369_15_gram1_right

private def box26369_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram1_right 0 0 4 7 (-74831993377562) false).map Grid.toRows)
private def box26369_15_gram9_left : Option (Grid 12) := box26369_15_gram9_leftRows.map Grid.ofRows
private theorem box26369_15_gram9_left_eq : splitChild? row26369Orientation.signs box26369_15_gram1_right 0 0 4 7 (-74831993377562) false = box26369_15_gram9_left := by decide +kernel

private def box26369_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram1_right 0 0 4 7 (-74831993377562) true).map Grid.toRows)
private def box26369_15_gram9_right : Option (Grid 12) := box26369_15_gram9_rightRows.map Grid.ofRows
private theorem box26369_15_gram9_right_eq : splitChild? row26369Orientation.signs box26369_15_gram1_right 0 0 4 7 (-74831993377562) true = box26369_15_gram9_right := by decide +kernel

private def box26369_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram9_left.bind (run row26369Orientation.signs 2 0x71947340))).map Grid.toRows)
private def box26369_15_gram10_run0 : Option (Grid 12) := box26369_15_gram10_run0Rows.map Grid.ofRows
private theorem box26369_15_gram10_run0_eq : (box26369_15_gram9_left.bind (run row26369Orientation.signs 2 0x71947340)) = box26369_15_gram10_run0 := by decide +kernel

private theorem box26369_15_gram10_run : box26369_15_gram9_left.bind (run row26369Orientation.signs 2 0x71947340) = box26369_15_gram10_run0 :=
  box26369_15_gram10_run0_eq

private def box26369_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram10_run0 0 0 0 7 (74831993377561) false).map Grid.toRows)
private def box26369_15_gram10_left : Option (Grid 12) := box26369_15_gram10_leftRows.map Grid.ofRows
private theorem box26369_15_gram10_left_eq : splitChild? row26369Orientation.signs box26369_15_gram10_run0 0 0 0 7 (74831993377561) false = box26369_15_gram10_left := by decide +kernel

private def box26369_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram10_run0 0 0 0 7 (74831993377561) true).map Grid.toRows)
private def box26369_15_gram10_right : Option (Grid 12) := box26369_15_gram10_rightRows.map Grid.ofRows
private theorem box26369_15_gram10_right_eq : splitChild? row26369Orientation.signs box26369_15_gram10_run0 0 0 0 7 (74831993377561) true = box26369_15_gram10_right := by decide +kernel

private def box26369_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram10_left.bind (run row26369Orientation.signs 12 0x709490727041927074109274907490727041427071407130))).map Grid.toRows)
private def box26369_15_gram11_run0 : Option (Grid 12) := box26369_15_gram11_run0Rows.map Grid.ofRows
private theorem box26369_15_gram11_run0_eq : (box26369_15_gram10_left.bind (run row26369Orientation.signs 12 0x709490727041927074109274907490727041427071407130)) = box26369_15_gram11_run0 := by decide +kernel

private theorem box26369_15_gram11_run : box26369_15_gram10_left.bind (run row26369Orientation.signs 12 0x709490727041927074109274907490727041427071407130) = box26369_15_gram11_run0 :=
  box26369_15_gram11_run0_eq

def box26369_15_gram11 : Tree 12 := .close 12 0x709490727041927074109274907490727041427071407130
private theorem box26369_15_gram11_checked : box26369_15_gram11.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram10_left = true :=
  Tree.checkToFrom_close_eq box26369_15_gram11_run (by decide +kernel)

private def box26369_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram10_right.bind (run row26369Orientation.signs 1 0x7130))).map Grid.toRows)
private def box26369_15_gram12_run0 : Option (Grid 12) := box26369_15_gram12_run0Rows.map Grid.ofRows
private theorem box26369_15_gram12_run0_eq : (box26369_15_gram10_right.bind (run row26369Orientation.signs 1 0x7130)) = box26369_15_gram12_run0 := by decide +kernel

private theorem box26369_15_gram12_run : box26369_15_gram10_right.bind (run row26369Orientation.signs 1 0x7130) = box26369_15_gram12_run0 :=
  box26369_15_gram12_run0_eq

private def box26369_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram12_run0 0 0 0 7 (97309804089540) false).map Grid.toRows)
private def box26369_15_gram12_left : Option (Grid 12) := box26369_15_gram12_leftRows.map Grid.ofRows
private theorem box26369_15_gram12_left_eq : splitChild? row26369Orientation.signs box26369_15_gram12_run0 0 0 0 7 (97309804089540) false = box26369_15_gram12_left := by decide +kernel

private def box26369_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram12_run0 0 0 0 7 (97309804089540) true).map Grid.toRows)
private def box26369_15_gram12_right : Option (Grid 12) := box26369_15_gram12_rightRows.map Grid.ofRows
private theorem box26369_15_gram12_right_eq : splitChild? row26369Orientation.signs box26369_15_gram12_run0 0 0 0 7 (97309804089540) true = box26369_15_gram12_right := by decide +kernel

private def box26369_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram12_left.bind (run row26369Orientation.signs 3 0x907292744270))).map Grid.toRows)
private def box26369_15_gram13_run0 : Option (Grid 12) := box26369_15_gram13_run0Rows.map Grid.ofRows
private theorem box26369_15_gram13_run0_eq : (box26369_15_gram12_left.bind (run row26369Orientation.signs 3 0x907292744270)) = box26369_15_gram13_run0 := by decide +kernel

private theorem box26369_15_gram13_run : box26369_15_gram12_left.bind (run row26369Orientation.signs 3 0x907292744270) = box26369_15_gram13_run0 :=
  box26369_15_gram13_run0_eq

private def box26369_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram13_run0 0 0 4 7 (-97309804089542) false).map Grid.toRows)
private def box26369_15_gram13_left : Option (Grid 12) := box26369_15_gram13_leftRows.map Grid.ofRows
private theorem box26369_15_gram13_left_eq : splitChild? row26369Orientation.signs box26369_15_gram13_run0 0 0 4 7 (-97309804089542) false = box26369_15_gram13_left := by decide +kernel

private def box26369_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram13_run0 0 0 4 7 (-97309804089542) true).map Grid.toRows)
private def box26369_15_gram13_right : Option (Grid 12) := box26369_15_gram13_rightRows.map Grid.ofRows
private theorem box26369_15_gram13_right_eq : splitChild? row26369Orientation.signs box26369_15_gram13_run0 0 0 4 7 (-97309804089542) true = box26369_15_gram13_right := by decide +kernel

private def box26369_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram13_left.bind (run row26369Orientation.signs 2 0x70949074))).map Grid.toRows)
private def box26369_15_gram14_run0 : Option (Grid 12) := box26369_15_gram14_run0Rows.map Grid.ofRows
private theorem box26369_15_gram14_run0_eq : (box26369_15_gram13_left.bind (run row26369Orientation.signs 2 0x70949074)) = box26369_15_gram14_run0 := by decide +kernel

private theorem box26369_15_gram14_run : box26369_15_gram13_left.bind (run row26369Orientation.signs 2 0x70949074) = box26369_15_gram14_run0 :=
  box26369_15_gram14_run0_eq

def box26369_15_gram14 : Tree 12 := .close 2 0x70949074
private theorem box26369_15_gram14_checked : box26369_15_gram14.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box26369_15_gram14_run (by decide +kernel)

private def box26369_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram13_right.bind (run row26369Orientation.signs 11 0x96707640762060976094967490747642762142707140))).map Grid.toRows)
private def box26369_15_gram15_run0 : Option (Grid 12) := box26369_15_gram15_run0Rows.map Grid.ofRows
private theorem box26369_15_gram15_run0_eq : (box26369_15_gram13_right.bind (run row26369Orientation.signs 11 0x96707640762060976094967490747642762142707140)) = box26369_15_gram15_run0 := by decide +kernel

private theorem box26369_15_gram15_run : box26369_15_gram13_right.bind (run row26369Orientation.signs 11 0x96707640762060976094967490747642762142707140) = box26369_15_gram15_run0 :=
  box26369_15_gram15_run0_eq

def box26369_15_gram15 : Tree 12 := .close 11 0x96707640762060976094967490747642762142707140
private theorem box26369_15_gram15_checked : box26369_15_gram15.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram13_right = true :=
  Tree.checkToFrom_close_eq box26369_15_gram15_run (by decide +kernel)

def box26369_15_gram13 : Tree 12 := .split 3 0x907292744270 4 7 (-97309804089542) box26369_15_gram14 box26369_15_gram15
private theorem box26369_15_gram13_checked : box26369_15_gram13.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram12_left = true :=
  Tree.checkToFrom_split_eq box26369_15_gram13_run box26369_15_gram13_left_eq box26369_15_gram13_right_eq box26369_15_gram14_checked box26369_15_gram15_checked

private def box26369_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram12_right.bind (run row26369Orientation.signs 1 0x9072))).map Grid.toRows)
private def box26369_15_gram16_run0 : Option (Grid 12) := box26369_15_gram16_run0Rows.map Grid.ofRows
private theorem box26369_15_gram16_run0_eq : (box26369_15_gram12_right.bind (run row26369Orientation.signs 1 0x9072)) = box26369_15_gram16_run0 := by decide +kernel

private theorem box26369_15_gram16_run : box26369_15_gram12_right.bind (run row26369Orientation.signs 1 0x9072) = box26369_15_gram16_run0 :=
  box26369_15_gram16_run0_eq

private def box26369_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram16_run0 0 0 4 7 (-97309804089542) false).map Grid.toRows)
private def box26369_15_gram16_left : Option (Grid 12) := box26369_15_gram16_leftRows.map Grid.ofRows
private theorem box26369_15_gram16_left_eq : splitChild? row26369Orientation.signs box26369_15_gram16_run0 0 0 4 7 (-97309804089542) false = box26369_15_gram16_left := by decide +kernel

private def box26369_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram16_run0 0 0 4 7 (-97309804089542) true).map Grid.toRows)
private def box26369_15_gram16_right : Option (Grid 12) := box26369_15_gram16_rightRows.map Grid.ofRows
private theorem box26369_15_gram16_right_eq : splitChild? row26369Orientation.signs box26369_15_gram16_run0 0 0 4 7 (-97309804089542) true = box26369_15_gram16_right := by decide +kernel

private def box26369_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram16_left.bind (run row26369Orientation.signs 7 0x6097609496749074764276214270))).map Grid.toRows)
private def box26369_15_gram17_run0 : Option (Grid 12) := box26369_15_gram17_run0Rows.map Grid.ofRows
private theorem box26369_15_gram17_run0_eq : (box26369_15_gram16_left.bind (run row26369Orientation.signs 7 0x6097609496749074764276214270)) = box26369_15_gram17_run0 := by decide +kernel

private theorem box26369_15_gram17_run : box26369_15_gram16_left.bind (run row26369Orientation.signs 7 0x6097609496749074764276214270) = box26369_15_gram17_run0 :=
  box26369_15_gram17_run0_eq

def box26369_15_gram17 : Tree 12 := .close 7 0x6097609496749074764276214270
private theorem box26369_15_gram17_checked : box26369_15_gram17.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram16_left = true :=
  Tree.checkToFrom_close_eq box26369_15_gram17_run (by decide +kernel)

private def box26369_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram16_right.bind (run row26369Orientation.signs 5 0x70949074907292744270))).map Grid.toRows)
private def box26369_15_gram18_run0 : Option (Grid 12) := box26369_15_gram18_run0Rows.map Grid.ofRows
private theorem box26369_15_gram18_run0_eq : (box26369_15_gram16_right.bind (run row26369Orientation.signs 5 0x70949074907292744270)) = box26369_15_gram18_run0 := by decide +kernel

private theorem box26369_15_gram18_run : box26369_15_gram16_right.bind (run row26369Orientation.signs 5 0x70949074907292744270) = box26369_15_gram18_run0 :=
  box26369_15_gram18_run0_eq

def box26369_15_gram18 : Tree 12 := .close 5 0x70949074907292744270
private theorem box26369_15_gram18_checked : box26369_15_gram18.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram16_right = true :=
  Tree.checkToFrom_close_eq box26369_15_gram18_run (by decide +kernel)

def box26369_15_gram16 : Tree 12 := .split 1 0x9072 4 7 (-97309804089542) box26369_15_gram17 box26369_15_gram18
private theorem box26369_15_gram16_checked : box26369_15_gram16.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram12_right = true :=
  Tree.checkToFrom_split_eq box26369_15_gram16_run box26369_15_gram16_left_eq box26369_15_gram16_right_eq box26369_15_gram17_checked box26369_15_gram18_checked

def box26369_15_gram12 : Tree 12 := .split 1 0x7130 0 7 (97309804089540) box26369_15_gram13 box26369_15_gram16
private theorem box26369_15_gram12_checked : box26369_15_gram12.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram10_right = true :=
  Tree.checkToFrom_split_eq box26369_15_gram12_run box26369_15_gram12_left_eq box26369_15_gram12_right_eq box26369_15_gram13_checked box26369_15_gram16_checked

def box26369_15_gram10 : Tree 12 := .split 2 0x71947340 0 7 (74831993377561) box26369_15_gram11 box26369_15_gram12
private theorem box26369_15_gram10_checked : box26369_15_gram10.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram9_left = true :=
  Tree.checkToFrom_split_eq box26369_15_gram10_run box26369_15_gram10_left_eq box26369_15_gram10_right_eq box26369_15_gram11_checked box26369_15_gram12_checked

private def box26369_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram9_right.bind (run row26369Orientation.signs 1 0x7340))).map Grid.toRows)
private def box26369_15_gram19_run0 : Option (Grid 12) := box26369_15_gram19_run0Rows.map Grid.ofRows
private theorem box26369_15_gram19_run0_eq : (box26369_15_gram9_right.bind (run row26369Orientation.signs 1 0x7340)) = box26369_15_gram19_run0 := by decide +kernel

private theorem box26369_15_gram19_run : box26369_15_gram9_right.bind (run row26369Orientation.signs 1 0x7340) = box26369_15_gram19_run0 :=
  box26369_15_gram19_run0_eq

private def box26369_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram19_run0 0 0 0 7 (74831993377561) false).map Grid.toRows)
private def box26369_15_gram19_left : Option (Grid 12) := box26369_15_gram19_leftRows.map Grid.ofRows
private theorem box26369_15_gram19_left_eq : splitChild? row26369Orientation.signs box26369_15_gram19_run0 0 0 0 7 (74831993377561) false = box26369_15_gram19_left := by decide +kernel

private def box26369_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram19_run0 0 0 0 7 (74831993377561) true).map Grid.toRows)
private def box26369_15_gram19_right : Option (Grid 12) := box26369_15_gram19_rightRows.map Grid.ofRows
private theorem box26369_15_gram19_right_eq : splitChild? row26369Orientation.signs box26369_15_gram19_run0 0 0 0 7 (74831993377561) true = box26369_15_gram19_right := by decide +kernel

private def box26369_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram19_left.bind (run row26369Orientation.signs 32 0x71a5a175a1657593659393727541a62165219670327073407140753074307320a120712052103210a087a8766374509392838273907380735073637290727642703282714231762160213270734021307320712032107032213032102130321021743270734071407130))).map Grid.toRows)
private def box26369_15_gram20_run0 : Option (Grid 12) := box26369_15_gram20_run0Rows.map Grid.ofRows
private theorem box26369_15_gram20_run0_eq : (box26369_15_gram19_left.bind (run row26369Orientation.signs 32 0x71a5a175a1657593659393727541a62165219670327073407140753074307320a120712052103210a087a8766374509392838273907380735073637290727642703282714231762160213270734021307320712032107032213032102130321021743270734071407130)) = box26369_15_gram20_run0 := by decide +kernel

private def box26369_15_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram20_run0.bind (run row26369Orientation.signs 21 0x71a5a175a1657593659393727541a62165219670327073407140753074307320a120712052103210a087))).map Grid.toRows)
private def box26369_15_gram20_run32 : Option (Grid 12) := box26369_15_gram20_run32Rows.map Grid.ofRows
private theorem box26369_15_gram20_run32_eq : (box26369_15_gram20_run0.bind (run row26369Orientation.signs 21 0x71a5a175a1657593659393727541a62165219670327073407140753074307320a120712052103210a087)) = box26369_15_gram20_run32 := by decide +kernel

private theorem box26369_15_gram20_run : box26369_15_gram19_left.bind (run row26369Orientation.signs 53 0x71a5a175a1657593659393727541a62165219670327073407140753074307320a120712052103210a087a8766374509392838273907380735073637290727642703282714231762160213270734021307320712032107032213032102130321021743270734071407130) = box26369_15_gram20_run32 :=
  run_from_eq row26369Orientation.signs 32 21 0x71a5a175a1657593659393727541a62165219670327073407140753074307320a120712052103210a087a8766374509392838273907380735073637290727642703282714231762160213270734021307320712032107032213032102130321021743270734071407130 box26369_15_gram20_run0_eq (box26369_15_gram20_run32_eq)

def box26369_15_gram20 : Tree 12 := .close 53 0x71a5a175a1657593659393727541a62165219670327073407140753074307320a120712052103210a087a8766374509392838273907380735073637290727642703282714231762160213270734021307320712032107032213032102130321021743270734071407130
private theorem box26369_15_gram20_checked : box26369_15_gram20.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram19_left = true :=
  Tree.checkToFrom_close_eq box26369_15_gram20_run (by decide +kernel)

private def box26369_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram19_right.bind (run row26369Orientation.signs 1 0x7130))).map Grid.toRows)
private def box26369_15_gram21_run0 : Option (Grid 12) := box26369_15_gram21_run0Rows.map Grid.ofRows
private theorem box26369_15_gram21_run0_eq : (box26369_15_gram19_right.bind (run row26369Orientation.signs 1 0x7130)) = box26369_15_gram21_run0 := by decide +kernel

private theorem box26369_15_gram21_run : box26369_15_gram19_right.bind (run row26369Orientation.signs 1 0x7130) = box26369_15_gram21_run0 :=
  box26369_15_gram21_run0_eq

private def box26369_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram21_run0 0 0 4 7 (-52354182665582) false).map Grid.toRows)
private def box26369_15_gram21_left : Option (Grid 12) := box26369_15_gram21_leftRows.map Grid.ofRows
private theorem box26369_15_gram21_left_eq : splitChild? row26369Orientation.signs box26369_15_gram21_run0 0 0 4 7 (-52354182665582) false = box26369_15_gram21_left := by decide +kernel

private def box26369_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram21_run0 0 0 4 7 (-52354182665582) true).map Grid.toRows)
private def box26369_15_gram21_right : Option (Grid 12) := box26369_15_gram21_rightRows.map Grid.ofRows
private theorem box26369_15_gram21_right_eq : splitChild? row26369Orientation.signs box26369_15_gram21_run0 0 0 4 7 (-52354182665582) true = box26369_15_gram21_right := by decide +kernel

private theorem box26369_15_gram22_run : box26369_15_gram21_left.bind (run row26369Orientation.signs 0 0x0) = box26369_15_gram21_left :=
  run_from_zero row26369Orientation.signs 0 box26369_15_gram21_left

private def box26369_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram21_left 0 0 0 7 (97309804089540) false).map Grid.toRows)
private def box26369_15_gram22_left : Option (Grid 12) := box26369_15_gram22_leftRows.map Grid.ofRows
private theorem box26369_15_gram22_left_eq : splitChild? row26369Orientation.signs box26369_15_gram21_left 0 0 0 7 (97309804089540) false = box26369_15_gram22_left := by decide +kernel

private def box26369_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram21_left 0 0 0 7 (97309804089540) true).map Grid.toRows)
private def box26369_15_gram22_right : Option (Grid 12) := box26369_15_gram22_rightRows.map Grid.ofRows
private theorem box26369_15_gram22_right_eq : splitChild? row26369Orientation.signs box26369_15_gram21_left 0 0 0 7 (97309804089540) true = box26369_15_gram22_right := by decide +kernel

private def box26369_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram22_left.bind (run row26369Orientation.signs 5 0x70949074907292744270))).map Grid.toRows)
private def box26369_15_gram23_run0 : Option (Grid 12) := box26369_15_gram23_run0Rows.map Grid.ofRows
private theorem box26369_15_gram23_run0_eq : (box26369_15_gram22_left.bind (run row26369Orientation.signs 5 0x70949074907292744270)) = box26369_15_gram23_run0 := by decide +kernel

private theorem box26369_15_gram23_run : box26369_15_gram22_left.bind (run row26369Orientation.signs 5 0x70949074907292744270) = box26369_15_gram23_run0 :=
  box26369_15_gram23_run0_eq

def box26369_15_gram23 : Tree 12 := .close 5 0x70949074907292744270
private theorem box26369_15_gram23_checked : box26369_15_gram23.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram22_left = true :=
  Tree.checkToFrom_close_eq box26369_15_gram23_run (by decide +kernel)

private def box26369_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram22_right.bind (run row26369Orientation.signs 22 0x91a5a1828271a9708270914091302130a08770949074804390728470a8769274807376214270327073407140))).map Grid.toRows)
private def box26369_15_gram24_run0 : Option (Grid 12) := box26369_15_gram24_run0Rows.map Grid.ofRows
private theorem box26369_15_gram24_run0_eq : (box26369_15_gram22_right.bind (run row26369Orientation.signs 22 0x91a5a1828271a9708270914091302130a08770949074804390728470a8769274807376214270327073407140)) = box26369_15_gram24_run0 := by decide +kernel

private theorem box26369_15_gram24_run : box26369_15_gram22_right.bind (run row26369Orientation.signs 22 0x91a5a1828271a9708270914091302130a08770949074804390728470a8769274807376214270327073407140) = box26369_15_gram24_run0 :=
  box26369_15_gram24_run0_eq

def box26369_15_gram24 : Tree 12 := .close 22 0x91a5a1828271a9708270914091302130a08770949074804390728470a8769274807376214270327073407140
private theorem box26369_15_gram24_checked : box26369_15_gram24.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram22_right = true :=
  Tree.checkToFrom_close_eq box26369_15_gram24_run (by decide +kernel)

def box26369_15_gram22 : Tree 12 := .split 0 0x0 0 7 (97309804089540) box26369_15_gram23 box26369_15_gram24
private theorem box26369_15_gram22_checked : box26369_15_gram22.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram21_left = true :=
  Tree.checkToFrom_split_eq box26369_15_gram22_run box26369_15_gram22_left_eq box26369_15_gram22_right_eq box26369_15_gram23_checked box26369_15_gram24_checked

private def box26369_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram21_right.bind (run row26369Orientation.signs 27 0x804384708043847032108043847021303210804384702130321080438470213080438470804384708043847080438470807332707340))).map Grid.toRows)
private def box26369_15_gram25_run0 : Option (Grid 12) := box26369_15_gram25_run0Rows.map Grid.ofRows
private theorem box26369_15_gram25_run0_eq : (box26369_15_gram21_right.bind (run row26369Orientation.signs 27 0x804384708043847032108043847021303210804384702130321080438470213080438470804384708043847080438470807332707340)) = box26369_15_gram25_run0 := by decide +kernel

private theorem box26369_15_gram25_run : box26369_15_gram21_right.bind (run row26369Orientation.signs 27 0x804384708043847032108043847021303210804384702130321080438470213080438470804384708043847080438470807332707340) = box26369_15_gram25_run0 :=
  box26369_15_gram25_run0_eq

private def box26369_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram25_run0 0 0 0 7 (97309804089540) false).map Grid.toRows)
private def box26369_15_gram25_left : Option (Grid 12) := box26369_15_gram25_leftRows.map Grid.ofRows
private theorem box26369_15_gram25_left_eq : splitChild? row26369Orientation.signs box26369_15_gram25_run0 0 0 0 7 (97309804089540) false = box26369_15_gram25_left := by decide +kernel

private def box26369_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram25_run0 0 0 0 7 (97309804089540) true).map Grid.toRows)
private def box26369_15_gram25_right : Option (Grid 12) := box26369_15_gram25_rightRows.map Grid.ofRows
private theorem box26369_15_gram25_right_eq : splitChild? row26369Orientation.signs box26369_15_gram25_run0 0 0 0 7 (97309804089540) true = box26369_15_gram25_right := by decide +kernel

private def box26369_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram25_left.bind (run row26369Orientation.signs 32 0xa19591858593a953a132a9518521a321a9709140321085a75297a387a187a08792748143804390728531a821847042302130a195927491748273814380438271754184704270327073407140))).map Grid.toRows)
private def box26369_15_gram26_run0 : Option (Grid 12) := box26369_15_gram26_run0Rows.map Grid.ofRows
private theorem box26369_15_gram26_run0_eq : (box26369_15_gram25_left.bind (run row26369Orientation.signs 32 0xa19591858593a953a132a9518521a321a9709140321085a75297a387a187a08792748143804390728531a821847042302130a195927491748273814380438271754184704270327073407140)) = box26369_15_gram26_run0 := by decide +kernel

private def box26369_15_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram26_run0.bind (run row26369Orientation.signs 6 0xa19591858593a953a132a951))).map Grid.toRows)
private def box26369_15_gram26_run32 : Option (Grid 12) := box26369_15_gram26_run32Rows.map Grid.ofRows
private theorem box26369_15_gram26_run32_eq : (box26369_15_gram26_run0.bind (run row26369Orientation.signs 6 0xa19591858593a953a132a951)) = box26369_15_gram26_run32 := by decide +kernel

private theorem box26369_15_gram26_run : box26369_15_gram25_left.bind (run row26369Orientation.signs 38 0xa19591858593a953a132a9518521a321a9709140321085a75297a387a187a08792748143804390728531a821847042302130a195927491748273814380438271754184704270327073407140) = box26369_15_gram26_run32 :=
  run_from_eq row26369Orientation.signs 32 6 0xa19591858593a953a132a9518521a321a9709140321085a75297a387a187a08792748143804390728531a821847042302130a195927491748273814380438271754184704270327073407140 box26369_15_gram26_run0_eq (box26369_15_gram26_run32_eq)

def box26369_15_gram26 : Tree 12 := .close 38 0xa19591858593a953a132a9518521a321a9709140321085a75297a387a187a08792748143804390728531a821847042302130a195927491748273814380438271754184704270327073407140
private theorem box26369_15_gram26_checked : box26369_15_gram26.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram25_left = true :=
  Tree.checkToFrom_close_eq box26369_15_gram26_run (by decide +kernel)

private def box26369_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram25_right.bind (run row26369Orientation.signs 32 0xa231a340a4302130a310a2103210a497a097a387a187a08771a5a195a473a95381438043a982a132a951a821a321847082709140913021303210a387a187a376a19581438043a982917290727642a821847082702130a1959274917480438271754184704270327073407140))).map Grid.toRows)
private def box26369_15_gram27_run0 : Option (Grid 12) := box26369_15_gram27_run0Rows.map Grid.ofRows
private theorem box26369_15_gram27_run0_eq : (box26369_15_gram25_right.bind (run row26369Orientation.signs 32 0xa231a340a4302130a310a2103210a497a097a387a187a08771a5a195a473a95381438043a982a132a951a821a321847082709140913021303210a387a187a376a19581438043a982917290727642a821847082702130a1959274917480438271754184704270327073407140)) = box26369_15_gram27_run0 := by decide +kernel

private def box26369_15_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram27_run0.bind (run row26369Orientation.signs 22 0xa231a340a4302130a310a2103210a497a097a387a187a08771a5a195a473a95381438043a982a132a951a821))).map Grid.toRows)
private def box26369_15_gram27_run32 : Option (Grid 12) := box26369_15_gram27_run32Rows.map Grid.ofRows
private theorem box26369_15_gram27_run32_eq : (box26369_15_gram27_run0.bind (run row26369Orientation.signs 22 0xa231a340a4302130a310a2103210a497a097a387a187a08771a5a195a473a95381438043a982a132a951a821)) = box26369_15_gram27_run32 := by decide +kernel

private theorem box26369_15_gram27_run : box26369_15_gram25_right.bind (run row26369Orientation.signs 54 0xa231a340a4302130a310a2103210a497a097a387a187a08771a5a195a473a95381438043a982a132a951a821a321847082709140913021303210a387a187a376a19581438043a982917290727642a821847082702130a1959274917480438271754184704270327073407140) = box26369_15_gram27_run32 :=
  run_from_eq row26369Orientation.signs 32 22 0xa231a340a4302130a310a2103210a497a097a387a187a08771a5a195a473a95381438043a982a132a951a821a321847082709140913021303210a387a187a376a19581438043a982917290727642a821847082702130a1959274917480438271754184704270327073407140 box26369_15_gram27_run0_eq (box26369_15_gram27_run32_eq)

def box26369_15_gram27 : Tree 12 := .close 54 0xa231a340a4302130a310a2103210a497a097a387a187a08771a5a195a473a95381438043a982a132a951a821a321847082709140913021303210a387a187a376a19581438043a982917290727642a821847082702130a1959274917480438271754184704270327073407140
private theorem box26369_15_gram27_checked : box26369_15_gram27.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram25_right = true :=
  Tree.checkToFrom_close_eq box26369_15_gram27_run (by decide +kernel)

def box26369_15_gram25 : Tree 12 := .split 27 0x804384708043847032108043847021303210804384702130321080438470213080438470804384708043847080438470807332707340 0 7 (97309804089540) box26369_15_gram26 box26369_15_gram27
private theorem box26369_15_gram25_checked : box26369_15_gram25.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram21_right = true :=
  Tree.checkToFrom_split_eq box26369_15_gram25_run box26369_15_gram25_left_eq box26369_15_gram25_right_eq box26369_15_gram26_checked box26369_15_gram27_checked

def box26369_15_gram21 : Tree 12 := .split 1 0x7130 4 7 (-52354182665582) box26369_15_gram22 box26369_15_gram25
private theorem box26369_15_gram21_checked : box26369_15_gram21.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram19_right = true :=
  Tree.checkToFrom_split_eq box26369_15_gram21_run box26369_15_gram21_left_eq box26369_15_gram21_right_eq box26369_15_gram22_checked box26369_15_gram25_checked

def box26369_15_gram19 : Tree 12 := .split 1 0x7340 0 7 (74831993377561) box26369_15_gram20 box26369_15_gram21
private theorem box26369_15_gram19_checked : box26369_15_gram19.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram9_right = true :=
  Tree.checkToFrom_split_eq box26369_15_gram19_run box26369_15_gram19_left_eq box26369_15_gram19_right_eq box26369_15_gram20_checked box26369_15_gram21_checked

def box26369_15_gram9 : Tree 12 := .split 0 0x0 4 7 (-74831993377562) box26369_15_gram10 box26369_15_gram19
private theorem box26369_15_gram9_checked : box26369_15_gram9.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box26369_15_gram9_run box26369_15_gram9_left_eq box26369_15_gram9_right_eq box26369_15_gram10_checked box26369_15_gram19_checked

def box26369_15_gram1 : Tree 12 := .split 0 0x0 4 7 (-119787614801521) box26369_15_gram2 box26369_15_gram9
theorem box26369_15_gram1_checked : box26369_15_gram1.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box26369_15_gram1_run box26369_15_gram1_left_eq box26369_15_gram1_right_eq box26369_15_gram2_checked box26369_15_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
