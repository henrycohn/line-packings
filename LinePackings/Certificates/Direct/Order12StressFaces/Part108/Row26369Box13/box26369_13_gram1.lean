module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Box13.Bounds

/-! # Gram checks for row 26369 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26369_13_gram1_run : box26369_13_gram0_left.bind (run row26369Orientation.signs 0 0x0) = box26369_13_gram0_left :=
  run_from_zero row26369Orientation.signs 0 box26369_13_gram0_left

private def box26369_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram0_left 0 0 4 7 (-118321138968951) false).map Grid.toRows)
private def box26369_13_gram1_left : Option (Grid 12) := box26369_13_gram1_leftRows.map Grid.ofRows
private theorem box26369_13_gram1_left_eq : splitChild? row26369Orientation.signs box26369_13_gram0_left 0 0 4 7 (-118321138968951) false = box26369_13_gram1_left := by decide +kernel

private def box26369_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram0_left 0 0 4 7 (-118321138968951) true).map Grid.toRows)
private def box26369_13_gram1_right : Option (Grid 12) := box26369_13_gram1_rightRows.map Grid.ofRows
private theorem box26369_13_gram1_right_eq : splitChild? row26369Orientation.signs box26369_13_gram0_left 0 0 4 7 (-118321138968951) true = box26369_13_gram1_right := by decide +kernel

private def box26369_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram1_left.bind (run row26369Orientation.signs 1 0x7340))).map Grid.toRows)
private def box26369_13_gram2_run0 : Option (Grid 12) := box26369_13_gram2_run0Rows.map Grid.ofRows
private theorem box26369_13_gram2_run0_eq : (box26369_13_gram1_left.bind (run row26369Orientation.signs 1 0x7340)) = box26369_13_gram2_run0 := by decide +kernel

private theorem box26369_13_gram2_run : box26369_13_gram1_left.bind (run row26369Orientation.signs 1 0x7340) = box26369_13_gram2_run0 :=
  box26369_13_gram2_run0_eq

private def box26369_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram2_run0 0 0 0 7 (73001715535639) false).map Grid.toRows)
private def box26369_13_gram2_left : Option (Grid 12) := box26369_13_gram2_leftRows.map Grid.ofRows
private theorem box26369_13_gram2_left_eq : splitChild? row26369Orientation.signs box26369_13_gram2_run0 0 0 0 7 (73001715535639) false = box26369_13_gram2_left := by decide +kernel

private def box26369_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram2_run0 0 0 0 7 (73001715535639) true).map Grid.toRows)
private def box26369_13_gram2_right : Option (Grid 12) := box26369_13_gram2_rightRows.map Grid.ofRows
private theorem box26369_13_gram2_right_eq : splitChild? row26369Orientation.signs box26369_13_gram2_run0 0 0 0 7 (73001715535639) true = box26369_13_gram2_right := by decide +kernel

private def box26369_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram2_left.bind (run row26369Orientation.signs 8 0x70949074907270417194714074307130))).map Grid.toRows)
private def box26369_13_gram3_run0 : Option (Grid 12) := box26369_13_gram3_run0Rows.map Grid.ofRows
private theorem box26369_13_gram3_run0_eq : (box26369_13_gram2_left.bind (run row26369Orientation.signs 8 0x70949074907270417194714074307130)) = box26369_13_gram3_run0 := by decide +kernel

private theorem box26369_13_gram3_run : box26369_13_gram2_left.bind (run row26369Orientation.signs 8 0x70949074907270417194714074307130) = box26369_13_gram3_run0 :=
  box26369_13_gram3_run0_eq

def box26369_13_gram3 : Tree 12 := .close 8 0x70949074907270417194714074307130
private theorem box26369_13_gram3_checked : box26369_13_gram3.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box26369_13_gram3_run (by decide +kernel)

private def box26369_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram2_right.bind (run row26369Orientation.signs 1 0x7130))).map Grid.toRows)
private def box26369_13_gram4_run0 : Option (Grid 12) := box26369_13_gram4_run0Rows.map Grid.ofRows
private theorem box26369_13_gram4_run0_eq : (box26369_13_gram2_right.bind (run row26369Orientation.signs 1 0x7130)) = box26369_13_gram4_run0 := by decide +kernel

private theorem box26369_13_gram4_run : box26369_13_gram2_right.bind (run row26369Orientation.signs 1 0x7130) = box26369_13_gram4_run0 :=
  box26369_13_gram4_run0_eq

private def box26369_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram4_run0 0 0 4 7 (-157550098430826) false).map Grid.toRows)
private def box26369_13_gram4_left : Option (Grid 12) := box26369_13_gram4_leftRows.map Grid.ofRows
private theorem box26369_13_gram4_left_eq : splitChild? row26369Orientation.signs box26369_13_gram4_run0 0 0 4 7 (-157550098430826) false = box26369_13_gram4_left := by decide +kernel

private def box26369_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram4_run0 0 0 4 7 (-157550098430826) true).map Grid.toRows)
private def box26369_13_gram4_right : Option (Grid 12) := box26369_13_gram4_rightRows.map Grid.ofRows
private theorem box26369_13_gram4_right_eq : splitChild? row26369Orientation.signs box26369_13_gram4_run0 0 0 4 7 (-157550098430826) true = box26369_13_gram4_right := by decide +kernel

private def box26369_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram4_left.bind (run row26369Orientation.signs 5 0x71959184759384737340))).map Grid.toRows)
private def box26369_13_gram5_run0 : Option (Grid 12) := box26369_13_gram5_run0Rows.map Grid.ofRows
private theorem box26369_13_gram5_run0_eq : (box26369_13_gram4_left.bind (run row26369Orientation.signs 5 0x71959184759384737340)) = box26369_13_gram5_run0 := by decide +kernel

private theorem box26369_13_gram5_run : box26369_13_gram4_left.bind (run row26369Orientation.signs 5 0x71959184759384737340) = box26369_13_gram5_run0 :=
  box26369_13_gram5_run0_eq

def box26369_13_gram5 : Tree 12 := .close 5 0x71959184759384737340
private theorem box26369_13_gram5_checked : box26369_13_gram5.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box26369_13_gram5_run (by decide +kernel)

private def box26369_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram4_right.bind (run row26369Orientation.signs 3 0x927442312160))).map Grid.toRows)
private def box26369_13_gram6_run0 : Option (Grid 12) := box26369_13_gram6_run0Rows.map Grid.ofRows
private theorem box26369_13_gram6_run0_eq : (box26369_13_gram4_right.bind (run row26369Orientation.signs 3 0x927442312160)) = box26369_13_gram6_run0 := by decide +kernel

private theorem box26369_13_gram6_run : box26369_13_gram4_right.bind (run row26369Orientation.signs 3 0x927442312160) = box26369_13_gram6_run0 :=
  box26369_13_gram6_run0_eq

private def box26369_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram6_run0 0 0 0 7 (95661427252294) false).map Grid.toRows)
private def box26369_13_gram6_left : Option (Grid 12) := box26369_13_gram6_leftRows.map Grid.ofRows
private theorem box26369_13_gram6_left_eq : splitChild? row26369Orientation.signs box26369_13_gram6_run0 0 0 0 7 (95661427252294) false = box26369_13_gram6_left := by decide +kernel

private def box26369_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram6_run0 0 0 0 7 (95661427252294) true).map Grid.toRows)
private def box26369_13_gram6_right : Option (Grid 12) := box26369_13_gram6_rightRows.map Grid.ofRows
private theorem box26369_13_gram6_right_eq : splitChild? row26369Orientation.signs box26369_13_gram6_run0 0 0 0 7 (95661427252294) true = box26369_13_gram6_right := by decide +kernel

private def box26369_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram6_left.bind (run row26369Orientation.signs 3 0x709490749072))).map Grid.toRows)
private def box26369_13_gram7_run0 : Option (Grid 12) := box26369_13_gram7_run0Rows.map Grid.ofRows
private theorem box26369_13_gram7_run0_eq : (box26369_13_gram6_left.bind (run row26369Orientation.signs 3 0x709490749072)) = box26369_13_gram7_run0 := by decide +kernel

private theorem box26369_13_gram7_run : box26369_13_gram6_left.bind (run row26369Orientation.signs 3 0x709490749072) = box26369_13_gram7_run0 :=
  box26369_13_gram7_run0_eq

def box26369_13_gram7 : Tree 12 := .close 3 0x709490749072
private theorem box26369_13_gram7_checked : box26369_13_gram7.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box26369_13_gram7_run (by decide +kernel)

private def box26369_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram6_right.bind (run row26369Orientation.signs 6 0x709490749083807390727340))).map Grid.toRows)
private def box26369_13_gram8_run0 : Option (Grid 12) := box26369_13_gram8_run0Rows.map Grid.ofRows
private theorem box26369_13_gram8_run0_eq : (box26369_13_gram6_right.bind (run row26369Orientation.signs 6 0x709490749083807390727340)) = box26369_13_gram8_run0 := by decide +kernel

private theorem box26369_13_gram8_run : box26369_13_gram6_right.bind (run row26369Orientation.signs 6 0x709490749083807390727340) = box26369_13_gram8_run0 :=
  box26369_13_gram8_run0_eq

def box26369_13_gram8 : Tree 12 := .close 6 0x709490749083807390727340
private theorem box26369_13_gram8_checked : box26369_13_gram8.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram6_right = true :=
  Tree.checkToFrom_close_eq box26369_13_gram8_run (by decide +kernel)

def box26369_13_gram6 : Tree 12 := .split 3 0x927442312160 0 7 (95661427252294) box26369_13_gram7 box26369_13_gram8
private theorem box26369_13_gram6_checked : box26369_13_gram6.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box26369_13_gram6_run box26369_13_gram6_left_eq box26369_13_gram6_right_eq box26369_13_gram7_checked box26369_13_gram8_checked

def box26369_13_gram4 : Tree 12 := .split 1 0x7130 4 7 (-157550098430826) box26369_13_gram5 box26369_13_gram6
private theorem box26369_13_gram4_checked : box26369_13_gram4.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box26369_13_gram4_run box26369_13_gram4_left_eq box26369_13_gram4_right_eq box26369_13_gram5_checked box26369_13_gram6_checked

def box26369_13_gram2 : Tree 12 := .split 1 0x7340 0 7 (73001715535639) box26369_13_gram3 box26369_13_gram4
private theorem box26369_13_gram2_checked : box26369_13_gram2.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box26369_13_gram2_run box26369_13_gram2_left_eq box26369_13_gram2_right_eq box26369_13_gram3_checked box26369_13_gram4_checked

private theorem box26369_13_gram9_run : box26369_13_gram1_right.bind (run row26369Orientation.signs 0 0x0) = box26369_13_gram1_right :=
  run_from_zero row26369Orientation.signs 0 box26369_13_gram1_right

private def box26369_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram1_right 0 0 4 7 (-73001715535640) false).map Grid.toRows)
private def box26369_13_gram9_left : Option (Grid 12) := box26369_13_gram9_leftRows.map Grid.ofRows
private theorem box26369_13_gram9_left_eq : splitChild? row26369Orientation.signs box26369_13_gram1_right 0 0 4 7 (-73001715535640) false = box26369_13_gram9_left := by decide +kernel

private def box26369_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram1_right 0 0 4 7 (-73001715535640) true).map Grid.toRows)
private def box26369_13_gram9_right : Option (Grid 12) := box26369_13_gram9_rightRows.map Grid.ofRows
private theorem box26369_13_gram9_right_eq : splitChild? row26369Orientation.signs box26369_13_gram1_right 0 0 4 7 (-73001715535640) true = box26369_13_gram9_right := by decide +kernel

private def box26369_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram9_left.bind (run row26369Orientation.signs 3 0x713071947340))).map Grid.toRows)
private def box26369_13_gram10_run0 : Option (Grid 12) := box26369_13_gram10_run0Rows.map Grid.ofRows
private theorem box26369_13_gram10_run0_eq : (box26369_13_gram9_left.bind (run row26369Orientation.signs 3 0x713071947340)) = box26369_13_gram10_run0 := by decide +kernel

private theorem box26369_13_gram10_run : box26369_13_gram9_left.bind (run row26369Orientation.signs 3 0x713071947340) = box26369_13_gram10_run0 :=
  box26369_13_gram10_run0_eq

private def box26369_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram10_run0 0 0 0 7 (73001715535639) false).map Grid.toRows)
private def box26369_13_gram10_left : Option (Grid 12) := box26369_13_gram10_leftRows.map Grid.ofRows
private theorem box26369_13_gram10_left_eq : splitChild? row26369Orientation.signs box26369_13_gram10_run0 0 0 0 7 (73001715535639) false = box26369_13_gram10_left := by decide +kernel

private def box26369_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram10_run0 0 0 0 7 (73001715535639) true).map Grid.toRows)
private def box26369_13_gram10_right : Option (Grid 12) := box26369_13_gram10_rightRows.map Grid.ofRows
private theorem box26369_13_gram10_right_eq : splitChild? row26369Orientation.signs box26369_13_gram10_run0 0 0 0 7 (73001715535639) true = box26369_13_gram10_right := by decide +kernel

private def box26369_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram10_left.bind (run row26369Orientation.signs 18 0x907490729281827170419140213074103210927421749074907270414270327071407310))).map Grid.toRows)
private def box26369_13_gram11_run0 : Option (Grid 12) := box26369_13_gram11_run0Rows.map Grid.ofRows
private theorem box26369_13_gram11_run0_eq : (box26369_13_gram10_left.bind (run row26369Orientation.signs 18 0x907490729281827170419140213074103210927421749074907270414270327071407310)) = box26369_13_gram11_run0 := by decide +kernel

private theorem box26369_13_gram11_run : box26369_13_gram10_left.bind (run row26369Orientation.signs 18 0x907490729281827170419140213074103210927421749074907270414270327071407310) = box26369_13_gram11_run0 :=
  box26369_13_gram11_run0_eq

def box26369_13_gram11 : Tree 12 := .close 18 0x907490729281827170419140213074103210927421749074907270414270327071407310
private theorem box26369_13_gram11_checked : box26369_13_gram11.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box26369_13_gram11_run (by decide +kernel)

private theorem box26369_13_gram12_run : box26369_13_gram10_right.bind (run row26369Orientation.signs 0 0x0) = box26369_13_gram10_right :=
  run_from_zero row26369Orientation.signs 0 box26369_13_gram10_right

private def box26369_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram10_right 0 0 0 7 (95661427252294) false).map Grid.toRows)
private def box26369_13_gram12_left : Option (Grid 12) := box26369_13_gram12_leftRows.map Grid.ofRows
private theorem box26369_13_gram12_left_eq : splitChild? row26369Orientation.signs box26369_13_gram10_right 0 0 0 7 (95661427252294) false = box26369_13_gram12_left := by decide +kernel

private def box26369_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram10_right 0 0 0 7 (95661427252294) true).map Grid.toRows)
private def box26369_13_gram12_right : Option (Grid 12) := box26369_13_gram12_rightRows.map Grid.ofRows
private theorem box26369_13_gram12_right_eq : splitChild? row26369Orientation.signs box26369_13_gram10_right 0 0 0 7 (95661427252294) true = box26369_13_gram12_right := by decide +kernel

private def box26369_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram12_left.bind (run row26369Orientation.signs 5 0x70949072924090744270))).map Grid.toRows)
private def box26369_13_gram13_run0 : Option (Grid 12) := box26369_13_gram13_run0Rows.map Grid.ofRows
private theorem box26369_13_gram13_run0_eq : (box26369_13_gram12_left.bind (run row26369Orientation.signs 5 0x70949072924090744270)) = box26369_13_gram13_run0 := by decide +kernel

private theorem box26369_13_gram13_run : box26369_13_gram12_left.bind (run row26369Orientation.signs 5 0x70949072924090744270) = box26369_13_gram13_run0 :=
  box26369_13_gram13_run0_eq

def box26369_13_gram13 : Tree 12 := .close 5 0x70949072924090744270
private theorem box26369_13_gram13_checked : box26369_13_gram13.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram12_left = true :=
  Tree.checkToFrom_close_eq box26369_13_gram13_run (by decide +kernel)

private theorem box26369_13_gram14_run : box26369_13_gram12_right.bind (run row26369Orientation.signs 0 0x0) = box26369_13_gram12_right :=
  run_from_zero row26369Orientation.signs 0 box26369_13_gram12_right

private def box26369_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram12_right 0 0 4 7 (-95661427252296) false).map Grid.toRows)
private def box26369_13_gram14_left : Option (Grid 12) := box26369_13_gram14_leftRows.map Grid.ofRows
private theorem box26369_13_gram14_left_eq : splitChild? row26369Orientation.signs box26369_13_gram12_right 0 0 4 7 (-95661427252296) false = box26369_13_gram14_left := by decide +kernel

private def box26369_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram12_right 0 0 4 7 (-95661427252296) true).map Grid.toRows)
private def box26369_13_gram14_right : Option (Grid 12) := box26369_13_gram14_rightRows.map Grid.ofRows
private theorem box26369_13_gram14_right_eq : splitChild? row26369Orientation.signs box26369_13_gram12_right 0 0 4 7 (-95661427252296) true = box26369_13_gram14_right := by decide +kernel

private def box26369_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram14_left.bind (run row26369Orientation.signs 8 0x60976094967490747642762142707140))).map Grid.toRows)
private def box26369_13_gram15_run0 : Option (Grid 12) := box26369_13_gram15_run0Rows.map Grid.ofRows
private theorem box26369_13_gram15_run0_eq : (box26369_13_gram14_left.bind (run row26369Orientation.signs 8 0x60976094967490747642762142707140)) = box26369_13_gram15_run0 := by decide +kernel

private theorem box26369_13_gram15_run : box26369_13_gram14_left.bind (run row26369Orientation.signs 8 0x60976094967490747642762142707140) = box26369_13_gram15_run0 :=
  box26369_13_gram15_run0_eq

def box26369_13_gram15 : Tree 12 := .close 8 0x60976094967490747642762142707140
private theorem box26369_13_gram15_checked : box26369_13_gram15.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box26369_13_gram15_run (by decide +kernel)

private def box26369_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram14_right.bind (run row26369Orientation.signs 8 0x60976094967490747642762142707140))).map Grid.toRows)
private def box26369_13_gram16_run0 : Option (Grid 12) := box26369_13_gram16_run0Rows.map Grid.ofRows
private theorem box26369_13_gram16_run0_eq : (box26369_13_gram14_right.bind (run row26369Orientation.signs 8 0x60976094967490747642762142707140)) = box26369_13_gram16_run0 := by decide +kernel

private theorem box26369_13_gram16_run : box26369_13_gram14_right.bind (run row26369Orientation.signs 8 0x60976094967490747642762142707140) = box26369_13_gram16_run0 :=
  box26369_13_gram16_run0_eq

def box26369_13_gram16 : Tree 12 := .close 8 0x60976094967490747642762142707140
private theorem box26369_13_gram16_checked : box26369_13_gram16.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box26369_13_gram16_run (by decide +kernel)

def box26369_13_gram14 : Tree 12 := .split 0 0x0 4 7 (-95661427252296) box26369_13_gram15 box26369_13_gram16
private theorem box26369_13_gram14_checked : box26369_13_gram14.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram12_right = true :=
  Tree.checkToFrom_split_eq box26369_13_gram14_run box26369_13_gram14_left_eq box26369_13_gram14_right_eq box26369_13_gram15_checked box26369_13_gram16_checked

def box26369_13_gram12 : Tree 12 := .split 0 0x0 0 7 (95661427252294) box26369_13_gram13 box26369_13_gram14
private theorem box26369_13_gram12_checked : box26369_13_gram12.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box26369_13_gram12_run box26369_13_gram12_left_eq box26369_13_gram12_right_eq box26369_13_gram13_checked box26369_13_gram14_checked

def box26369_13_gram10 : Tree 12 := .split 3 0x713071947340 0 7 (73001715535639) box26369_13_gram11 box26369_13_gram12
private theorem box26369_13_gram10_checked : box26369_13_gram10.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram9_left = true :=
  Tree.checkToFrom_split_eq box26369_13_gram10_run box26369_13_gram10_left_eq box26369_13_gram10_right_eq box26369_13_gram11_checked box26369_13_gram12_checked

private def box26369_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram9_right.bind (run row26369Orientation.signs 1 0x7340))).map Grid.toRows)
private def box26369_13_gram17_run0 : Option (Grid 12) := box26369_13_gram17_run0Rows.map Grid.ofRows
private theorem box26369_13_gram17_run0_eq : (box26369_13_gram9_right.bind (run row26369Orientation.signs 1 0x7340)) = box26369_13_gram17_run0 := by decide +kernel

private theorem box26369_13_gram17_run : box26369_13_gram9_right.bind (run row26369Orientation.signs 1 0x7340) = box26369_13_gram17_run0 :=
  box26369_13_gram17_run0_eq

private def box26369_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram17_run0 0 0 0 7 (73001715535639) false).map Grid.toRows)
private def box26369_13_gram17_left : Option (Grid 12) := box26369_13_gram17_leftRows.map Grid.ofRows
private theorem box26369_13_gram17_left_eq : splitChild? row26369Orientation.signs box26369_13_gram17_run0 0 0 0 7 (73001715535639) false = box26369_13_gram17_left := by decide +kernel

private def box26369_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram17_run0 0 0 0 7 (73001715535639) true).map Grid.toRows)
private def box26369_13_gram17_right : Option (Grid 12) := box26369_13_gram17_rightRows.map Grid.ofRows
private theorem box26369_13_gram17_right_eq : splitChild? row26369Orientation.signs box26369_13_gram17_run0 0 0 0 7 (73001715535639) true = box26369_13_gram17_right := by decide +kernel

private def box26369_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram17_left.bind (run row26369Orientation.signs 32 0x742042979273937292414231427032707340743021307320321091749283827370627642602142307130213073203210213032102174827142703270734071407130))).map Grid.toRows)
private def box26369_13_gram18_run0 : Option (Grid 12) := box26369_13_gram18_run0Rows.map Grid.ofRows
private theorem box26369_13_gram18_run0_eq : (box26369_13_gram17_left.bind (run row26369Orientation.signs 32 0x742042979273937292414231427032707340743021307320321091749283827370627642602142307130213073203210213032102174827142703270734071407130)) = box26369_13_gram18_run0 := by decide +kernel

private def box26369_13_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram18_run0.bind (run row26369Orientation.signs 1 0x7420))).map Grid.toRows)
private def box26369_13_gram18_run32 : Option (Grid 12) := box26369_13_gram18_run32Rows.map Grid.ofRows
private theorem box26369_13_gram18_run32_eq : (box26369_13_gram18_run0.bind (run row26369Orientation.signs 1 0x7420)) = box26369_13_gram18_run32 := by decide +kernel

private theorem box26369_13_gram18_run : box26369_13_gram17_left.bind (run row26369Orientation.signs 33 0x742042979273937292414231427032707340743021307320321091749283827370627642602142307130213073203210213032102174827142703270734071407130) = box26369_13_gram18_run32 :=
  run_from_eq row26369Orientation.signs 32 1 0x742042979273937292414231427032707340743021307320321091749283827370627642602142307130213073203210213032102174827142703270734071407130 box26369_13_gram18_run0_eq (box26369_13_gram18_run32_eq)

def box26369_13_gram18 : Tree 12 := .close 33 0x742042979273937292414231427032707340743021307320321091749283827370627642602142307130213073203210213032102174827142703270734071407130
private theorem box26369_13_gram18_checked : box26369_13_gram18.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram17_left = true :=
  Tree.checkToFrom_close_eq box26369_13_gram18_run (by decide +kernel)

private def box26369_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram17_right.bind (run row26369Orientation.signs 1 0x7130))).map Grid.toRows)
private def box26369_13_gram19_run0 : Option (Grid 12) := box26369_13_gram19_run0Rows.map Grid.ofRows
private theorem box26369_13_gram19_run0_eq : (box26369_13_gram17_right.bind (run row26369Orientation.signs 1 0x7130)) = box26369_13_gram19_run0 := by decide +kernel

private theorem box26369_13_gram19_run : box26369_13_gram17_right.bind (run row26369Orientation.signs 1 0x7130) = box26369_13_gram19_run0 :=
  box26369_13_gram19_run0_eq

private def box26369_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram19_run0 0 0 4 7 (-50342003818984) false).map Grid.toRows)
private def box26369_13_gram19_left : Option (Grid 12) := box26369_13_gram19_leftRows.map Grid.ofRows
private theorem box26369_13_gram19_left_eq : splitChild? row26369Orientation.signs box26369_13_gram19_run0 0 0 4 7 (-50342003818984) false = box26369_13_gram19_left := by decide +kernel

private def box26369_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram19_run0 0 0 4 7 (-50342003818984) true).map Grid.toRows)
private def box26369_13_gram19_right : Option (Grid 12) := box26369_13_gram19_rightRows.map Grid.ofRows
private theorem box26369_13_gram19_right_eq : splitChild? row26369Orientation.signs box26369_13_gram19_run0 0 0 4 7 (-50342003818984) true = box26369_13_gram19_right := by decide +kernel

private def box26369_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram19_left.bind (run row26369Orientation.signs 5 0x54977541719491747140))).map Grid.toRows)
private def box26369_13_gram20_run0 : Option (Grid 12) := box26369_13_gram20_run0Rows.map Grid.ofRows
private theorem box26369_13_gram20_run0_eq : (box26369_13_gram19_left.bind (run row26369Orientation.signs 5 0x54977541719491747140)) = box26369_13_gram20_run0 := by decide +kernel

private theorem box26369_13_gram20_run : box26369_13_gram19_left.bind (run row26369Orientation.signs 5 0x54977541719491747140) = box26369_13_gram20_run0 :=
  box26369_13_gram20_run0_eq

private def box26369_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram20_run0 0 0 0 7 (96213508370577) false).map Grid.toRows)
private def box26369_13_gram20_left : Option (Grid 12) := box26369_13_gram20_leftRows.map Grid.ofRows
private theorem box26369_13_gram20_left_eq : splitChild? row26369Orientation.signs box26369_13_gram20_run0 0 0 0 7 (96213508370577) false = box26369_13_gram20_left := by decide +kernel

private def box26369_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram20_run0 0 0 0 7 (96213508370577) true).map Grid.toRows)
private def box26369_13_gram20_right : Option (Grid 12) := box26369_13_gram20_rightRows.map Grid.ofRows
private theorem box26369_13_gram20_right_eq : splitChild? row26369Orientation.signs box26369_13_gram20_run0 0 0 0 7 (96213508370577) true = box26369_13_gram20_right := by decide +kernel

private def box26369_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram20_left.bind (run row26369Orientation.signs 9 0x907490727410719492749154547142707140))).map Grid.toRows)
private def box26369_13_gram21_run0 : Option (Grid 12) := box26369_13_gram21_run0Rows.map Grid.ofRows
private theorem box26369_13_gram21_run0_eq : (box26369_13_gram20_left.bind (run row26369Orientation.signs 9 0x907490727410719492749154547142707140)) = box26369_13_gram21_run0 := by decide +kernel

private theorem box26369_13_gram21_run : box26369_13_gram20_left.bind (run row26369Orientation.signs 9 0x907490727410719492749154547142707140) = box26369_13_gram21_run0 :=
  box26369_13_gram21_run0_eq

def box26369_13_gram21 : Tree 12 := .close 9 0x907490727410719492749154547142707140
private theorem box26369_13_gram21_checked : box26369_13_gram21.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram20_left = true :=
  Tree.checkToFrom_close_eq box26369_13_gram21_run (by decide +kernel)

private def box26369_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram20_right.bind (run row26369Orientation.signs 18 0x91a5a182a9708270914091302130a0877094907480439072847092748073427032707340))).map Grid.toRows)
private def box26369_13_gram22_run0 : Option (Grid 12) := box26369_13_gram22_run0Rows.map Grid.ofRows
private theorem box26369_13_gram22_run0_eq : (box26369_13_gram20_right.bind (run row26369Orientation.signs 18 0x91a5a182a9708270914091302130a0877094907480439072847092748073427032707340)) = box26369_13_gram22_run0 := by decide +kernel

private theorem box26369_13_gram22_run : box26369_13_gram20_right.bind (run row26369Orientation.signs 18 0x91a5a182a9708270914091302130a0877094907480439072847092748073427032707340) = box26369_13_gram22_run0 :=
  box26369_13_gram22_run0_eq

def box26369_13_gram22 : Tree 12 := .close 18 0x91a5a182a9708270914091302130a0877094907480439072847092748073427032707340
private theorem box26369_13_gram22_checked : box26369_13_gram22.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram20_right = true :=
  Tree.checkToFrom_close_eq box26369_13_gram22_run (by decide +kernel)

def box26369_13_gram20 : Tree 12 := .split 5 0x54977541719491747140 0 7 (96213508370577) box26369_13_gram21 box26369_13_gram22
private theorem box26369_13_gram20_checked : box26369_13_gram20.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram19_left = true :=
  Tree.checkToFrom_split_eq box26369_13_gram20_run box26369_13_gram20_left_eq box26369_13_gram20_right_eq box26369_13_gram21_checked box26369_13_gram22_checked

private def box26369_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram19_right.bind (run row26369Orientation.signs 21 0x804384709274804342714231847032102130321080438470213032108043847021308073327073407140))).map Grid.toRows)
private def box26369_13_gram23_run0 : Option (Grid 12) := box26369_13_gram23_run0Rows.map Grid.ofRows
private theorem box26369_13_gram23_run0_eq : (box26369_13_gram19_right.bind (run row26369Orientation.signs 21 0x804384709274804342714231847032102130321080438470213032108043847021308073327073407140)) = box26369_13_gram23_run0 := by decide +kernel

private theorem box26369_13_gram23_run : box26369_13_gram19_right.bind (run row26369Orientation.signs 21 0x804384709274804342714231847032102130321080438470213032108043847021308073327073407140) = box26369_13_gram23_run0 :=
  box26369_13_gram23_run0_eq

private def box26369_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram23_run0 0 0 0 7 (95661427252294) false).map Grid.toRows)
private def box26369_13_gram23_left : Option (Grid 12) := box26369_13_gram23_leftRows.map Grid.ofRows
private theorem box26369_13_gram23_left_eq : splitChild? row26369Orientation.signs box26369_13_gram23_run0 0 0 0 7 (95661427252294) false = box26369_13_gram23_left := by decide +kernel

private def box26369_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram23_run0 0 0 0 7 (95661427252294) true).map Grid.toRows)
private def box26369_13_gram23_right : Option (Grid 12) := box26369_13_gram23_rightRows.map Grid.ofRows
private theorem box26369_13_gram23_right_eq : splitChild? row26369Orientation.signs box26369_13_gram23_run0 0 0 0 7 (95661427252294) true = box26369_13_gram23_right := by decide +kernel

private def box26369_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram23_left.bind (run row26369Orientation.signs 17 0xa251a1205297a0878043a821847082702130a1959274917475414270327073407140))).map Grid.toRows)
private def box26369_13_gram24_run0 : Option (Grid 12) := box26369_13_gram24_run0Rows.map Grid.ofRows
private theorem box26369_13_gram24_run0_eq : (box26369_13_gram23_left.bind (run row26369Orientation.signs 17 0xa251a1205297a0878043a821847082702130a1959274917475414270327073407140)) = box26369_13_gram24_run0 := by decide +kernel

private theorem box26369_13_gram24_run : box26369_13_gram23_left.bind (run row26369Orientation.signs 17 0xa251a1205297a0878043a821847082702130a1959274917475414270327073407140) = box26369_13_gram24_run0 :=
  box26369_13_gram24_run0_eq

def box26369_13_gram24 : Tree 12 := .close 17 0xa251a1205297a0878043a821847082702130a1959274917475414270327073407140
private theorem box26369_13_gram24_checked : box26369_13_gram24.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram23_left = true :=
  Tree.checkToFrom_close_eq box26369_13_gram24_run (by decide +kernel)

private def box26369_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram23_right.bind (run row26369Orientation.signs 32 0x91858593814393a285919271a9519341a321847091402130321085a7a387a18791a571a5a195927481438043a982a1829172907242718531a821847082702130a1959274917481438043a982a18282717541847082704270327073407140))).map Grid.toRows)
private def box26369_13_gram25_run0 : Option (Grid 12) := box26369_13_gram25_run0Rows.map Grid.ofRows
private theorem box26369_13_gram25_run0_eq : (box26369_13_gram23_right.bind (run row26369Orientation.signs 32 0x91858593814393a285919271a9519341a321847091402130321085a7a387a18791a571a5a195927481438043a982a1829172907242718531a821847082702130a1959274917481438043a982a18282717541847082704270327073407140)) = box26369_13_gram25_run0 := by decide +kernel

private def box26369_13_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram25_run0.bind (run row26369Orientation.signs 15 0x91858593814393a285919271a9519341a321847091402130321085a7a387))).map Grid.toRows)
private def box26369_13_gram25_run32 : Option (Grid 12) := box26369_13_gram25_run32Rows.map Grid.ofRows
private theorem box26369_13_gram25_run32_eq : (box26369_13_gram25_run0.bind (run row26369Orientation.signs 15 0x91858593814393a285919271a9519341a321847091402130321085a7a387)) = box26369_13_gram25_run32 := by decide +kernel

private theorem box26369_13_gram25_run : box26369_13_gram23_right.bind (run row26369Orientation.signs 47 0x91858593814393a285919271a9519341a321847091402130321085a7a387a18791a571a5a195927481438043a982a1829172907242718531a821847082702130a1959274917481438043a982a18282717541847082704270327073407140) = box26369_13_gram25_run32 :=
  run_from_eq row26369Orientation.signs 32 15 0x91858593814393a285919271a9519341a321847091402130321085a7a387a18791a571a5a195927481438043a982a1829172907242718531a821847082702130a1959274917481438043a982a18282717541847082704270327073407140 box26369_13_gram25_run0_eq (box26369_13_gram25_run32_eq)

def box26369_13_gram25 : Tree 12 := .close 47 0x91858593814393a285919271a9519341a321847091402130321085a7a387a18791a571a5a195927481438043a982a1829172907242718531a821847082702130a1959274917481438043a982a18282717541847082704270327073407140
private theorem box26369_13_gram25_checked : box26369_13_gram25.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram23_right = true :=
  Tree.checkToFrom_close_eq box26369_13_gram25_run (by decide +kernel)

def box26369_13_gram23 : Tree 12 := .split 21 0x804384709274804342714231847032102130321080438470213032108043847021308073327073407140 0 7 (95661427252294) box26369_13_gram24 box26369_13_gram25
private theorem box26369_13_gram23_checked : box26369_13_gram23.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram19_right = true :=
  Tree.checkToFrom_split_eq box26369_13_gram23_run box26369_13_gram23_left_eq box26369_13_gram23_right_eq box26369_13_gram24_checked box26369_13_gram25_checked

def box26369_13_gram19 : Tree 12 := .split 1 0x7130 4 7 (-50342003818984) box26369_13_gram20 box26369_13_gram23
private theorem box26369_13_gram19_checked : box26369_13_gram19.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram17_right = true :=
  Tree.checkToFrom_split_eq box26369_13_gram19_run box26369_13_gram19_left_eq box26369_13_gram19_right_eq box26369_13_gram20_checked box26369_13_gram23_checked

def box26369_13_gram17 : Tree 12 := .split 1 0x7340 0 7 (73001715535639) box26369_13_gram18 box26369_13_gram19
private theorem box26369_13_gram17_checked : box26369_13_gram17.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram9_right = true :=
  Tree.checkToFrom_split_eq box26369_13_gram17_run box26369_13_gram17_left_eq box26369_13_gram17_right_eq box26369_13_gram18_checked box26369_13_gram19_checked

def box26369_13_gram9 : Tree 12 := .split 0 0x0 4 7 (-73001715535640) box26369_13_gram10 box26369_13_gram17
private theorem box26369_13_gram9_checked : box26369_13_gram9.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box26369_13_gram9_run box26369_13_gram9_left_eq box26369_13_gram9_right_eq box26369_13_gram10_checked box26369_13_gram17_checked

def box26369_13_gram1 : Tree 12 := .split 0 0x0 4 7 (-118321138968951) box26369_13_gram2 box26369_13_gram9
theorem box26369_13_gram1_checked : box26369_13_gram1.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box26369_13_gram1_run box26369_13_gram1_left_eq box26369_13_gram1_right_eq box26369_13_gram2_checked box26369_13_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
