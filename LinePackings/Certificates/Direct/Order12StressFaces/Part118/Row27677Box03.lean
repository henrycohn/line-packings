module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27677Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27677Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27677 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27677_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27677Pattern row27677Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box27677_3_start : Option (Grid 12) := box27677_3_startRows.map Grid.ofRows
private theorem box27677_3_start_eq : (some (angleStart row27677Pattern row27677Cuts (204896190859312, 205265626766245))) = box27677_3_start := by decide +kernel

private def box27677_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_3_start.bind (run row27677Orientation.signs 5 0xb2a7a287847243903280))).map Grid.toRows)
private def box27677_3_gram0_run0 : Option (Grid 12) := box27677_3_gram0_run0Rows.map Grid.ofRows
private theorem box27677_3_gram0_run0_eq : (box27677_3_start.bind (run row27677Orientation.signs 5 0xb2a7a287847243903280)) = box27677_3_gram0_run0 := by decide +kernel

private theorem box27677_3_gram0_run : box27677_3_start.bind (run row27677Orientation.signs 5 0xb2a7a287847243903280) = box27677_3_gram0_run0 :=
  box27677_3_gram0_run0_eq

private def box27677_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_3_gram0_run0 0 0 1 7 (-101299225974199) false).map Grid.toRows)
private def box27677_3_gram0_left : Option (Grid 12) := box27677_3_gram0_leftRows.map Grid.ofRows
private theorem box27677_3_gram0_left_eq : splitChild? row27677Orientation.signs box27677_3_gram0_run0 0 0 1 7 (-101299225974199) false = box27677_3_gram0_left := by decide +kernel

private def box27677_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_3_gram0_run0 0 0 1 7 (-101299225974199) true).map Grid.toRows)
private def box27677_3_gram0_right : Option (Grid 12) := box27677_3_gram0_rightRows.map Grid.ofRows
private theorem box27677_3_gram0_right_eq : splitChild? row27677Orientation.signs box27677_3_gram0_run0 0 0 1 7 (-101299225974199) true = box27677_3_gram0_right := by decide +kernel

private theorem box27677_3_gram1_run : box27677_3_gram0_left.bind (run row27677Orientation.signs 0 0x0) = box27677_3_gram0_left :=
  run_from_zero row27677Orientation.signs 0 box27677_3_gram0_left

private def box27677_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_3_gram0_left 0 0 3 4 (124132867808171) false).map Grid.toRows)
private def box27677_3_gram1_left : Option (Grid 12) := box27677_3_gram1_leftRows.map Grid.ofRows
private theorem box27677_3_gram1_left_eq : splitChild? row27677Orientation.signs box27677_3_gram0_left 0 0 3 4 (124132867808171) false = box27677_3_gram1_left := by decide +kernel

private def box27677_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_3_gram0_left 0 0 3 4 (124132867808171) true).map Grid.toRows)
private def box27677_3_gram1_right : Option (Grid 12) := box27677_3_gram1_rightRows.map Grid.ofRows
private theorem box27677_3_gram1_right_eq : splitChild? row27677Orientation.signs box27677_3_gram0_left 0 0 3 4 (124132867808171) true = box27677_3_gram1_right := by decide +kernel

private def box27677_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_3_gram1_left.bind (run row27677Orientation.signs 8 0x91749742924092319230213091433240))).map Grid.toRows)
private def box27677_3_gram2_run0 : Option (Grid 12) := box27677_3_gram2_run0Rows.map Grid.ofRows
private theorem box27677_3_gram2_run0_eq : (box27677_3_gram1_left.bind (run row27677Orientation.signs 8 0x91749742924092319230213091433240)) = box27677_3_gram2_run0 := by decide +kernel

private theorem box27677_3_gram2_run : box27677_3_gram1_left.bind (run row27677Orientation.signs 8 0x91749742924092319230213091433240) = box27677_3_gram2_run0 :=
  box27677_3_gram2_run0_eq

def box27677_3_gram2 : Tree 12 := .close 8 0x91749742924092319230213091433240
private theorem box27677_3_gram2_checked : box27677_3_gram2.checkToFrom row27677Orientation.signs (fun _ => false) box27677_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box27677_3_gram2_run (by decide +kernel)

private def box27677_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_3_gram1_right.bind (run row27677Orientation.signs 2 0x21304031))).map Grid.toRows)
private def box27677_3_gram3_run0 : Option (Grid 12) := box27677_3_gram3_run0Rows.map Grid.ofRows
private theorem box27677_3_gram3_run0_eq : (box27677_3_gram1_right.bind (run row27677Orientation.signs 2 0x21304031)) = box27677_3_gram3_run0 := by decide +kernel

private theorem box27677_3_gram3_run : box27677_3_gram1_right.bind (run row27677Orientation.signs 2 0x21304031) = box27677_3_gram3_run0 :=
  box27677_3_gram3_run0_eq

private def box27677_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_3_gram3_run0 0 0 1 7 (-143534706382978) false).map Grid.toRows)
private def box27677_3_gram3_left : Option (Grid 12) := box27677_3_gram3_leftRows.map Grid.ofRows
private theorem box27677_3_gram3_left_eq : splitChild? row27677Orientation.signs box27677_3_gram3_run0 0 0 1 7 (-143534706382978) false = box27677_3_gram3_left := by decide +kernel

private def box27677_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_3_gram3_run0 0 0 1 7 (-143534706382978) true).map Grid.toRows)
private def box27677_3_gram3_right : Option (Grid 12) := box27677_3_gram3_rightRows.map Grid.ofRows
private theorem box27677_3_gram3_right_eq : splitChild? row27677Orientation.signs box27677_3_gram3_run0 0 0 1 7 (-143534706382978) true = box27677_3_gram3_right := by decide +kernel

private def box27677_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_3_gram3_left.bind (run row27677Orientation.signs 10 0x1083814280428432803232414321321021878721))).map Grid.toRows)
private def box27677_3_gram4_run0 : Option (Grid 12) := box27677_3_gram4_run0Rows.map Grid.ofRows
private theorem box27677_3_gram4_run0_eq : (box27677_3_gram3_left.bind (run row27677Orientation.signs 10 0x1083814280428432803232414321321021878721)) = box27677_3_gram4_run0 := by decide +kernel

private theorem box27677_3_gram4_run : box27677_3_gram3_left.bind (run row27677Orientation.signs 10 0x1083814280428432803232414321321021878721) = box27677_3_gram4_run0 :=
  box27677_3_gram4_run0_eq

def box27677_3_gram4 : Tree 12 := .close 10 0x1083814280428432803232414321321021878721
private theorem box27677_3_gram4_checked : box27677_3_gram4.checkToFrom row27677Orientation.signs (fun _ => false) box27677_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box27677_3_gram4_run (by decide +kernel)

private def box27677_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_3_gram3_right.bind (run row27677Orientation.signs 7 0x2130328080428432b17480727041))).map Grid.toRows)
private def box27677_3_gram5_run0 : Option (Grid 12) := box27677_3_gram5_run0Rows.map Grid.ofRows
private theorem box27677_3_gram5_run0_eq : (box27677_3_gram3_right.bind (run row27677Orientation.signs 7 0x2130328080428432b17480727041)) = box27677_3_gram5_run0 := by decide +kernel

private theorem box27677_3_gram5_run : box27677_3_gram3_right.bind (run row27677Orientation.signs 7 0x2130328080428432b17480727041) = box27677_3_gram5_run0 :=
  box27677_3_gram5_run0_eq

private def box27677_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_3_gram5_run0 0 0 3 4 (164699247287208) false).map Grid.toRows)
private def box27677_3_gram5_left : Option (Grid 12) := box27677_3_gram5_leftRows.map Grid.ofRows
private theorem box27677_3_gram5_left_eq : splitChild? row27677Orientation.signs box27677_3_gram5_run0 0 0 3 4 (164699247287208) false = box27677_3_gram5_left := by decide +kernel

private def box27677_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_3_gram5_run0 0 0 3 4 (164699247287208) true).map Grid.toRows)
private def box27677_3_gram5_right : Option (Grid 12) := box27677_3_gram5_rightRows.map Grid.ofRows
private theorem box27677_3_gram5_right_eq : splitChild? row27677Orientation.signs box27677_3_gram5_run0 0 0 3 4 (164699247287208) true = box27677_3_gram5_right := by decide +kernel

private def box27677_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_3_gram5_left.bind (run row27677Orientation.signs 4 0x3241217373413240))).map Grid.toRows)
private def box27677_3_gram6_run0 : Option (Grid 12) := box27677_3_gram6_run0Rows.map Grid.ofRows
private theorem box27677_3_gram6_run0_eq : (box27677_3_gram5_left.bind (run row27677Orientation.signs 4 0x3241217373413240)) = box27677_3_gram6_run0 := by decide +kernel

private theorem box27677_3_gram6_run : box27677_3_gram5_left.bind (run row27677Orientation.signs 4 0x3241217373413240) = box27677_3_gram6_run0 :=
  box27677_3_gram6_run0_eq

def box27677_3_gram6 : Tree 12 := .close 4 0x3241217373413240
private theorem box27677_3_gram6_checked : box27677_3_gram6.checkToFrom row27677Orientation.signs (fun _ => false) box27677_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box27677_3_gram6_run (by decide +kernel)

private def box27677_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_3_gram5_right.bind (run row27677Orientation.signs 30 0x10b7b194b0947094b0749074b493b473b372b0729742734270427032b28192817341324170414231403143219230213032102184b173914384327341))).map Grid.toRows)
private def box27677_3_gram7_run0 : Option (Grid 12) := box27677_3_gram7_run0Rows.map Grid.ofRows
private theorem box27677_3_gram7_run0_eq : (box27677_3_gram5_right.bind (run row27677Orientation.signs 30 0x10b7b194b0947094b0749074b493b473b372b0729742734270427032b28192817341324170414231403143219230213032102184b173914384327341)) = box27677_3_gram7_run0 := by decide +kernel

private theorem box27677_3_gram7_run : box27677_3_gram5_right.bind (run row27677Orientation.signs 30 0x10b7b194b0947094b0749074b493b473b372b0729742734270427032b28192817341324170414231403143219230213032102184b173914384327341) = box27677_3_gram7_run0 :=
  box27677_3_gram7_run0_eq

def box27677_3_gram7 : Tree 12 := .close 30 0x10b7b194b0947094b0749074b493b473b372b0729742734270427032b28192817341324170414231403143219230213032102184b173914384327341
private theorem box27677_3_gram7_checked : box27677_3_gram7.checkToFrom row27677Orientation.signs (fun _ => false) box27677_3_gram5_right = true :=
  Tree.checkToFrom_close_eq box27677_3_gram7_run (by decide +kernel)

def box27677_3_gram5 : Tree 12 := .split 7 0x2130328080428432b17480727041 3 4 (164699247287208) box27677_3_gram6 box27677_3_gram7
private theorem box27677_3_gram5_checked : box27677_3_gram5.checkToFrom row27677Orientation.signs (fun _ => false) box27677_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box27677_3_gram5_run box27677_3_gram5_left_eq box27677_3_gram5_right_eq box27677_3_gram6_checked box27677_3_gram7_checked

def box27677_3_gram3 : Tree 12 := .split 2 0x21304031 1 7 (-143534706382978) box27677_3_gram4 box27677_3_gram5
private theorem box27677_3_gram3_checked : box27677_3_gram3.checkToFrom row27677Orientation.signs (fun _ => false) box27677_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box27677_3_gram3_run box27677_3_gram3_left_eq box27677_3_gram3_right_eq box27677_3_gram4_checked box27677_3_gram5_checked

def box27677_3_gram1 : Tree 12 := .split 0 0x0 3 4 (124132867808171) box27677_3_gram2 box27677_3_gram3
private theorem box27677_3_gram1_checked : box27677_3_gram1.checkToFrom row27677Orientation.signs (fun _ => false) box27677_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27677_3_gram1_run box27677_3_gram1_left_eq box27677_3_gram1_right_eq box27677_3_gram2_checked box27677_3_gram3_checked

private theorem box27677_3_gram8_run : box27677_3_gram0_right.bind (run row27677Orientation.signs 0 0x0) = box27677_3_gram0_right :=
  run_from_zero row27677Orientation.signs 0 box27677_3_gram0_right

private def box27677_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_3_gram0_right 0 0 3 4 (124132867808171) false).map Grid.toRows)
private def box27677_3_gram8_left : Option (Grid 12) := box27677_3_gram8_leftRows.map Grid.ofRows
private theorem box27677_3_gram8_left_eq : splitChild? row27677Orientation.signs box27677_3_gram0_right 0 0 3 4 (124132867808171) false = box27677_3_gram8_left := by decide +kernel

private def box27677_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_3_gram0_right 0 0 3 4 (124132867808171) true).map Grid.toRows)
private def box27677_3_gram8_right : Option (Grid 12) := box27677_3_gram8_rightRows.map Grid.ofRows
private theorem box27677_3_gram8_right_eq : splitChild? row27677Orientation.signs box27677_3_gram0_right 0 0 3 4 (124132867808171) true = box27677_3_gram8_right := by decide +kernel

private def box27677_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_3_gram8_left.bind (run row27677Orientation.signs 10 0x92b7974292b79742924092319230213091433240))).map Grid.toRows)
private def box27677_3_gram9_run0 : Option (Grid 12) := box27677_3_gram9_run0Rows.map Grid.ofRows
private theorem box27677_3_gram9_run0_eq : (box27677_3_gram8_left.bind (run row27677Orientation.signs 10 0x92b7974292b79742924092319230213091433240)) = box27677_3_gram9_run0 := by decide +kernel

private theorem box27677_3_gram9_run : box27677_3_gram8_left.bind (run row27677Orientation.signs 10 0x92b7974292b79742924092319230213091433240) = box27677_3_gram9_run0 :=
  box27677_3_gram9_run0_eq

private def box27677_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_3_gram9_run0 0 0 3 4 (83566488329134) false).map Grid.toRows)
private def box27677_3_gram9_left : Option (Grid 12) := box27677_3_gram9_leftRows.map Grid.ofRows
private theorem box27677_3_gram9_left_eq : splitChild? row27677Orientation.signs box27677_3_gram9_run0 0 0 3 4 (83566488329134) false = box27677_3_gram9_left := by decide +kernel

private def box27677_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_3_gram9_run0 0 0 3 4 (83566488329134) true).map Grid.toRows)
private def box27677_3_gram9_right : Option (Grid 12) := box27677_3_gram9_rightRows.map Grid.ofRows
private theorem box27677_3_gram9_right_eq : splitChild? row27677Orientation.signs box27677_3_gram9_run0 0 0 3 4 (83566488329134) true = box27677_3_gram9_right := by decide +kernel

private def box27677_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_3_gram9_left.bind (run row27677Orientation.signs 18 0x917497429142429092b7b253524390439742543297419240324021307194914340313240))).map Grid.toRows)
private def box27677_3_gram10_run0 : Option (Grid 12) := box27677_3_gram10_run0Rows.map Grid.ofRows
private theorem box27677_3_gram10_run0_eq : (box27677_3_gram9_left.bind (run row27677Orientation.signs 18 0x917497429142429092b7b253524390439742543297419240324021307194914340313240)) = box27677_3_gram10_run0 := by decide +kernel

private theorem box27677_3_gram10_run : box27677_3_gram9_left.bind (run row27677Orientation.signs 18 0x917497429142429092b7b253524390439742543297419240324021307194914340313240) = box27677_3_gram10_run0 :=
  box27677_3_gram10_run0_eq

def box27677_3_gram10 : Tree 12 := .close 18 0x917497429142429092b7b253524390439742543297419240324021307194914340313240
private theorem box27677_3_gram10_checked : box27677_3_gram10.checkToFrom row27677Orientation.signs (fun _ => false) box27677_3_gram9_left = true :=
  Tree.checkToFrom_close_eq box27677_3_gram10_run (by decide +kernel)

private def box27677_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_3_gram9_right.bind (run row27677Orientation.signs 32 0x10939143439290423241423140314321429092402130321092b72194b253524391439742904242314031432192403240213092b7b253524321439742423192403240213092b7b25352439742423140313240))).map Grid.toRows)
private def box27677_3_gram11_run0 : Option (Grid 12) := box27677_3_gram11_run0Rows.map Grid.ofRows
private theorem box27677_3_gram11_run0_eq : (box27677_3_gram9_right.bind (run row27677Orientation.signs 32 0x10939143439290423241423140314321429092402130321092b72194b253524391439742904242314031432192403240213092b7b253524321439742423192403240213092b7b25352439742423140313240)) = box27677_3_gram11_run0 := by decide +kernel

private def box27677_3_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_3_gram11_run0.bind (run row27677Orientation.signs 9 0x109391434392904232414231403143214290))).map Grid.toRows)
private def box27677_3_gram11_run32 : Option (Grid 12) := box27677_3_gram11_run32Rows.map Grid.ofRows
private theorem box27677_3_gram11_run32_eq : (box27677_3_gram11_run0.bind (run row27677Orientation.signs 9 0x109391434392904232414231403143214290)) = box27677_3_gram11_run32 := by decide +kernel

private theorem box27677_3_gram11_run : box27677_3_gram9_right.bind (run row27677Orientation.signs 41 0x10939143439290423241423140314321429092402130321092b72194b253524391439742904242314031432192403240213092b7b253524321439742423192403240213092b7b25352439742423140313240) = box27677_3_gram11_run32 :=
  run_from_eq row27677Orientation.signs 32 9 0x10939143439290423241423140314321429092402130321092b72194b253524391439742904242314031432192403240213092b7b253524321439742423192403240213092b7b25352439742423140313240 box27677_3_gram11_run0_eq (box27677_3_gram11_run32_eq)

def box27677_3_gram11 : Tree 12 := .close 41 0x10939143439290423241423140314321429092402130321092b72194b253524391439742904242314031432192403240213092b7b253524321439742423192403240213092b7b25352439742423140313240
private theorem box27677_3_gram11_checked : box27677_3_gram11.checkToFrom row27677Orientation.signs (fun _ => false) box27677_3_gram9_right = true :=
  Tree.checkToFrom_close_eq box27677_3_gram11_run (by decide +kernel)

def box27677_3_gram9 : Tree 12 := .split 10 0x92b7974292b79742924092319230213091433240 3 4 (83566488329134) box27677_3_gram10 box27677_3_gram11
private theorem box27677_3_gram9_checked : box27677_3_gram9.checkToFrom row27677Orientation.signs (fun _ => false) box27677_3_gram8_left = true :=
  Tree.checkToFrom_split_eq box27677_3_gram9_run box27677_3_gram9_left_eq box27677_3_gram9_right_eq box27677_3_gram10_checked box27677_3_gram11_checked

private def box27677_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_3_gram8_right.bind (run row27677Orientation.signs 5 0x21303280804284324031))).map Grid.toRows)
private def box27677_3_gram12_run0 : Option (Grid 12) := box27677_3_gram12_run0Rows.map Grid.ofRows
private theorem box27677_3_gram12_run0_eq : (box27677_3_gram8_right.bind (run row27677Orientation.signs 5 0x21303280804284324031)) = box27677_3_gram12_run0 := by decide +kernel

private theorem box27677_3_gram12_run : box27677_3_gram8_right.bind (run row27677Orientation.signs 5 0x21303280804284324031) = box27677_3_gram12_run0 :=
  box27677_3_gram12_run0_eq

private def box27677_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_3_gram12_run0 0 0 1 7 (-59063745565421) false).map Grid.toRows)
private def box27677_3_gram12_left : Option (Grid 12) := box27677_3_gram12_leftRows.map Grid.ofRows
private theorem box27677_3_gram12_left_eq : splitChild? row27677Orientation.signs box27677_3_gram12_run0 0 0 1 7 (-59063745565421) false = box27677_3_gram12_left := by decide +kernel

private def box27677_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_3_gram12_run0 0 0 1 7 (-59063745565421) true).map Grid.toRows)
private def box27677_3_gram12_right : Option (Grid 12) := box27677_3_gram12_rightRows.map Grid.ofRows
private theorem box27677_3_gram12_right_eq : splitChild? row27677Orientation.signs box27677_3_gram12_run0 0 0 1 7 (-59063745565421) true = box27677_3_gram12_right := by decide +kernel

private theorem box27677_3_gram13_run : box27677_3_gram12_left.bind (run row27677Orientation.signs 0 0x0) = box27677_3_gram12_left :=
  run_from_zero row27677Orientation.signs 0 box27677_3_gram12_left

private def box27677_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_3_gram12_left 0 0 3 4 (164699247287208) false).map Grid.toRows)
private def box27677_3_gram13_left : Option (Grid 12) := box27677_3_gram13_leftRows.map Grid.ofRows
private theorem box27677_3_gram13_left_eq : splitChild? row27677Orientation.signs box27677_3_gram12_left 0 0 3 4 (164699247287208) false = box27677_3_gram13_left := by decide +kernel

private def box27677_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_3_gram12_left 0 0 3 4 (164699247287208) true).map Grid.toRows)
private def box27677_3_gram13_right : Option (Grid 12) := box27677_3_gram13_rightRows.map Grid.ofRows
private theorem box27677_3_gram13_right_eq : splitChild? row27677Orientation.signs box27677_3_gram12_left 0 0 3 4 (164699247287208) true = box27677_3_gram13_right := by decide +kernel

private def box27677_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_3_gram13_left.bind (run row27677Orientation.signs 18 0xb193b173b3727342b281b37173413241423143212130b174b473b1739143214373413240))).map Grid.toRows)
private def box27677_3_gram14_run0 : Option (Grid 12) := box27677_3_gram14_run0Rows.map Grid.ofRows
private theorem box27677_3_gram14_run0_eq : (box27677_3_gram13_left.bind (run row27677Orientation.signs 18 0xb193b173b3727342b281b37173413241423143212130b174b473b1739143214373413240)) = box27677_3_gram14_run0 := by decide +kernel

private theorem box27677_3_gram14_run : box27677_3_gram13_left.bind (run row27677Orientation.signs 18 0xb193b173b3727342b281b37173413241423143212130b174b473b1739143214373413240) = box27677_3_gram14_run0 :=
  box27677_3_gram14_run0_eq

def box27677_3_gram14 : Tree 12 := .close 18 0xb193b173b3727342b281b37173413241423143212130b174b473b1739143214373413240
private theorem box27677_3_gram14_checked : box27677_3_gram14.checkToFrom row27677Orientation.signs (fun _ => false) box27677_3_gram13_left = true :=
  Tree.checkToFrom_close_eq box27677_3_gram14_run (by decide +kernel)

private def box27677_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_3_gram13_right.bind (run row27677Orientation.signs 8 0x32102143324143212130321021848432))).map Grid.toRows)
private def box27677_3_gram15_run0 : Option (Grid 12) := box27677_3_gram15_run0Rows.map Grid.ofRows
private theorem box27677_3_gram15_run0_eq : (box27677_3_gram13_right.bind (run row27677Orientation.signs 8 0x32102143324143212130321021848432)) = box27677_3_gram15_run0 := by decide +kernel

private theorem box27677_3_gram15_run : box27677_3_gram13_right.bind (run row27677Orientation.signs 8 0x32102143324143212130321021848432) = box27677_3_gram15_run0 :=
  box27677_3_gram15_run0_eq

def box27677_3_gram15 : Tree 12 := .close 8 0x32102143324143212130321021848432
private theorem box27677_3_gram15_checked : box27677_3_gram15.checkToFrom row27677Orientation.signs (fun _ => false) box27677_3_gram13_right = true :=
  Tree.checkToFrom_close_eq box27677_3_gram15_run (by decide +kernel)

def box27677_3_gram13 : Tree 12 := .split 0 0x0 3 4 (164699247287208) box27677_3_gram14 box27677_3_gram15
private theorem box27677_3_gram13_checked : box27677_3_gram13.checkToFrom row27677Orientation.signs (fun _ => false) box27677_3_gram12_left = true :=
  Tree.checkToFrom_split_eq box27677_3_gram13_run box27677_3_gram13_left_eq box27677_3_gram13_right_eq box27677_3_gram14_checked box27677_3_gram15_checked

private theorem box27677_3_gram16_run : box27677_3_gram12_right.bind (run row27677Orientation.signs 0 0x0) = box27677_3_gram12_right :=
  run_from_zero row27677Orientation.signs 0 box27677_3_gram12_right

private def box27677_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_3_gram12_right 0 0 3 4 (164699247287208) false).map Grid.toRows)
private def box27677_3_gram16_left : Option (Grid 12) := box27677_3_gram16_leftRows.map Grid.ofRows
private theorem box27677_3_gram16_left_eq : splitChild? row27677Orientation.signs box27677_3_gram12_right 0 0 3 4 (164699247287208) false = box27677_3_gram16_left := by decide +kernel

private def box27677_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_3_gram12_right 0 0 3 4 (164699247287208) true).map Grid.toRows)
private def box27677_3_gram16_right : Option (Grid 12) := box27677_3_gram16_rightRows.map Grid.ofRows
private theorem box27677_3_gram16_right_eq : splitChild? row27677Orientation.signs box27677_3_gram12_right 0 0 3 4 (164699247287208) true = box27677_3_gram16_right := by decide +kernel

private def box27677_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_3_gram16_left.bind (run row27677Orientation.signs 15 0x92b7b2539243524397423241423143219240923021303210214340313240))).map Grid.toRows)
private def box27677_3_gram17_run0 : Option (Grid 12) := box27677_3_gram17_run0Rows.map Grid.ofRows
private theorem box27677_3_gram17_run0_eq : (box27677_3_gram16_left.bind (run row27677Orientation.signs 15 0x92b7b2539243524397423241423143219240923021303210214340313240)) = box27677_3_gram17_run0 := by decide +kernel

private theorem box27677_3_gram17_run : box27677_3_gram16_left.bind (run row27677Orientation.signs 15 0x92b7b2539243524397423241423143219240923021303210214340313240) = box27677_3_gram17_run0 :=
  box27677_3_gram17_run0_eq

def box27677_3_gram17 : Tree 12 := .close 15 0x92b7b2539243524397423241423143219240923021303210214340313240
private theorem box27677_3_gram17_checked : box27677_3_gram17.checkToFrom row27677Orientation.signs (fun _ => false) box27677_3_gram16_left = true :=
  Tree.checkToFrom_close_eq box27677_3_gram17_run (by decide +kernel)

private def box27677_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_3_gram16_right.bind (run row27677Orientation.signs 8 0x32102143324143212130321021848432))).map Grid.toRows)
private def box27677_3_gram18_run0 : Option (Grid 12) := box27677_3_gram18_run0Rows.map Grid.ofRows
private theorem box27677_3_gram18_run0_eq : (box27677_3_gram16_right.bind (run row27677Orientation.signs 8 0x32102143324143212130321021848432)) = box27677_3_gram18_run0 := by decide +kernel

private theorem box27677_3_gram18_run : box27677_3_gram16_right.bind (run row27677Orientation.signs 8 0x32102143324143212130321021848432) = box27677_3_gram18_run0 :=
  box27677_3_gram18_run0_eq

def box27677_3_gram18 : Tree 12 := .close 8 0x32102143324143212130321021848432
private theorem box27677_3_gram18_checked : box27677_3_gram18.checkToFrom row27677Orientation.signs (fun _ => false) box27677_3_gram16_right = true :=
  Tree.checkToFrom_close_eq box27677_3_gram18_run (by decide +kernel)

def box27677_3_gram16 : Tree 12 := .split 0 0x0 3 4 (164699247287208) box27677_3_gram17 box27677_3_gram18
private theorem box27677_3_gram16_checked : box27677_3_gram16.checkToFrom row27677Orientation.signs (fun _ => false) box27677_3_gram12_right = true :=
  Tree.checkToFrom_split_eq box27677_3_gram16_run box27677_3_gram16_left_eq box27677_3_gram16_right_eq box27677_3_gram17_checked box27677_3_gram18_checked

def box27677_3_gram12 : Tree 12 := .split 5 0x21303280804284324031 1 7 (-59063745565421) box27677_3_gram13 box27677_3_gram16
private theorem box27677_3_gram12_checked : box27677_3_gram12.checkToFrom row27677Orientation.signs (fun _ => false) box27677_3_gram8_right = true :=
  Tree.checkToFrom_split_eq box27677_3_gram12_run box27677_3_gram12_left_eq box27677_3_gram12_right_eq box27677_3_gram13_checked box27677_3_gram16_checked

def box27677_3_gram8 : Tree 12 := .split 0 0x0 3 4 (124132867808171) box27677_3_gram9 box27677_3_gram12
private theorem box27677_3_gram8_checked : box27677_3_gram8.checkToFrom row27677Orientation.signs (fun _ => false) box27677_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27677_3_gram8_run box27677_3_gram8_left_eq box27677_3_gram8_right_eq box27677_3_gram9_checked box27677_3_gram12_checked

def box27677_3_gram0 : Tree 12 := .split 5 0xb2a7a287847243903280 1 7 (-101299225974199) box27677_3_gram1 box27677_3_gram8
private theorem box27677_3_gram0_checked : box27677_3_gram0.checkToFrom row27677Orientation.signs (fun _ => false) box27677_3_start = true :=
  Tree.checkToFrom_split_eq box27677_3_gram0_run box27677_3_gram0_left_eq box27677_3_gram0_right_eq box27677_3_gram1_checked box27677_3_gram8_checked

def box27677_3 : CoherenceTree 12 := .box box27677_3_gram0

theorem box27677_3_checked : box27677_3.withAngles row27677Pattern row27677Orientation.signs row27677Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27677Pattern) (s := row27677Orientation.signs) (cuts := row27677Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box27677_3_gram0)
    box27677_3_start_eq box27677_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
