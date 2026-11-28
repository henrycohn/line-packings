module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27677Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27677Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27677 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27677_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27677Pattern row27677Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box27677_13_start : Option (Grid 12) := box27677_13_startRows.map Grid.ofRows
private theorem box27677_13_start_eq : (some (angleStart row27677Pattern row27677Cuts (208590549928640, 208959985835573))) = box27677_13_start := by decide +kernel

private def box27677_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_13_start.bind (run row27677Orientation.signs 5 0x21307182847243903280))).map Grid.toRows)
private def box27677_13_gram0_run0 : Option (Grid 12) := box27677_13_gram0_run0Rows.map Grid.ofRows
private theorem box27677_13_gram0_run0_eq : (box27677_13_start.bind (run row27677Orientation.signs 5 0x21307182847243903280)) = box27677_13_gram0_run0 := by decide +kernel

private theorem box27677_13_gram0_run : box27677_13_start.bind (run row27677Orientation.signs 5 0x21307182847243903280) = box27677_13_gram0_run0 :=
  box27677_13_gram0_run0_eq

private def box27677_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_13_gram0_run0 0 0 3 4 (129787871000571) false).map Grid.toRows)
private def box27677_13_gram0_left : Option (Grid 12) := box27677_13_gram0_leftRows.map Grid.ofRows
private theorem box27677_13_gram0_left_eq : splitChild? row27677Orientation.signs box27677_13_gram0_run0 0 0 3 4 (129787871000571) false = box27677_13_gram0_left := by decide +kernel

private def box27677_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_13_gram0_run0 0 0 3 4 (129787871000571) true).map Grid.toRows)
private def box27677_13_gram0_right : Option (Grid 12) := box27677_13_gram0_rightRows.map Grid.ofRows
private theorem box27677_13_gram0_right_eq : splitChild? row27677Orientation.signs box27677_13_gram0_run0 0 0 3 4 (129787871000571) true = box27677_13_gram0_right := by decide +kernel

private def box27677_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_13_gram0_left.bind (run row27677Orientation.signs 4 0x9230213091433240))).map Grid.toRows)
private def box27677_13_gram1_run0 : Option (Grid 12) := box27677_13_gram1_run0Rows.map Grid.ofRows
private theorem box27677_13_gram1_run0_eq : (box27677_13_gram0_left.bind (run row27677Orientation.signs 4 0x9230213091433240)) = box27677_13_gram1_run0 := by decide +kernel

private theorem box27677_13_gram1_run : box27677_13_gram0_left.bind (run row27677Orientation.signs 4 0x9230213091433240) = box27677_13_gram1_run0 :=
  box27677_13_gram1_run0_eq

private def box27677_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_13_gram1_run0 0 0 1 7 (-97036024737693) false).map Grid.toRows)
private def box27677_13_gram1_left : Option (Grid 12) := box27677_13_gram1_leftRows.map Grid.ofRows
private theorem box27677_13_gram1_left_eq : splitChild? row27677Orientation.signs box27677_13_gram1_run0 0 0 1 7 (-97036024737693) false = box27677_13_gram1_left := by decide +kernel

private def box27677_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_13_gram1_run0 0 0 1 7 (-97036024737693) true).map Grid.toRows)
private def box27677_13_gram1_right : Option (Grid 12) := box27677_13_gram1_rightRows.map Grid.ofRows
private theorem box27677_13_gram1_right_eq : splitChild? row27677Orientation.signs box27677_13_gram1_run0 0 0 1 7 (-97036024737693) true = box27677_13_gram1_right := by decide +kernel

private theorem box27677_13_gram2_run : box27677_13_gram1_left.bind (run row27677Orientation.signs 0 0x0) = box27677_13_gram1_left :=
  run_from_zero row27677Orientation.signs 0 box27677_13_gram1_left

private def box27677_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_13_gram1_left 0 0 3 4 (90201813583070) false).map Grid.toRows)
private def box27677_13_gram2_left : Option (Grid 12) := box27677_13_gram2_leftRows.map Grid.ofRows
private theorem box27677_13_gram2_left_eq : splitChild? row27677Orientation.signs box27677_13_gram1_left 0 0 3 4 (90201813583070) false = box27677_13_gram2_left := by decide +kernel

private def box27677_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_13_gram1_left 0 0 3 4 (90201813583070) true).map Grid.toRows)
private def box27677_13_gram2_right : Option (Grid 12) := box27677_13_gram2_rightRows.map Grid.ofRows
private theorem box27677_13_gram2_right_eq : splitChild? row27677Orientation.signs box27677_13_gram1_left 0 0 3 4 (90201813583070) true = box27677_13_gram2_right := by decide +kernel

private def box27677_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_13_gram2_left.bind (run row27677Orientation.signs 4 0xb275524375415431))).map Grid.toRows)
private def box27677_13_gram3_run0 : Option (Grid 12) := box27677_13_gram3_run0Rows.map Grid.ofRows
private theorem box27677_13_gram3_run0_eq : (box27677_13_gram2_left.bind (run row27677Orientation.signs 4 0xb275524375415431)) = box27677_13_gram3_run0 := by decide +kernel

private theorem box27677_13_gram3_run : box27677_13_gram2_left.bind (run row27677Orientation.signs 4 0xb275524375415431) = box27677_13_gram3_run0 :=
  box27677_13_gram3_run0_eq

def box27677_13_gram3 : Tree 12 := .close 4 0xb275524375415431
private theorem box27677_13_gram3_checked : box27677_13_gram3.checkToFrom row27677Orientation.signs (fun _ => false) box27677_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box27677_13_gram3_run (by decide +kernel)

private def box27677_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_13_gram2_right.bind (run row27677Orientation.signs 6 0x917497429240914392314031))).map Grid.toRows)
private def box27677_13_gram4_run0 : Option (Grid 12) := box27677_13_gram4_run0Rows.map Grid.ofRows
private theorem box27677_13_gram4_run0_eq : (box27677_13_gram2_right.bind (run row27677Orientation.signs 6 0x917497429240914392314031)) = box27677_13_gram4_run0 := by decide +kernel

private theorem box27677_13_gram4_run : box27677_13_gram2_right.bind (run row27677Orientation.signs 6 0x917497429240914392314031) = box27677_13_gram4_run0 :=
  box27677_13_gram4_run0_eq

def box27677_13_gram4 : Tree 12 := .close 6 0x917497429240914392314031
private theorem box27677_13_gram4_checked : box27677_13_gram4.checkToFrom row27677Orientation.signs (fun _ => false) box27677_13_gram2_right = true :=
  Tree.checkToFrom_close_eq box27677_13_gram4_run (by decide +kernel)

def box27677_13_gram2 : Tree 12 := .split 0 0x0 3 4 (90201813583070) box27677_13_gram3 box27677_13_gram4
private theorem box27677_13_gram2_checked : box27677_13_gram2.checkToFrom row27677Orientation.signs (fun _ => false) box27677_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box27677_13_gram2_run box27677_13_gram2_left_eq box27677_13_gram2_right_eq box27677_13_gram3_checked box27677_13_gram4_checked

private theorem box27677_13_gram5_run : box27677_13_gram1_right.bind (run row27677Orientation.signs 0 0x0) = box27677_13_gram1_right :=
  run_from_zero row27677Orientation.signs 0 box27677_13_gram1_right

private def box27677_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_13_gram1_right 0 0 3 4 (90201813583070) false).map Grid.toRows)
private def box27677_13_gram5_left : Option (Grid 12) := box27677_13_gram5_leftRows.map Grid.ofRows
private theorem box27677_13_gram5_left_eq : splitChild? row27677Orientation.signs box27677_13_gram1_right 0 0 3 4 (90201813583070) false = box27677_13_gram5_left := by decide +kernel

private def box27677_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_13_gram1_right 0 0 3 4 (90201813583070) true).map Grid.toRows)
private def box27677_13_gram5_right : Option (Grid 12) := box27677_13_gram5_rightRows.map Grid.ofRows
private theorem box27677_13_gram5_right_eq : splitChild? row27677Orientation.signs box27677_13_gram1_right 0 0 3 4 (90201813583070) true = box27677_13_gram5_right := by decide +kernel

private def box27677_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_13_gram5_left.bind (run row27677Orientation.signs 32 0x92b7b275b17452439742974143909240324092b7719491439043974297414031439092b7b2757194524391439043974297419240324092b7b27571949742974140314390924092435243914390435431923140313240))).map Grid.toRows)
private def box27677_13_gram6_run0 : Option (Grid 12) := box27677_13_gram6_run0Rows.map Grid.ofRows
private theorem box27677_13_gram6_run0_eq : (box27677_13_gram5_left.bind (run row27677Orientation.signs 32 0x92b7b275b17452439742974143909240324092b7719491439043974297414031439092b7b2757194524391439043974297419240324092b7b27571949742974140314390924092435243914390435431923140313240)) = box27677_13_gram6_run0 := by decide +kernel

private def box27677_13_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_13_gram6_run0.bind (run row27677Orientation.signs 11 0x92b7b275b17452439742974143909240324092b77194))).map Grid.toRows)
private def box27677_13_gram6_run32 : Option (Grid 12) := box27677_13_gram6_run32Rows.map Grid.ofRows
private theorem box27677_13_gram6_run32_eq : (box27677_13_gram6_run0.bind (run row27677Orientation.signs 11 0x92b7b275b17452439742974143909240324092b77194)) = box27677_13_gram6_run32 := by decide +kernel

private theorem box27677_13_gram6_run : box27677_13_gram5_left.bind (run row27677Orientation.signs 43 0x92b7b275b17452439742974143909240324092b7719491439043974297414031439092b7b2757194524391439043974297419240324092b7b27571949742974140314390924092435243914390435431923140313240) = box27677_13_gram6_run32 :=
  run_from_eq row27677Orientation.signs 32 11 0x92b7b275b17452439742974143909240324092b7719491439043974297414031439092b7b2757194524391439043974297419240324092b7b27571949742974140314390924092435243914390435431923140313240 box27677_13_gram6_run0_eq (box27677_13_gram6_run32_eq)

private def box27677_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_13_gram6_run32 0 0 1 7 (-52766725243742) false).map Grid.toRows)
private def box27677_13_gram6_left : Option (Grid 12) := box27677_13_gram6_leftRows.map Grid.ofRows
private theorem box27677_13_gram6_left_eq : splitChild? row27677Orientation.signs box27677_13_gram6_run32 0 0 1 7 (-52766725243742) false = box27677_13_gram6_left := by decide +kernel

private def box27677_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_13_gram6_run32 0 0 1 7 (-52766725243742) true).map Grid.toRows)
private def box27677_13_gram6_right : Option (Grid 12) := box27677_13_gram6_rightRows.map Grid.ofRows
private theorem box27677_13_gram6_right_eq : splitChild? row27677Orientation.signs box27677_13_gram6_run32 0 0 1 7 (-52766725243742) true = box27677_13_gram6_right := by decide +kernel

private def box27677_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_13_gram6_left.bind (run row27677Orientation.signs 1 0x9174))).map Grid.toRows)
private def box27677_13_gram7_run0 : Option (Grid 12) := box27677_13_gram7_run0Rows.map Grid.ofRows
private theorem box27677_13_gram7_run0_eq : (box27677_13_gram6_left.bind (run row27677Orientation.signs 1 0x9174)) = box27677_13_gram7_run0 := by decide +kernel

private theorem box27677_13_gram7_run : box27677_13_gram6_left.bind (run row27677Orientation.signs 1 0x9174) = box27677_13_gram7_run0 :=
  box27677_13_gram7_run0_eq

def box27677_13_gram7 : Tree 12 := .close 1 0x9174
private theorem box27677_13_gram7_checked : box27677_13_gram7.checkToFrom row27677Orientation.signs (fun _ => false) box27677_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box27677_13_gram7_run (by decide +kernel)

private def box27677_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_13_gram6_right.bind (run row27677Orientation.signs 10 0x7342429092b7b294b473b2539742b37197417341))).map Grid.toRows)
private def box27677_13_gram8_run0 : Option (Grid 12) := box27677_13_gram8_run0Rows.map Grid.ofRows
private theorem box27677_13_gram8_run0_eq : (box27677_13_gram6_right.bind (run row27677Orientation.signs 10 0x7342429092b7b294b473b2539742b37197417341)) = box27677_13_gram8_run0 := by decide +kernel

private theorem box27677_13_gram8_run : box27677_13_gram6_right.bind (run row27677Orientation.signs 10 0x7342429092b7b294b473b2539742b37197417341) = box27677_13_gram8_run0 :=
  box27677_13_gram8_run0_eq

def box27677_13_gram8 : Tree 12 := .close 10 0x7342429092b7b294b473b2539742b37197417341
private theorem box27677_13_gram8_checked : box27677_13_gram8.checkToFrom row27677Orientation.signs (fun _ => false) box27677_13_gram6_right = true :=
  Tree.checkToFrom_close_eq box27677_13_gram8_run (by decide +kernel)

def box27677_13_gram6 : Tree 12 := .split 43 0x92b7b275b17452439742974143909240324092b7719491439043974297414031439092b7b2757194524391439043974297419240324092b7b27571949742974140314390924092435243914390435431923140313240 1 7 (-52766725243742) box27677_13_gram7 box27677_13_gram8
private theorem box27677_13_gram6_checked : box27677_13_gram6.checkToFrom row27677Orientation.signs (fun _ => false) box27677_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box27677_13_gram6_run box27677_13_gram6_left_eq box27677_13_gram6_right_eq box27677_13_gram7_checked box27677_13_gram8_checked

private def box27677_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_13_gram5_right.bind (run row27677Orientation.signs 16 0xb1749742213092b7b2a7a2877194524397429240324091438742843292314031))).map Grid.toRows)
private def box27677_13_gram9_run0 : Option (Grid 12) := box27677_13_gram9_run0Rows.map Grid.ofRows
private theorem box27677_13_gram9_run0_eq : (box27677_13_gram5_right.bind (run row27677Orientation.signs 16 0xb1749742213092b7b2a7a2877194524397429240324091438742843292314031)) = box27677_13_gram9_run0 := by decide +kernel

private theorem box27677_13_gram9_run : box27677_13_gram5_right.bind (run row27677Orientation.signs 16 0xb1749742213092b7b2a7a2877194524397429240324091438742843292314031) = box27677_13_gram9_run0 :=
  box27677_13_gram9_run0_eq

private def box27677_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_13_gram9_run0 0 0 1 7 (-59587954225310) false).map Grid.toRows)
private def box27677_13_gram9_left : Option (Grid 12) := box27677_13_gram9_leftRows.map Grid.ofRows
private theorem box27677_13_gram9_left_eq : splitChild? row27677Orientation.signs box27677_13_gram9_run0 0 0 1 7 (-59587954225310) false = box27677_13_gram9_left := by decide +kernel

private def box27677_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_13_gram9_run0 0 0 1 7 (-59587954225310) true).map Grid.toRows)
private def box27677_13_gram9_right : Option (Grid 12) := box27677_13_gram9_rightRows.map Grid.ofRows
private theorem box27677_13_gram9_right_eq : splitChild? row27677Orientation.signs box27677_13_gram9_run0 0 0 1 7 (-59587954225310) true = box27677_13_gram9_right := by decide +kernel

private def box27677_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_13_gram9_left.bind (run row27677Orientation.signs 13 0x4321429021902130321092b7219492749174b253b37197417341))).map Grid.toRows)
private def box27677_13_gram10_run0 : Option (Grid 12) := box27677_13_gram10_run0Rows.map Grid.ofRows
private theorem box27677_13_gram10_run0_eq : (box27677_13_gram9_left.bind (run row27677Orientation.signs 13 0x4321429021902130321092b7219492749174b253b37197417341)) = box27677_13_gram10_run0 := by decide +kernel

private theorem box27677_13_gram10_run : box27677_13_gram9_left.bind (run row27677Orientation.signs 13 0x4321429021902130321092b7219492749174b253b37197417341) = box27677_13_gram10_run0 :=
  box27677_13_gram10_run0_eq

def box27677_13_gram10 : Tree 12 := .close 13 0x4321429021902130321092b7219492749174b253b37197417341
private theorem box27677_13_gram10_checked : box27677_13_gram10.checkToFrom row27677Orientation.signs (fun _ => false) box27677_13_gram9_left = true :=
  Tree.checkToFrom_close_eq box27677_13_gram10_run (by decide +kernel)

private theorem box27677_13_gram11_run : box27677_13_gram9_right.bind (run row27677Orientation.signs 0 0x0) = box27677_13_gram9_right :=
  run_from_zero row27677Orientation.signs 0 box27677_13_gram9_right

private def box27677_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_13_gram9_right 0 0 3 4 (109994842291820) false).map Grid.toRows)
private def box27677_13_gram11_left : Option (Grid 12) := box27677_13_gram11_leftRows.map Grid.ofRows
private theorem box27677_13_gram11_left_eq : splitChild? row27677Orientation.signs box27677_13_gram9_right 0 0 3 4 (109994842291820) false = box27677_13_gram11_left := by decide +kernel

private def box27677_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_13_gram9_right 0 0 3 4 (109994842291820) true).map Grid.toRows)
private def box27677_13_gram11_right : Option (Grid 12) := box27677_13_gram11_rightRows.map Grid.ofRows
private theorem box27677_13_gram11_right_eq : splitChild? row27677Orientation.signs box27677_13_gram9_right 0 0 3 4 (109994842291820) true = box27677_13_gram11_right := by decide +kernel

private def box27677_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_13_gram11_left.bind (run row27677Orientation.signs 8 0x92b7974292b797419240324091434031))).map Grid.toRows)
private def box27677_13_gram12_run0 : Option (Grid 12) := box27677_13_gram12_run0Rows.map Grid.ofRows
private theorem box27677_13_gram12_run0_eq : (box27677_13_gram11_left.bind (run row27677Orientation.signs 8 0x92b7974292b797419240324091434031)) = box27677_13_gram12_run0 := by decide +kernel

private theorem box27677_13_gram12_run : box27677_13_gram11_left.bind (run row27677Orientation.signs 8 0x92b7974292b797419240324091434031) = box27677_13_gram12_run0 :=
  box27677_13_gram12_run0_eq

private def box27677_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_13_gram12_run0 0 0 1 7 (-43635123163819) false).map Grid.toRows)
private def box27677_13_gram12_left : Option (Grid 12) := box27677_13_gram12_leftRows.map Grid.ofRows
private theorem box27677_13_gram12_left_eq : splitChild? row27677Orientation.signs box27677_13_gram12_run0 0 0 1 7 (-43635123163819) false = box27677_13_gram12_left := by decide +kernel

private def box27677_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_13_gram12_run0 0 0 1 7 (-43635123163819) true).map Grid.toRows)
private def box27677_13_gram12_right : Option (Grid 12) := box27677_13_gram12_rightRows.map Grid.ofRows
private theorem box27677_13_gram12_right_eq : splitChild? row27677Orientation.signs box27677_13_gram12_run0 0 0 1 7 (-43635123163819) true = box27677_13_gram12_right := by decide +kernel

private def box27677_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_13_gram12_left.bind (run row27677Orientation.signs 6 0x209492744273734297417341))).map Grid.toRows)
private def box27677_13_gram13_run0 : Option (Grid 12) := box27677_13_gram13_run0Rows.map Grid.ofRows
private theorem box27677_13_gram13_run0_eq : (box27677_13_gram12_left.bind (run row27677Orientation.signs 6 0x209492744273734297417341)) = box27677_13_gram13_run0 := by decide +kernel

private theorem box27677_13_gram13_run : box27677_13_gram12_left.bind (run row27677Orientation.signs 6 0x209492744273734297417341) = box27677_13_gram13_run0 :=
  box27677_13_gram13_run0_eq

def box27677_13_gram13 : Tree 12 := .close 6 0x209492744273734297417341
private theorem box27677_13_gram13_checked : box27677_13_gram13.checkToFrom row27677Orientation.signs (fun _ => false) box27677_13_gram12_left = true :=
  Tree.checkToFrom_close_eq box27677_13_gram13_run (by decide +kernel)

private def box27677_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_13_gram12_right.bind (run row27677Orientation.signs 15 0x743232414321429092b721b7b294b174b473b173b2539742b37197417341))).map Grid.toRows)
private def box27677_13_gram14_run0 : Option (Grid 12) := box27677_13_gram14_run0Rows.map Grid.ofRows
private theorem box27677_13_gram14_run0_eq : (box27677_13_gram12_right.bind (run row27677Orientation.signs 15 0x743232414321429092b721b7b294b174b473b173b2539742b37197417341)) = box27677_13_gram14_run0 := by decide +kernel

private theorem box27677_13_gram14_run : box27677_13_gram12_right.bind (run row27677Orientation.signs 15 0x743232414321429092b721b7b294b174b473b173b2539742b37197417341) = box27677_13_gram14_run0 :=
  box27677_13_gram14_run0_eq

def box27677_13_gram14 : Tree 12 := .close 15 0x743232414321429092b721b7b294b174b473b173b2539742b37197417341
private theorem box27677_13_gram14_checked : box27677_13_gram14.checkToFrom row27677Orientation.signs (fun _ => false) box27677_13_gram12_right = true :=
  Tree.checkToFrom_close_eq box27677_13_gram14_run (by decide +kernel)

def box27677_13_gram12 : Tree 12 := .split 8 0x92b7974292b797419240324091434031 1 7 (-43635123163819) box27677_13_gram13 box27677_13_gram14
private theorem box27677_13_gram12_checked : box27677_13_gram12.checkToFrom row27677Orientation.signs (fun _ => false) box27677_13_gram11_left = true :=
  Tree.checkToFrom_split_eq box27677_13_gram12_run box27677_13_gram12_left_eq box27677_13_gram12_right_eq box27677_13_gram13_checked box27677_13_gram14_checked

private def box27677_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_13_gram11_right.bind (run row27677Orientation.signs 32 0x432142902130321092b7b2a7a28721949742904287329132423192403240213092b7b2a7a287974287427342843297414231924032402130321092b7914321439043423140313240))).map Grid.toRows)
private def box27677_13_gram15_run0 : Option (Grid 12) := box27677_13_gram15_run0Rows.map Grid.ofRows
private theorem box27677_13_gram15_run0_eq : (box27677_13_gram11_right.bind (run row27677Orientation.signs 32 0x432142902130321092b7b2a7a28721949742904287329132423192403240213092b7b2a7a287974287427342843297414231924032402130321092b7914321439043423140313240)) = box27677_13_gram15_run0 := by decide +kernel

private def box27677_13_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_13_gram15_run0.bind (run row27677Orientation.signs 4 0x4321429021303210))).map Grid.toRows)
private def box27677_13_gram15_run32 : Option (Grid 12) := box27677_13_gram15_run32Rows.map Grid.ofRows
private theorem box27677_13_gram15_run32_eq : (box27677_13_gram15_run0.bind (run row27677Orientation.signs 4 0x4321429021303210)) = box27677_13_gram15_run32 := by decide +kernel

private theorem box27677_13_gram15_run : box27677_13_gram11_right.bind (run row27677Orientation.signs 36 0x432142902130321092b7b2a7a28721949742904287329132423192403240213092b7b2a7a287974287427342843297414231924032402130321092b7914321439043423140313240) = box27677_13_gram15_run32 :=
  run_from_eq row27677Orientation.signs 32 4 0x432142902130321092b7b2a7a28721949742904287329132423192403240213092b7b2a7a287974287427342843297414231924032402130321092b7914321439043423140313240 box27677_13_gram15_run0_eq (box27677_13_gram15_run32_eq)

def box27677_13_gram15 : Tree 12 := .close 36 0x432142902130321092b7b2a7a28721949742904287329132423192403240213092b7b2a7a287974287427342843297414231924032402130321092b7914321439043423140313240
private theorem box27677_13_gram15_checked : box27677_13_gram15.checkToFrom row27677Orientation.signs (fun _ => false) box27677_13_gram11_right = true :=
  Tree.checkToFrom_close_eq box27677_13_gram15_run (by decide +kernel)

def box27677_13_gram11 : Tree 12 := .split 0 0x0 3 4 (109994842291820) box27677_13_gram12 box27677_13_gram15
private theorem box27677_13_gram11_checked : box27677_13_gram11.checkToFrom row27677Orientation.signs (fun _ => false) box27677_13_gram9_right = true :=
  Tree.checkToFrom_split_eq box27677_13_gram11_run box27677_13_gram11_left_eq box27677_13_gram11_right_eq box27677_13_gram12_checked box27677_13_gram15_checked

def box27677_13_gram9 : Tree 12 := .split 16 0xb1749742213092b7b2a7a2877194524397429240324091438742843292314031 1 7 (-59587954225310) box27677_13_gram10 box27677_13_gram11
private theorem box27677_13_gram9_checked : box27677_13_gram9.checkToFrom row27677Orientation.signs (fun _ => false) box27677_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box27677_13_gram9_run box27677_13_gram9_left_eq box27677_13_gram9_right_eq box27677_13_gram10_checked box27677_13_gram11_checked

def box27677_13_gram5 : Tree 12 := .split 0 0x0 3 4 (90201813583070) box27677_13_gram6 box27677_13_gram9
private theorem box27677_13_gram5_checked : box27677_13_gram5.checkToFrom row27677Orientation.signs (fun _ => false) box27677_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box27677_13_gram5_run box27677_13_gram5_left_eq box27677_13_gram5_right_eq box27677_13_gram6_checked box27677_13_gram9_checked

def box27677_13_gram1 : Tree 12 := .split 4 0x9230213091433240 1 7 (-97036024737693) box27677_13_gram2 box27677_13_gram5
private theorem box27677_13_gram1_checked : box27677_13_gram1.checkToFrom row27677Orientation.signs (fun _ => false) box27677_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box27677_13_gram1_run box27677_13_gram1_left_eq box27677_13_gram1_right_eq box27677_13_gram2_checked box27677_13_gram5_checked

private theorem box27677_13_gram16_run : box27677_13_gram0_right.bind (run row27677Orientation.signs 0 0x0) = box27677_13_gram0_right :=
  run_from_zero row27677Orientation.signs 0 box27677_13_gram0_right

private def box27677_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_13_gram0_right 0 0 1 7 (-97036024737693) false).map Grid.toRows)
private def box27677_13_gram16_left : Option (Grid 12) := box27677_13_gram16_leftRows.map Grid.ofRows
private theorem box27677_13_gram16_left_eq : splitChild? row27677Orientation.signs box27677_13_gram0_right 0 0 1 7 (-97036024737693) false = box27677_13_gram16_left := by decide +kernel

private def box27677_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_13_gram0_right 0 0 1 7 (-97036024737693) true).map Grid.toRows)
private def box27677_13_gram16_right : Option (Grid 12) := box27677_13_gram16_rightRows.map Grid.ofRows
private theorem box27677_13_gram16_right_eq : splitChild? row27677Orientation.signs box27677_13_gram0_right 0 0 1 7 (-97036024737693) true = box27677_13_gram16_right := by decide +kernel

private def box27677_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_13_gram16_left.bind (run row27677Orientation.signs 2 0xb2767681))).map Grid.toRows)
private def box27677_13_gram17_run0 : Option (Grid 12) := box27677_13_gram17_run0Rows.map Grid.ofRows
private theorem box27677_13_gram17_run0_eq : (box27677_13_gram16_left.bind (run row27677Orientation.signs 2 0xb2767681)) = box27677_13_gram17_run0 := by decide +kernel

private theorem box27677_13_gram17_run : box27677_13_gram16_left.bind (run row27677Orientation.signs 2 0xb2767681) = box27677_13_gram17_run0 :=
  box27677_13_gram17_run0_eq

private def box27677_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_13_gram17_run0 0 0 3 4 (169373928418072) false).map Grid.toRows)
private def box27677_13_gram17_left : Option (Grid 12) := box27677_13_gram17_leftRows.map Grid.ofRows
private theorem box27677_13_gram17_left_eq : splitChild? row27677Orientation.signs box27677_13_gram17_run0 0 0 3 4 (169373928418072) false = box27677_13_gram17_left := by decide +kernel

private def box27677_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_13_gram17_run0 0 0 3 4 (169373928418072) true).map Grid.toRows)
private def box27677_13_gram17_right : Option (Grid 12) := box27677_13_gram17_rightRows.map Grid.ofRows
private theorem box27677_13_gram17_right_eq : splitChild? row27677Orientation.signs box27677_13_gram17_run0 0 0 3 4 (169373928418072) true = box27677_13_gram17_right := by decide +kernel

private def box27677_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_13_gram17_left.bind (run row27677Orientation.signs 14 0x10949174974292409231423192302130927497413240914091434031))).map Grid.toRows)
private def box27677_13_gram18_run0 : Option (Grid 12) := box27677_13_gram18_run0Rows.map Grid.ofRows
private theorem box27677_13_gram18_run0_eq : (box27677_13_gram17_left.bind (run row27677Orientation.signs 14 0x10949174974292409231423192302130927497413240914091434031)) = box27677_13_gram18_run0 := by decide +kernel

private theorem box27677_13_gram18_run : box27677_13_gram17_left.bind (run row27677Orientation.signs 14 0x10949174974292409231423192302130927497413240914091434031) = box27677_13_gram18_run0 :=
  box27677_13_gram18_run0_eq

def box27677_13_gram18 : Tree 12 := .close 14 0x10949174974292409231423192302130927497413240914091434031
private theorem box27677_13_gram18_checked : box27677_13_gram18.checkToFrom row27677Orientation.signs (fun _ => false) box27677_13_gram17_left = true :=
  Tree.checkToFrom_close_eq box27677_13_gram18_run (by decide +kernel)

private def box27677_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_13_gram17_right.bind (run row27677Orientation.signs 29 0x43b9b4a2b3727342a47173414231432121303210a287218721848493a18271828432423187219840213032102187218480728742843270414031))).map Grid.toRows)
private def box27677_13_gram19_run0 : Option (Grid 12) := box27677_13_gram19_run0Rows.map Grid.ofRows
private theorem box27677_13_gram19_run0_eq : (box27677_13_gram17_right.bind (run row27677Orientation.signs 29 0x43b9b4a2b3727342a47173414231432121303210a287218721848493a18271828432423187219840213032102187218480728742843270414031)) = box27677_13_gram19_run0 := by decide +kernel

private theorem box27677_13_gram19_run : box27677_13_gram17_right.bind (run row27677Orientation.signs 29 0x43b9b4a2b3727342a47173414231432121303210a287218721848493a18271828432423187219840213032102187218480728742843270414031) = box27677_13_gram19_run0 :=
  box27677_13_gram19_run0_eq

def box27677_13_gram19 : Tree 12 := .close 29 0x43b9b4a2b3727342a47173414231432121303210a287218721848493a18271828432423187219840213032102187218480728742843270414031
private theorem box27677_13_gram19_checked : box27677_13_gram19.checkToFrom row27677Orientation.signs (fun _ => false) box27677_13_gram17_right = true :=
  Tree.checkToFrom_close_eq box27677_13_gram19_run (by decide +kernel)

def box27677_13_gram17 : Tree 12 := .split 2 0xb2767681 3 4 (169373928418072) box27677_13_gram18 box27677_13_gram19
private theorem box27677_13_gram17_checked : box27677_13_gram17.checkToFrom row27677Orientation.signs (fun _ => false) box27677_13_gram16_left = true :=
  Tree.checkToFrom_split_eq box27677_13_gram17_run box27677_13_gram17_left_eq box27677_13_gram17_right_eq box27677_13_gram18_checked box27677_13_gram19_checked

private theorem box27677_13_gram20_run : box27677_13_gram16_right.bind (run row27677Orientation.signs 0 0x0) = box27677_13_gram16_right :=
  run_from_zero row27677Orientation.signs 0 box27677_13_gram16_right

private def box27677_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_13_gram16_right 0 0 3 4 (169373928418072) false).map Grid.toRows)
private def box27677_13_gram20_left : Option (Grid 12) := box27677_13_gram20_leftRows.map Grid.ofRows
private theorem box27677_13_gram20_left_eq : splitChild? row27677Orientation.signs box27677_13_gram16_right 0 0 3 4 (169373928418072) false = box27677_13_gram20_left := by decide +kernel

private def box27677_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_13_gram16_right 0 0 3 4 (169373928418072) true).map Grid.toRows)
private def box27677_13_gram20_right : Option (Grid 12) := box27677_13_gram20_rightRows.map Grid.ofRows
private theorem box27677_13_gram20_right_eq : splitChild? row27677Orientation.signs box27677_13_gram16_right 0 0 3 4 (169373928418072) true = box27677_13_gram20_right := by decide +kernel

private def box27677_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_13_gram20_left.bind (run row27677Orientation.signs 32 0x4392324192402130321092b7219491439043974242314031432192402130321092b7b2a7a28721949742874284324231213092b7b2a7a2879742874284329240324092314231923021303240914091434031))).map Grid.toRows)
private def box27677_13_gram21_run0 : Option (Grid 12) := box27677_13_gram21_run0Rows.map Grid.ofRows
private theorem box27677_13_gram21_run0_eq : (box27677_13_gram20_left.bind (run row27677Orientation.signs 32 0x4392324192402130321092b7219491439043974242314031432192402130321092b7b2a7a28721949742874284324231213092b7b2a7a2879742874284329240324092314231923021303240914091434031)) = box27677_13_gram21_run0 := by decide +kernel

private def box27677_13_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_13_gram21_run0.bind (run row27677Orientation.signs 9 0x4392324192402130321092b7219491439043))).map Grid.toRows)
private def box27677_13_gram21_run32 : Option (Grid 12) := box27677_13_gram21_run32Rows.map Grid.ofRows
private theorem box27677_13_gram21_run32_eq : (box27677_13_gram21_run0.bind (run row27677Orientation.signs 9 0x4392324192402130321092b7219491439043)) = box27677_13_gram21_run32 := by decide +kernel

private theorem box27677_13_gram21_run : box27677_13_gram20_left.bind (run row27677Orientation.signs 41 0x4392324192402130321092b7219491439043974242314031432192402130321092b7b2a7a28721949742874284324231213092b7b2a7a2879742874284329240324092314231923021303240914091434031) = box27677_13_gram21_run32 :=
  run_from_eq row27677Orientation.signs 32 9 0x4392324192402130321092b7219491439043974242314031432192402130321092b7b2a7a28721949742874284324231213092b7b2a7a2879742874284329240324092314231923021303240914091434031 box27677_13_gram21_run0_eq (box27677_13_gram21_run32_eq)

def box27677_13_gram21 : Tree 12 := .close 41 0x4392324192402130321092b7219491439043974242314031432192402130321092b7b2a7a28721949742874284324231213092b7b2a7a2879742874284329240324092314231923021303240914091434031
private theorem box27677_13_gram21_checked : box27677_13_gram21.checkToFrom row27677Orientation.signs (fun _ => false) box27677_13_gram20_left = true :=
  Tree.checkToFrom_close_eq box27677_13_gram21_run (by decide +kernel)

private def box27677_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_13_gram20_right.bind (run row27677Orientation.signs 26 0x10323241213032102184849384324231432121303210218484938432423198402130321021848432803221303210218484324031))).map Grid.toRows)
private def box27677_13_gram22_run0 : Option (Grid 12) := box27677_13_gram22_run0Rows.map Grid.ofRows
private theorem box27677_13_gram22_run0_eq : (box27677_13_gram20_right.bind (run row27677Orientation.signs 26 0x10323241213032102184849384324231432121303210218484938432423198402130321021848432803221303210218484324031)) = box27677_13_gram22_run0 := by decide +kernel

private theorem box27677_13_gram22_run : box27677_13_gram20_right.bind (run row27677Orientation.signs 26 0x10323241213032102184849384324231432121303210218484938432423198402130321021848432803221303210218484324031) = box27677_13_gram22_run0 :=
  box27677_13_gram22_run0_eq

def box27677_13_gram22 : Tree 12 := .close 26 0x10323241213032102184849384324231432121303210218484938432423198402130321021848432803221303210218484324031
private theorem box27677_13_gram22_checked : box27677_13_gram22.checkToFrom row27677Orientation.signs (fun _ => false) box27677_13_gram20_right = true :=
  Tree.checkToFrom_close_eq box27677_13_gram22_run (by decide +kernel)

def box27677_13_gram20 : Tree 12 := .split 0 0x0 3 4 (169373928418072) box27677_13_gram21 box27677_13_gram22
private theorem box27677_13_gram20_checked : box27677_13_gram20.checkToFrom row27677Orientation.signs (fun _ => false) box27677_13_gram16_right = true :=
  Tree.checkToFrom_split_eq box27677_13_gram20_run box27677_13_gram20_left_eq box27677_13_gram20_right_eq box27677_13_gram21_checked box27677_13_gram22_checked

def box27677_13_gram16 : Tree 12 := .split 0 0x0 1 7 (-97036024737693) box27677_13_gram17 box27677_13_gram20
private theorem box27677_13_gram16_checked : box27677_13_gram16.checkToFrom row27677Orientation.signs (fun _ => false) box27677_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box27677_13_gram16_run box27677_13_gram16_left_eq box27677_13_gram16_right_eq box27677_13_gram17_checked box27677_13_gram20_checked

def box27677_13_gram0 : Tree 12 := .split 5 0x21307182847243903280 3 4 (129787871000571) box27677_13_gram1 box27677_13_gram16
private theorem box27677_13_gram0_checked : box27677_13_gram0.checkToFrom row27677Orientation.signs (fun _ => false) box27677_13_start = true :=
  Tree.checkToFrom_split_eq box27677_13_gram0_run box27677_13_gram0_left_eq box27677_13_gram0_right_eq box27677_13_gram1_checked box27677_13_gram16_checked

def box27677_13 : CoherenceTree 12 := .box box27677_13_gram0

theorem box27677_13_checked : box27677_13.withAngles row27677Pattern row27677Orientation.signs row27677Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27677Pattern) (s := row27677Orientation.signs) (cuts := row27677Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27677_13_gram0)
    box27677_13_start_eq box27677_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
