module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27677Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27677Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27677 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27677_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27677Pattern row27677Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box27677_12_start : Option (Grid 12) := box27677_12_startRows.map Grid.ofRows
private theorem box27677_12_start_eq : (some (angleStart row27677Pattern row27677Cuts (208221114021707, 208590549928640))) = box27677_12_start := by decide +kernel

private def box27677_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_12_start.bind (run row27677Orientation.signs 5 0x21307182847243903280))).map Grid.toRows)
private def box27677_12_gram0_run0 : Option (Grid 12) := box27677_12_gram0_run0Rows.map Grid.ofRows
private theorem box27677_12_gram0_run0_eq : (box27677_12_start.bind (run row27677Orientation.signs 5 0x21307182847243903280)) = box27677_12_gram0_run0 := by decide +kernel

private theorem box27677_12_gram0_run : box27677_12_start.bind (run row27677Orientation.signs 5 0x21307182847243903280) = box27677_12_gram0_run0 :=
  box27677_12_gram0_run0_eq

private def box27677_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_12_gram0_run0 0 0 3 4 (129216384023913) false).map Grid.toRows)
private def box27677_12_gram0_left : Option (Grid 12) := box27677_12_gram0_leftRows.map Grid.ofRows
private theorem box27677_12_gram0_left_eq : splitChild? row27677Orientation.signs box27677_12_gram0_run0 0 0 3 4 (129216384023913) false = box27677_12_gram0_left := by decide +kernel

private def box27677_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_12_gram0_run0 0 0 3 4 (129216384023913) true).map Grid.toRows)
private def box27677_12_gram0_right : Option (Grid 12) := box27677_12_gram0_rightRows.map Grid.ofRows
private theorem box27677_12_gram0_right_eq : splitChild? row27677Orientation.signs box27677_12_gram0_run0 0 0 3 4 (129216384023913) true = box27677_12_gram0_right := by decide +kernel

private def box27677_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_12_gram0_left.bind (run row27677Orientation.signs 4 0x9230213091433240))).map Grid.toRows)
private def box27677_12_gram1_run0 : Option (Grid 12) := box27677_12_gram1_run0Rows.map Grid.ofRows
private theorem box27677_12_gram1_run0_eq : (box27677_12_gram0_left.bind (run row27677Orientation.signs 4 0x9230213091433240)) = box27677_12_gram1_run0 := by decide +kernel

private theorem box27677_12_gram1_run : box27677_12_gram0_left.bind (run row27677Orientation.signs 4 0x9230213091433240) = box27677_12_gram1_run0 :=
  box27677_12_gram1_run0_eq

private def box27677_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_12_gram1_run0 0 0 1 7 (-97601671091274) false).map Grid.toRows)
private def box27677_12_gram1_left : Option (Grid 12) := box27677_12_gram1_leftRows.map Grid.ofRows
private theorem box27677_12_gram1_left_eq : splitChild? row27677Orientation.signs box27677_12_gram1_run0 0 0 1 7 (-97601671091274) false = box27677_12_gram1_left := by decide +kernel

private def box27677_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_12_gram1_run0 0 0 1 7 (-97601671091274) true).map Grid.toRows)
private def box27677_12_gram1_right : Option (Grid 12) := box27677_12_gram1_rightRows.map Grid.ofRows
private theorem box27677_12_gram1_right_eq : splitChild? row27677Orientation.signs box27677_12_gram1_run0 0 0 1 7 (-97601671091274) true = box27677_12_gram1_right := by decide +kernel

private theorem box27677_12_gram2_run : box27677_12_gram1_left.bind (run row27677Orientation.signs 0 0x0) = box27677_12_gram1_left :=
  run_from_zero row27677Orientation.signs 0 box27677_12_gram1_left

private def box27677_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_12_gram1_left 0 0 3 4 (89529301071550) false).map Grid.toRows)
private def box27677_12_gram2_left : Option (Grid 12) := box27677_12_gram2_leftRows.map Grid.ofRows
private theorem box27677_12_gram2_left_eq : splitChild? row27677Orientation.signs box27677_12_gram1_left 0 0 3 4 (89529301071550) false = box27677_12_gram2_left := by decide +kernel

private def box27677_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_12_gram1_left 0 0 3 4 (89529301071550) true).map Grid.toRows)
private def box27677_12_gram2_right : Option (Grid 12) := box27677_12_gram2_rightRows.map Grid.ofRows
private theorem box27677_12_gram2_right_eq : splitChild? row27677Orientation.signs box27677_12_gram1_left 0 0 3 4 (89529301071550) true = box27677_12_gram2_right := by decide +kernel

private def box27677_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_12_gram2_left.bind (run row27677Orientation.signs 5 0x20755243754154313240))).map Grid.toRows)
private def box27677_12_gram3_run0 : Option (Grid 12) := box27677_12_gram3_run0Rows.map Grid.ofRows
private theorem box27677_12_gram3_run0_eq : (box27677_12_gram2_left.bind (run row27677Orientation.signs 5 0x20755243754154313240)) = box27677_12_gram3_run0 := by decide +kernel

private theorem box27677_12_gram3_run : box27677_12_gram2_left.bind (run row27677Orientation.signs 5 0x20755243754154313240) = box27677_12_gram3_run0 :=
  box27677_12_gram3_run0_eq

def box27677_12_gram3 : Tree 12 := .close 5 0x20755243754154313240
private theorem box27677_12_gram3_checked : box27677_12_gram3.checkToFrom row27677Orientation.signs (fun _ => false) box27677_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box27677_12_gram3_run (by decide +kernel)

private def box27677_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_12_gram2_right.bind (run row27677Orientation.signs 5 0x91749742924092314031))).map Grid.toRows)
private def box27677_12_gram4_run0 : Option (Grid 12) := box27677_12_gram4_run0Rows.map Grid.ofRows
private theorem box27677_12_gram4_run0_eq : (box27677_12_gram2_right.bind (run row27677Orientation.signs 5 0x91749742924092314031)) = box27677_12_gram4_run0 := by decide +kernel

private theorem box27677_12_gram4_run : box27677_12_gram2_right.bind (run row27677Orientation.signs 5 0x91749742924092314031) = box27677_12_gram4_run0 :=
  box27677_12_gram4_run0_eq

def box27677_12_gram4 : Tree 12 := .close 5 0x91749742924092314031
private theorem box27677_12_gram4_checked : box27677_12_gram4.checkToFrom row27677Orientation.signs (fun _ => false) box27677_12_gram2_right = true :=
  Tree.checkToFrom_close_eq box27677_12_gram4_run (by decide +kernel)

def box27677_12_gram2 : Tree 12 := .split 0 0x0 3 4 (89529301071550) box27677_12_gram3 box27677_12_gram4
private theorem box27677_12_gram2_checked : box27677_12_gram2.checkToFrom row27677Orientation.signs (fun _ => false) box27677_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box27677_12_gram2_run box27677_12_gram2_left_eq box27677_12_gram2_right_eq box27677_12_gram3_checked box27677_12_gram4_checked

private theorem box27677_12_gram5_run : box27677_12_gram1_right.bind (run row27677Orientation.signs 0 0x0) = box27677_12_gram1_right :=
  run_from_zero row27677Orientation.signs 0 box27677_12_gram1_right

private def box27677_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_12_gram1_right 0 0 3 4 (89529301071550) false).map Grid.toRows)
private def box27677_12_gram5_left : Option (Grid 12) := box27677_12_gram5_leftRows.map Grid.ofRows
private theorem box27677_12_gram5_left_eq : splitChild? row27677Orientation.signs box27677_12_gram1_right 0 0 3 4 (89529301071550) false = box27677_12_gram5_left := by decide +kernel

private def box27677_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_12_gram1_right 0 0 3 4 (89529301071550) true).map Grid.toRows)
private def box27677_12_gram5_right : Option (Grid 12) := box27677_12_gram5_rightRows.map Grid.ofRows
private theorem box27677_12_gram5_right_eq : splitChild? row27677Orientation.signs box27677_12_gram1_right 0 0 3 4 (89529301071550) true = box27677_12_gram5_right := by decide +kernel

private def box27677_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_12_gram5_left.bind (run row27677Orientation.signs 28 0xb17492b7b27571945243974171949143974243909240324092b7b27590439742974140314390924092435243914390435431923140313240))).map Grid.toRows)
private def box27677_12_gram6_run0 : Option (Grid 12) := box27677_12_gram6_run0Rows.map Grid.ofRows
private theorem box27677_12_gram6_run0_eq : (box27677_12_gram5_left.bind (run row27677Orientation.signs 28 0xb17492b7b27571945243974171949143974243909240324092b7b27590439742974140314390924092435243914390435431923140313240)) = box27677_12_gram6_run0 := by decide +kernel

private theorem box27677_12_gram6_run : box27677_12_gram5_left.bind (run row27677Orientation.signs 28 0xb17492b7b27571945243974171949143974243909240324092b7b27590439742974140314390924092435243914390435431923140313240) = box27677_12_gram6_run0 :=
  box27677_12_gram6_run0_eq

private def box27677_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_12_gram6_run0 0 0 1 7 (-50534306667668) false).map Grid.toRows)
private def box27677_12_gram6_left : Option (Grid 12) := box27677_12_gram6_leftRows.map Grid.ofRows
private theorem box27677_12_gram6_left_eq : splitChild? row27677Orientation.signs box27677_12_gram6_run0 0 0 1 7 (-50534306667668) false = box27677_12_gram6_left := by decide +kernel

private def box27677_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_12_gram6_run0 0 0 1 7 (-50534306667668) true).map Grid.toRows)
private def box27677_12_gram6_right : Option (Grid 12) := box27677_12_gram6_rightRows.map Grid.ofRows
private theorem box27677_12_gram6_right_eq : splitChild? row27677Orientation.signs box27677_12_gram6_run0 0 0 1 7 (-50534306667668) true = box27677_12_gram6_right := by decide +kernel

private def box27677_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_12_gram6_left.bind (run row27677Orientation.signs 1 0x9174))).map Grid.toRows)
private def box27677_12_gram7_run0 : Option (Grid 12) := box27677_12_gram7_run0Rows.map Grid.ofRows
private theorem box27677_12_gram7_run0_eq : (box27677_12_gram6_left.bind (run row27677Orientation.signs 1 0x9174)) = box27677_12_gram7_run0 := by decide +kernel

private theorem box27677_12_gram7_run : box27677_12_gram6_left.bind (run row27677Orientation.signs 1 0x9174) = box27677_12_gram7_run0 :=
  box27677_12_gram7_run0_eq

def box27677_12_gram7 : Tree 12 := .close 1 0x9174
private theorem box27677_12_gram7_checked : box27677_12_gram7.checkToFrom row27677Orientation.signs (fun _ => false) box27677_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box27677_12_gram7_run (by decide +kernel)

private def box27677_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_12_gram6_right.bind (run row27677Orientation.signs 9 0x429092b7b294b473b2539742b37197417341))).map Grid.toRows)
private def box27677_12_gram8_run0 : Option (Grid 12) := box27677_12_gram8_run0Rows.map Grid.ofRows
private theorem box27677_12_gram8_run0_eq : (box27677_12_gram6_right.bind (run row27677Orientation.signs 9 0x429092b7b294b473b2539742b37197417341)) = box27677_12_gram8_run0 := by decide +kernel

private theorem box27677_12_gram8_run : box27677_12_gram6_right.bind (run row27677Orientation.signs 9 0x429092b7b294b473b2539742b37197417341) = box27677_12_gram8_run0 :=
  box27677_12_gram8_run0_eq

def box27677_12_gram8 : Tree 12 := .close 9 0x429092b7b294b473b2539742b37197417341
private theorem box27677_12_gram8_checked : box27677_12_gram8.checkToFrom row27677Orientation.signs (fun _ => false) box27677_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box27677_12_gram8_run (by decide +kernel)

def box27677_12_gram6 : Tree 12 := .split 28 0xb17492b7b27571945243974171949143974243909240324092b7b27590439742974140314390924092435243914390435431923140313240 1 7 (-50534306667668) box27677_12_gram7 box27677_12_gram8
private theorem box27677_12_gram6_checked : box27677_12_gram6.checkToFrom row27677Orientation.signs (fun _ => false) box27677_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box27677_12_gram6_run box27677_12_gram6_left_eq box27677_12_gram6_right_eq box27677_12_gram7_checked box27677_12_gram8_checked

private def box27677_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_12_gram5_right.bind (run row27677Orientation.signs 16 0xb174974292b77194974292b7b2a7a28797428721213092403240914392314031))).map Grid.toRows)
private def box27677_12_gram9_run0 : Option (Grid 12) := box27677_12_gram9_run0Rows.map Grid.ofRows
private theorem box27677_12_gram9_run0_eq : (box27677_12_gram5_right.bind (run row27677Orientation.signs 16 0xb174974292b77194974292b7b2a7a28797428721213092403240914392314031)) = box27677_12_gram9_run0 := by decide +kernel

private theorem box27677_12_gram9_run : box27677_12_gram5_right.bind (run row27677Orientation.signs 16 0xb174974292b77194974292b7b2a7a28797428721213092403240914392314031) = box27677_12_gram9_run0 :=
  box27677_12_gram9_run0_eq

private def box27677_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_12_gram9_run0 0 0 1 7 (-57868827994345) false).map Grid.toRows)
private def box27677_12_gram9_left : Option (Grid 12) := box27677_12_gram9_leftRows.map Grid.ofRows
private theorem box27677_12_gram9_left_eq : splitChild? row27677Orientation.signs box27677_12_gram9_run0 0 0 1 7 (-57868827994345) false = box27677_12_gram9_left := by decide +kernel

private def box27677_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_12_gram9_run0 0 0 1 7 (-57868827994345) true).map Grid.toRows)
private def box27677_12_gram9_right : Option (Grid 12) := box27677_12_gram9_rightRows.map Grid.ofRows
private theorem box27677_12_gram9_right_eq : splitChild? row27677Orientation.signs box27677_12_gram9_run0 0 0 1 7 (-57868827994345) true = box27677_12_gram9_right := by decide +kernel

private def box27677_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_12_gram9_left.bind (run row27677Orientation.signs 11 0x2190912092b7219492749174b2535243b37197417341))).map Grid.toRows)
private def box27677_12_gram10_run0 : Option (Grid 12) := box27677_12_gram10_run0Rows.map Grid.ofRows
private theorem box27677_12_gram10_run0_eq : (box27677_12_gram9_left.bind (run row27677Orientation.signs 11 0x2190912092b7219492749174b2535243b37197417341)) = box27677_12_gram10_run0 := by decide +kernel

private theorem box27677_12_gram10_run : box27677_12_gram9_left.bind (run row27677Orientation.signs 11 0x2190912092b7219492749174b2535243b37197417341) = box27677_12_gram10_run0 :=
  box27677_12_gram10_run0_eq

def box27677_12_gram10 : Tree 12 := .close 11 0x2190912092b7219492749174b2535243b37197417341
private theorem box27677_12_gram10_checked : box27677_12_gram10.checkToFrom row27677Orientation.signs (fun _ => false) box27677_12_gram9_left = true :=
  Tree.checkToFrom_close_eq box27677_12_gram10_run (by decide +kernel)

private def box27677_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_12_gram9_right.bind (run row27677Orientation.signs 1 0xb174))).map Grid.toRows)
private def box27677_12_gram11_run0 : Option (Grid 12) := box27677_12_gram11_run0Rows.map Grid.ofRows
private theorem box27677_12_gram11_run0_eq : (box27677_12_gram9_right.bind (run row27677Orientation.signs 1 0xb174)) = box27677_12_gram11_run0 := by decide +kernel

private theorem box27677_12_gram11_run : box27677_12_gram9_right.bind (run row27677Orientation.signs 1 0xb174) = box27677_12_gram11_run0 :=
  box27677_12_gram11_run0_eq

private def box27677_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_12_gram11_run0 0 0 3 4 (109372842547731) false).map Grid.toRows)
private def box27677_12_gram11_left : Option (Grid 12) := box27677_12_gram11_leftRows.map Grid.ofRows
private theorem box27677_12_gram11_left_eq : splitChild? row27677Orientation.signs box27677_12_gram11_run0 0 0 3 4 (109372842547731) false = box27677_12_gram11_left := by decide +kernel

private def box27677_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_12_gram11_run0 0 0 3 4 (109372842547731) true).map Grid.toRows)
private def box27677_12_gram11_right : Option (Grid 12) := box27677_12_gram11_rightRows.map Grid.ofRows
private theorem box27677_12_gram11_right_eq : splitChild? row27677Orientation.signs box27677_12_gram11_run0 0 0 3 4 (109372842547731) true = box27677_12_gram11_right := by decide +kernel

private def box27677_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_12_gram11_left.bind (run row27677Orientation.signs 29 0x439232414290924092b7b294974290424231213092b7b253974297419240324092b7b394b4735273b253524391437342b3717341543140313240))).map Grid.toRows)
private def box27677_12_gram12_run0 : Option (Grid 12) := box27677_12_gram12_run0Rows.map Grid.ofRows
private theorem box27677_12_gram12_run0_eq : (box27677_12_gram11_left.bind (run row27677Orientation.signs 29 0x439232414290924092b7b294974290424231213092b7b253974297419240324092b7b394b4735273b253524391437342b3717341543140313240)) = box27677_12_gram12_run0 := by decide +kernel

private theorem box27677_12_gram12_run : box27677_12_gram11_left.bind (run row27677Orientation.signs 29 0x439232414290924092b7b294974290424231213092b7b253974297419240324092b7b394b4735273b253524391437342b3717341543140313240) = box27677_12_gram12_run0 :=
  box27677_12_gram12_run0_eq

def box27677_12_gram12 : Tree 12 := .close 29 0x439232414290924092b7b294974290424231213092b7b253974297419240324092b7b394b4735273b253524391437342b3717341543140313240
private theorem box27677_12_gram12_checked : box27677_12_gram12.checkToFrom row27677Orientation.signs (fun _ => false) box27677_12_gram11_left = true :=
  Tree.checkToFrom_close_eq box27677_12_gram12_run (by decide +kernel)

private def box27677_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_12_gram11_right.bind (run row27677Orientation.signs 31 0x21902130321092b7b2a7a2872194974290428732913242319240213092b79742734297414231924032402130321092b79143214390439742423140313240))).map Grid.toRows)
private def box27677_12_gram13_run0 : Option (Grid 12) := box27677_12_gram13_run0Rows.map Grid.ofRows
private theorem box27677_12_gram13_run0_eq : (box27677_12_gram11_right.bind (run row27677Orientation.signs 31 0x21902130321092b7b2a7a2872194974290428732913242319240213092b79742734297414231924032402130321092b79143214390439742423140313240)) = box27677_12_gram13_run0 := by decide +kernel

private theorem box27677_12_gram13_run : box27677_12_gram11_right.bind (run row27677Orientation.signs 31 0x21902130321092b7b2a7a2872194974290428732913242319240213092b79742734297414231924032402130321092b79143214390439742423140313240) = box27677_12_gram13_run0 :=
  box27677_12_gram13_run0_eq

def box27677_12_gram13 : Tree 12 := .close 31 0x21902130321092b7b2a7a2872194974290428732913242319240213092b79742734297414231924032402130321092b79143214390439742423140313240
private theorem box27677_12_gram13_checked : box27677_12_gram13.checkToFrom row27677Orientation.signs (fun _ => false) box27677_12_gram11_right = true :=
  Tree.checkToFrom_close_eq box27677_12_gram13_run (by decide +kernel)

def box27677_12_gram11 : Tree 12 := .split 1 0xb174 3 4 (109372842547731) box27677_12_gram12 box27677_12_gram13
private theorem box27677_12_gram11_checked : box27677_12_gram11.checkToFrom row27677Orientation.signs (fun _ => false) box27677_12_gram9_right = true :=
  Tree.checkToFrom_split_eq box27677_12_gram11_run box27677_12_gram11_left_eq box27677_12_gram11_right_eq box27677_12_gram12_checked box27677_12_gram13_checked

def box27677_12_gram9 : Tree 12 := .split 16 0xb174974292b77194974292b7b2a7a28797428721213092403240914392314031 1 7 (-57868827994345) box27677_12_gram10 box27677_12_gram11
private theorem box27677_12_gram9_checked : box27677_12_gram9.checkToFrom row27677Orientation.signs (fun _ => false) box27677_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box27677_12_gram9_run box27677_12_gram9_left_eq box27677_12_gram9_right_eq box27677_12_gram10_checked box27677_12_gram11_checked

def box27677_12_gram5 : Tree 12 := .split 0 0x0 3 4 (89529301071550) box27677_12_gram6 box27677_12_gram9
private theorem box27677_12_gram5_checked : box27677_12_gram5.checkToFrom row27677Orientation.signs (fun _ => false) box27677_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box27677_12_gram5_run box27677_12_gram5_left_eq box27677_12_gram5_right_eq box27677_12_gram6_checked box27677_12_gram9_checked

def box27677_12_gram1 : Tree 12 := .split 4 0x9230213091433240 1 7 (-97601671091274) box27677_12_gram2 box27677_12_gram5
private theorem box27677_12_gram1_checked : box27677_12_gram1.checkToFrom row27677Orientation.signs (fun _ => false) box27677_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box27677_12_gram1_run box27677_12_gram1_left_eq box27677_12_gram1_right_eq box27677_12_gram2_checked box27677_12_gram5_checked

private theorem box27677_12_gram14_run : box27677_12_gram0_right.bind (run row27677Orientation.signs 0 0x0) = box27677_12_gram0_right :=
  run_from_zero row27677Orientation.signs 0 box27677_12_gram0_right

private def box27677_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_12_gram0_right 0 0 1 7 (-97601671091274) false).map Grid.toRows)
private def box27677_12_gram14_left : Option (Grid 12) := box27677_12_gram14_leftRows.map Grid.ofRows
private theorem box27677_12_gram14_left_eq : splitChild? row27677Orientation.signs box27677_12_gram0_right 0 0 1 7 (-97601671091274) false = box27677_12_gram14_left := by decide +kernel

private def box27677_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_12_gram0_right 0 0 1 7 (-97601671091274) true).map Grid.toRows)
private def box27677_12_gram14_right : Option (Grid 12) := box27677_12_gram14_rightRows.map Grid.ofRows
private theorem box27677_12_gram14_right_eq : splitChild? row27677Orientation.signs box27677_12_gram0_right 0 0 1 7 (-97601671091274) true = box27677_12_gram14_right := by decide +kernel

private def box27677_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_12_gram14_left.bind (run row27677Orientation.signs 2 0xb2767681))).map Grid.toRows)
private def box27677_12_gram15_run0 : Option (Grid 12) := box27677_12_gram15_run0Rows.map Grid.ofRows
private theorem box27677_12_gram15_run0_eq : (box27677_12_gram14_left.bind (run row27677Orientation.signs 2 0xb2767681)) = box27677_12_gram15_run0 := by decide +kernel

private theorem box27677_12_gram15_run : box27677_12_gram14_left.bind (run row27677Orientation.signs 2 0xb2767681) = box27677_12_gram15_run0 :=
  box27677_12_gram15_run0_eq

private def box27677_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_12_gram15_run0 0 0 3 4 (168903466976276) false).map Grid.toRows)
private def box27677_12_gram15_left : Option (Grid 12) := box27677_12_gram15_leftRows.map Grid.ofRows
private theorem box27677_12_gram15_left_eq : splitChild? row27677Orientation.signs box27677_12_gram15_run0 0 0 3 4 (168903466976276) false = box27677_12_gram15_left := by decide +kernel

private def box27677_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_12_gram15_run0 0 0 3 4 (168903466976276) true).map Grid.toRows)
private def box27677_12_gram15_right : Option (Grid 12) := box27677_12_gram15_rightRows.map Grid.ofRows
private theorem box27677_12_gram15_right_eq : splitChild? row27677Orientation.signs box27677_12_gram15_run0 0 0 3 4 (168903466976276) true = box27677_12_gram15_right := by decide +kernel

private def box27677_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_12_gram15_left.bind (run row27677Orientation.signs 13 0x9174974292409274923142319230213097413240914091434031))).map Grid.toRows)
private def box27677_12_gram16_run0 : Option (Grid 12) := box27677_12_gram16_run0Rows.map Grid.ofRows
private theorem box27677_12_gram16_run0_eq : (box27677_12_gram15_left.bind (run row27677Orientation.signs 13 0x9174974292409274923142319230213097413240914091434031)) = box27677_12_gram16_run0 := by decide +kernel

private theorem box27677_12_gram16_run : box27677_12_gram15_left.bind (run row27677Orientation.signs 13 0x9174974292409274923142319230213097413240914091434031) = box27677_12_gram16_run0 :=
  box27677_12_gram16_run0_eq

def box27677_12_gram16 : Tree 12 := .close 13 0x9174974292409274923142319230213097413240914091434031
private theorem box27677_12_gram16_checked : box27677_12_gram16.checkToFrom row27677Orientation.signs (fun _ => false) box27677_12_gram15_left = true :=
  Tree.checkToFrom_close_eq box27677_12_gram16_run (by decide +kernel)

private def box27677_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_12_gram15_right.bind (run row27677Orientation.signs 29 0x43b9b4a2a472b372a471734132414231432121303210a28721848493a18271828432423198402130321021872184807287428042843270414031))).map Grid.toRows)
private def box27677_12_gram17_run0 : Option (Grid 12) := box27677_12_gram17_run0Rows.map Grid.ofRows
private theorem box27677_12_gram17_run0_eq : (box27677_12_gram15_right.bind (run row27677Orientation.signs 29 0x43b9b4a2a472b372a471734132414231432121303210a28721848493a18271828432423198402130321021872184807287428042843270414031)) = box27677_12_gram17_run0 := by decide +kernel

private theorem box27677_12_gram17_run : box27677_12_gram15_right.bind (run row27677Orientation.signs 29 0x43b9b4a2a472b372a471734132414231432121303210a28721848493a18271828432423198402130321021872184807287428042843270414031) = box27677_12_gram17_run0 :=
  box27677_12_gram17_run0_eq

def box27677_12_gram17 : Tree 12 := .close 29 0x43b9b4a2a472b372a471734132414231432121303210a28721848493a18271828432423198402130321021872184807287428042843270414031
private theorem box27677_12_gram17_checked : box27677_12_gram17.checkToFrom row27677Orientation.signs (fun _ => false) box27677_12_gram15_right = true :=
  Tree.checkToFrom_close_eq box27677_12_gram17_run (by decide +kernel)

def box27677_12_gram15 : Tree 12 := .split 2 0xb2767681 3 4 (168903466976276) box27677_12_gram16 box27677_12_gram17
private theorem box27677_12_gram15_checked : box27677_12_gram15.checkToFrom row27677Orientation.signs (fun _ => false) box27677_12_gram14_left = true :=
  Tree.checkToFrom_split_eq box27677_12_gram15_run box27677_12_gram15_left_eq box27677_12_gram15_right_eq box27677_12_gram16_checked box27677_12_gram17_checked

private theorem box27677_12_gram18_run : box27677_12_gram14_right.bind (run row27677Orientation.signs 0 0x0) = box27677_12_gram14_right :=
  run_from_zero row27677Orientation.signs 0 box27677_12_gram14_right

private def box27677_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_12_gram14_right 0 0 3 4 (168903466976276) false).map Grid.toRows)
private def box27677_12_gram18_left : Option (Grid 12) := box27677_12_gram18_leftRows.map Grid.ofRows
private theorem box27677_12_gram18_left_eq : splitChild? row27677Orientation.signs box27677_12_gram14_right 0 0 3 4 (168903466976276) false = box27677_12_gram18_left := by decide +kernel

private def box27677_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_12_gram14_right 0 0 3 4 (168903466976276) true).map Grid.toRows)
private def box27677_12_gram18_right : Option (Grid 12) := box27677_12_gram18_rightRows.map Grid.ofRows
private theorem box27677_12_gram18_right_eq : splitChild? row27677Orientation.signs box27677_12_gram14_right 0 0 3 4 (168903466976276) true = box27677_12_gram18_right := by decide +kernel

private def box27677_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_12_gram18_left.bind (run row27677Orientation.signs 28 0x409390424231403143212130321092b7219497424231213092b7b2a7a2879742874284329240324092314231923021303240914091434031))).map Grid.toRows)
private def box27677_12_gram19_run0 : Option (Grid 12) := box27677_12_gram19_run0Rows.map Grid.ofRows
private theorem box27677_12_gram19_run0_eq : (box27677_12_gram18_left.bind (run row27677Orientation.signs 28 0x409390424231403143212130321092b7219497424231213092b7b2a7a2879742874284329240324092314231923021303240914091434031)) = box27677_12_gram19_run0 := by decide +kernel

private theorem box27677_12_gram19_run : box27677_12_gram18_left.bind (run row27677Orientation.signs 28 0x409390424231403143212130321092b7219497424231213092b7b2a7a2879742874284329240324092314231923021303240914091434031) = box27677_12_gram19_run0 :=
  box27677_12_gram19_run0_eq

def box27677_12_gram19 : Tree 12 := .close 28 0x409390424231403143212130321092b7219497424231213092b7b2a7a2879742874284329240324092314231923021303240914091434031
private theorem box27677_12_gram19_checked : box27677_12_gram19.checkToFrom row27677Orientation.signs (fun _ => false) box27677_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box27677_12_gram19_run (by decide +kernel)

private def box27677_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_12_gram18_right.bind (run row27677Orientation.signs 26 0x10838142843280323241804142314031432121303210218484938432423198402130321021848432803221303210218484324031))).map Grid.toRows)
private def box27677_12_gram20_run0 : Option (Grid 12) := box27677_12_gram20_run0Rows.map Grid.ofRows
private theorem box27677_12_gram20_run0_eq : (box27677_12_gram18_right.bind (run row27677Orientation.signs 26 0x10838142843280323241804142314031432121303210218484938432423198402130321021848432803221303210218484324031)) = box27677_12_gram20_run0 := by decide +kernel

private theorem box27677_12_gram20_run : box27677_12_gram18_right.bind (run row27677Orientation.signs 26 0x10838142843280323241804142314031432121303210218484938432423198402130321021848432803221303210218484324031) = box27677_12_gram20_run0 :=
  box27677_12_gram20_run0_eq

def box27677_12_gram20 : Tree 12 := .close 26 0x10838142843280323241804142314031432121303210218484938432423198402130321021848432803221303210218484324031
private theorem box27677_12_gram20_checked : box27677_12_gram20.checkToFrom row27677Orientation.signs (fun _ => false) box27677_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box27677_12_gram20_run (by decide +kernel)

def box27677_12_gram18 : Tree 12 := .split 0 0x0 3 4 (168903466976276) box27677_12_gram19 box27677_12_gram20
private theorem box27677_12_gram18_checked : box27677_12_gram18.checkToFrom row27677Orientation.signs (fun _ => false) box27677_12_gram14_right = true :=
  Tree.checkToFrom_split_eq box27677_12_gram18_run box27677_12_gram18_left_eq box27677_12_gram18_right_eq box27677_12_gram19_checked box27677_12_gram20_checked

def box27677_12_gram14 : Tree 12 := .split 0 0x0 1 7 (-97601671091274) box27677_12_gram15 box27677_12_gram18
private theorem box27677_12_gram14_checked : box27677_12_gram14.checkToFrom row27677Orientation.signs (fun _ => false) box27677_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box27677_12_gram14_run box27677_12_gram14_left_eq box27677_12_gram14_right_eq box27677_12_gram15_checked box27677_12_gram18_checked

def box27677_12_gram0 : Tree 12 := .split 5 0x21307182847243903280 3 4 (129216384023913) box27677_12_gram1 box27677_12_gram14
private theorem box27677_12_gram0_checked : box27677_12_gram0.checkToFrom row27677Orientation.signs (fun _ => false) box27677_12_start = true :=
  Tree.checkToFrom_split_eq box27677_12_gram0_run box27677_12_gram0_left_eq box27677_12_gram0_right_eq box27677_12_gram1_checked box27677_12_gram14_checked

def box27677_12 : CoherenceTree 12 := .box box27677_12_gram0

theorem box27677_12_checked : box27677_12.withAngles row27677Pattern row27677Orientation.signs row27677Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27677Pattern) (s := row27677Orientation.signs) (cuts := row27677Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27677_12_gram0)
    box27677_12_start_eq box27677_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
