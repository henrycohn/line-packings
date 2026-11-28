module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27014Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27014Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27014 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27014_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27014Pattern row27014Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box27014_14_start : Option (Grid 12) := box27014_14_startRows.map Grid.ofRows
private theorem box27014_14_start_eq : (some (angleStart row27014Pattern row27014Cuts (208959985835573, 209329421742506))) = box27014_14_start := by decide +kernel

private def box27014_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_14_start.bind (run row27014Orientation.signs 5 0x215092b7b28761526052))).map Grid.toRows)
private def box27014_14_gram0_run0 : Option (Grid 12) := box27014_14_gram0_run0Rows.map Grid.ofRows
private theorem box27014_14_gram0_run0_eq : (box27014_14_start.bind (run row27014Orientation.signs 5 0x215092b7b28761526052)) = box27014_14_gram0_run0 := by decide +kernel

private theorem box27014_14_gram0_run : box27014_14_start.bind (run row27014Orientation.signs 5 0x215092b7b28761526052) = box27014_14_gram0_run0 :=
  box27014_14_gram0_run0_eq

private def box27014_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_14_gram0_run0 0 0 4 6 (-119053892000608) false).map Grid.toRows)
private def box27014_14_gram0_left : Option (Grid 12) := box27014_14_gram0_leftRows.map Grid.ofRows
private theorem box27014_14_gram0_left_eq : splitChild? row27014Orientation.signs box27014_14_gram0_run0 0 0 4 6 (-119053892000608) false = box27014_14_gram0_left := by decide +kernel

private def box27014_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_14_gram0_run0 0 0 4 6 (-119053892000608) true).map Grid.toRows)
private def box27014_14_gram0_right : Option (Grid 12) := box27014_14_gram0_rightRows.map Grid.ofRows
private theorem box27014_14_gram0_right_eq : splitChild? row27014Orientation.signs box27014_14_gram0_run0 0 0 4 6 (-119053892000608) true = box27014_14_gram0_right := by decide +kernel

private theorem box27014_14_gram1_run : box27014_14_gram0_left.bind (run row27014Orientation.signs 0 0x0) = box27014_14_gram0_left :=
  run_from_zero row27014Orientation.signs 0 box27014_14_gram0_left

private def box27014_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_14_gram0_left 0 0 0 6 (120085323094847) false).map Grid.toRows)
private def box27014_14_gram1_left : Option (Grid 12) := box27014_14_gram1_leftRows.map Grid.ofRows
private theorem box27014_14_gram1_left_eq : splitChild? row27014Orientation.signs box27014_14_gram0_left 0 0 0 6 (120085323094847) false = box27014_14_gram1_left := by decide +kernel

private def box27014_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_14_gram0_left 0 0 0 6 (120085323094847) true).map Grid.toRows)
private def box27014_14_gram1_right : Option (Grid 12) := box27014_14_gram1_rightRows.map Grid.ofRows
private theorem box27014_14_gram1_right_eq : splitChild? row27014Orientation.signs box27014_14_gram0_left 0 0 0 6 (120085323094847) true = box27014_14_gram1_right := by decide +kernel

private theorem box27014_14_gram2_run : box27014_14_gram1_left.bind (run row27014Orientation.signs 0 0x0) = box27014_14_gram1_left :=
  run_from_zero row27014Orientation.signs 0 box27014_14_gram1_left

private def box27014_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_14_gram1_left 0 0 4 6 (-164191656871557) false).map Grid.toRows)
private def box27014_14_gram2_left : Option (Grid 12) := box27014_14_gram2_leftRows.map Grid.ofRows
private theorem box27014_14_gram2_left_eq : splitChild? row27014Orientation.signs box27014_14_gram1_left 0 0 4 6 (-164191656871557) false = box27014_14_gram2_left := by decide +kernel

private def box27014_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_14_gram1_left 0 0 4 6 (-164191656871557) true).map Grid.toRows)
private def box27014_14_gram2_right : Option (Grid 12) := box27014_14_gram2_rightRows.map Grid.ofRows
private theorem box27014_14_gram2_right_eq : splitChild? row27014Orientation.signs box27014_14_gram1_left 0 0 4 6 (-164191656871557) true = box27014_14_gram2_right := by decide +kernel

private def box27014_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_14_gram2_left.bind (run row27014Orientation.signs 1 0x6394))).map Grid.toRows)
private def box27014_14_gram3_run0 : Option (Grid 12) := box27014_14_gram3_run0Rows.map Grid.ofRows
private theorem box27014_14_gram3_run0_eq : (box27014_14_gram2_left.bind (run row27014Orientation.signs 1 0x6394)) = box27014_14_gram3_run0 := by decide +kernel

private theorem box27014_14_gram3_run : box27014_14_gram2_left.bind (run row27014Orientation.signs 1 0x6394) = box27014_14_gram3_run0 :=
  box27014_14_gram3_run0_eq

private def box27014_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_14_gram3_run0 0 0 0 6 (80626329839070) false).map Grid.toRows)
private def box27014_14_gram3_left : Option (Grid 12) := box27014_14_gram3_leftRows.map Grid.ofRows
private theorem box27014_14_gram3_left_eq : splitChild? row27014Orientation.signs box27014_14_gram3_run0 0 0 0 6 (80626329839070) false = box27014_14_gram3_left := by decide +kernel

private def box27014_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_14_gram3_run0 0 0 0 6 (80626329839070) true).map Grid.toRows)
private def box27014_14_gram3_right : Option (Grid 12) := box27014_14_gram3_rightRows.map Grid.ofRows
private theorem box27014_14_gram3_right_eq : splitChild? row27014Orientation.signs box27014_14_gram3_run0 0 0 0 6 (80626329839070) true = box27014_14_gram3_right := by decide +kernel

private def box27014_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_14_gram3_left.bind (run row27014Orientation.signs 3 0x631050626140))).map Grid.toRows)
private def box27014_14_gram4_run0 : Option (Grid 12) := box27014_14_gram4_run0Rows.map Grid.ofRows
private theorem box27014_14_gram4_run0_eq : (box27014_14_gram3_left.bind (run row27014Orientation.signs 3 0x631050626140)) = box27014_14_gram4_run0 := by decide +kernel

private theorem box27014_14_gram4_run : box27014_14_gram3_left.bind (run row27014Orientation.signs 3 0x631050626140) = box27014_14_gram4_run0 :=
  box27014_14_gram4_run0_eq

private def box27014_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_14_gram4_run0 0 0 4 6 (-186760539307032) false).map Grid.toRows)
private def box27014_14_gram4_left : Option (Grid 12) := box27014_14_gram4_leftRows.map Grid.ofRows
private theorem box27014_14_gram4_left_eq : splitChild? row27014Orientation.signs box27014_14_gram4_run0 0 0 4 6 (-186760539307032) false = box27014_14_gram4_left := by decide +kernel

private def box27014_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_14_gram4_run0 0 0 4 6 (-186760539307032) true).map Grid.toRows)
private def box27014_14_gram4_right : Option (Grid 12) := box27014_14_gram4_rightRows.map Grid.ofRows
private theorem box27014_14_gram4_right_eq : splitChild? row27014Orientation.signs box27014_14_gram4_run0 0 0 4 6 (-186760539307032) true = box27014_14_gram4_right := by decide +kernel

private def box27014_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_14_gram4_left.bind (run row27014Orientation.signs 8 0x60949064905390439062936463406394))).map Grid.toRows)
private def box27014_14_gram5_run0 : Option (Grid 12) := box27014_14_gram5_run0Rows.map Grid.ofRows
private theorem box27014_14_gram5_run0_eq : (box27014_14_gram4_left.bind (run row27014Orientation.signs 8 0x60949064905390439062936463406394)) = box27014_14_gram5_run0 := by decide +kernel

private theorem box27014_14_gram5_run : box27014_14_gram4_left.bind (run row27014Orientation.signs 8 0x60949064905390439062936463406394) = box27014_14_gram5_run0 :=
  box27014_14_gram5_run0_eq

def box27014_14_gram5 : Tree 12 := .close 8 0x60949064905390439062936463406394
private theorem box27014_14_gram5_checked : box27014_14_gram5.checkToFrom row27014Orientation.signs (fun _ => false) box27014_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box27014_14_gram5_run (by decide +kernel)

private def box27014_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_14_gram4_right.bind (run row27014Orientation.signs 6 0x609490649043906293646340))).map Grid.toRows)
private def box27014_14_gram6_run0 : Option (Grid 12) := box27014_14_gram6_run0Rows.map Grid.ofRows
private theorem box27014_14_gram6_run0_eq : (box27014_14_gram4_right.bind (run row27014Orientation.signs 6 0x609490649043906293646340)) = box27014_14_gram6_run0 := by decide +kernel

private theorem box27014_14_gram6_run : box27014_14_gram4_right.bind (run row27014Orientation.signs 6 0x609490649043906293646340) = box27014_14_gram6_run0 :=
  box27014_14_gram6_run0_eq

def box27014_14_gram6 : Tree 12 := .close 6 0x609490649043906293646340
private theorem box27014_14_gram6_checked : box27014_14_gram6.checkToFrom row27014Orientation.signs (fun _ => false) box27014_14_gram4_right = true :=
  Tree.checkToFrom_close_eq box27014_14_gram6_run (by decide +kernel)

def box27014_14_gram4 : Tree 12 := .split 3 0x631050626140 4 6 (-186760539307032) box27014_14_gram5 box27014_14_gram6
private theorem box27014_14_gram4_checked : box27014_14_gram4.checkToFrom row27014Orientation.signs (fun _ => false) box27014_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box27014_14_gram4_run box27014_14_gram4_left_eq box27014_14_gram4_right_eq box27014_14_gram5_checked box27014_14_gram6_checked

private theorem box27014_14_gram7_run : box27014_14_gram3_right.bind (run row27014Orientation.signs 0 0x0) = box27014_14_gram3_right :=
  run_from_zero row27014Orientation.signs 0 box27014_14_gram3_right

private def box27014_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_14_gram3_right 0 0 4 6 (-186760539307032) false).map Grid.toRows)
private def box27014_14_gram7_left : Option (Grid 12) := box27014_14_gram7_leftRows.map Grid.ofRows
private theorem box27014_14_gram7_left_eq : splitChild? row27014Orientation.signs box27014_14_gram3_right 0 0 4 6 (-186760539307032) false = box27014_14_gram7_left := by decide +kernel

private def box27014_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_14_gram3_right 0 0 4 6 (-186760539307032) true).map Grid.toRows)
private def box27014_14_gram7_right : Option (Grid 12) := box27014_14_gram7_rightRows.map Grid.ofRows
private theorem box27014_14_gram7_right_eq : splitChild? row27014Orientation.signs box27014_14_gram3_right 0 0 4 6 (-186760539307032) true = box27014_14_gram7_right := by decide +kernel

private def box27014_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_14_gram7_left.bind (run row27014Orientation.signs 11 0x90319130906290319143904398649364639484606340))).map Grid.toRows)
private def box27014_14_gram8_run0 : Option (Grid 12) := box27014_14_gram8_run0Rows.map Grid.ofRows
private theorem box27014_14_gram8_run0_eq : (box27014_14_gram7_left.bind (run row27014Orientation.signs 11 0x90319130906290319143904398649364639484606340)) = box27014_14_gram8_run0 := by decide +kernel

private theorem box27014_14_gram8_run : box27014_14_gram7_left.bind (run row27014Orientation.signs 11 0x90319130906290319143904398649364639484606340) = box27014_14_gram8_run0 :=
  box27014_14_gram8_run0_eq

private def box27014_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_14_gram8_run0 0 0 0 6 (100355826466958) false).map Grid.toRows)
private def box27014_14_gram8_left : Option (Grid 12) := box27014_14_gram8_leftRows.map Grid.ofRows
private theorem box27014_14_gram8_left_eq : splitChild? row27014Orientation.signs box27014_14_gram8_run0 0 0 0 6 (100355826466958) false = box27014_14_gram8_left := by decide +kernel

private def box27014_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_14_gram8_run0 0 0 0 6 (100355826466958) true).map Grid.toRows)
private def box27014_14_gram8_right : Option (Grid 12) := box27014_14_gram8_rightRows.map Grid.ofRows
private theorem box27014_14_gram8_right_eq : splitChild? row27014Orientation.signs box27014_14_gram8_run0 0 0 0 6 (100355826466958) true = box27014_14_gram8_right := by decide +kernel

private def box27014_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_14_gram8_left.bind (run row27014Orientation.signs 5 0x90649062928121606140))).map Grid.toRows)
private def box27014_14_gram9_run0 : Option (Grid 12) := box27014_14_gram9_run0Rows.map Grid.ofRows
private theorem box27014_14_gram9_run0_eq : (box27014_14_gram8_left.bind (run row27014Orientation.signs 5 0x90649062928121606140)) = box27014_14_gram9_run0 := by decide +kernel

private theorem box27014_14_gram9_run : box27014_14_gram8_left.bind (run row27014Orientation.signs 5 0x90649062928121606140) = box27014_14_gram9_run0 :=
  box27014_14_gram9_run0_eq

def box27014_14_gram9 : Tree 12 := .close 5 0x90649062928121606140
private theorem box27014_14_gram9_checked : box27014_14_gram9.checkToFrom row27014Orientation.signs (fun _ => false) box27014_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box27014_14_gram9_run (by decide +kernel)

private def box27014_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_14_gram8_right.bind (run row27014Orientation.signs 14 0x90629281904191409130986493649062928184602160634061406120))).map Grid.toRows)
private def box27014_14_gram10_run0 : Option (Grid 12) := box27014_14_gram10_run0Rows.map Grid.ofRows
private theorem box27014_14_gram10_run0_eq : (box27014_14_gram8_right.bind (run row27014Orientation.signs 14 0x90629281904191409130986493649062928184602160634061406120)) = box27014_14_gram10_run0 := by decide +kernel

private theorem box27014_14_gram10_run : box27014_14_gram8_right.bind (run row27014Orientation.signs 14 0x90629281904191409130986493649062928184602160634061406120) = box27014_14_gram10_run0 :=
  box27014_14_gram10_run0_eq

def box27014_14_gram10 : Tree 12 := .close 14 0x90629281904191409130986493649062928184602160634061406120
private theorem box27014_14_gram10_checked : box27014_14_gram10.checkToFrom row27014Orientation.signs (fun _ => false) box27014_14_gram8_right = true :=
  Tree.checkToFrom_close_eq box27014_14_gram10_run (by decide +kernel)

def box27014_14_gram8 : Tree 12 := .split 11 0x90319130906290319143904398649364639484606340 0 6 (100355826466958) box27014_14_gram9 box27014_14_gram10
private theorem box27014_14_gram8_checked : box27014_14_gram8.checkToFrom row27014Orientation.signs (fun _ => false) box27014_14_gram7_left = true :=
  Tree.checkToFrom_split_eq box27014_14_gram8_run box27014_14_gram8_left_eq box27014_14_gram8_right_eq box27014_14_gram9_checked box27014_14_gram10_checked

private def box27014_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_14_gram7_right.bind (run row27014Orientation.signs 8 0x60949064906290319143904393646340))).map Grid.toRows)
private def box27014_14_gram11_run0 : Option (Grid 12) := box27014_14_gram11_run0Rows.map Grid.ofRows
private theorem box27014_14_gram11_run0_eq : (box27014_14_gram7_right.bind (run row27014Orientation.signs 8 0x60949064906290319143904393646340)) = box27014_14_gram11_run0 := by decide +kernel

private theorem box27014_14_gram11_run : box27014_14_gram7_right.bind (run row27014Orientation.signs 8 0x60949064906290319143904393646340) = box27014_14_gram11_run0 :=
  box27014_14_gram11_run0_eq

def box27014_14_gram11 : Tree 12 := .close 8 0x60949064906290319143904393646340
private theorem box27014_14_gram11_checked : box27014_14_gram11.checkToFrom row27014Orientation.signs (fun _ => false) box27014_14_gram7_right = true :=
  Tree.checkToFrom_close_eq box27014_14_gram11_run (by decide +kernel)

def box27014_14_gram7 : Tree 12 := .split 0 0x0 4 6 (-186760539307032) box27014_14_gram8 box27014_14_gram11
private theorem box27014_14_gram7_checked : box27014_14_gram7.checkToFrom row27014Orientation.signs (fun _ => false) box27014_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box27014_14_gram7_run box27014_14_gram7_left_eq box27014_14_gram7_right_eq box27014_14_gram8_checked box27014_14_gram11_checked

def box27014_14_gram3 : Tree 12 := .split 1 0x6394 0 6 (80626329839070) box27014_14_gram4 box27014_14_gram7
private theorem box27014_14_gram3_checked : box27014_14_gram3.checkToFrom row27014Orientation.signs (fun _ => false) box27014_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box27014_14_gram3_run box27014_14_gram3_left_eq box27014_14_gram3_right_eq box27014_14_gram4_checked box27014_14_gram7_checked

private theorem box27014_14_gram12_run : box27014_14_gram2_right.bind (run row27014Orientation.signs 0 0x0) = box27014_14_gram2_right :=
  run_from_zero row27014Orientation.signs 0 box27014_14_gram2_right

private def box27014_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_14_gram2_right 0 0 0 6 (80626329839070) false).map Grid.toRows)
private def box27014_14_gram12_left : Option (Grid 12) := box27014_14_gram12_leftRows.map Grid.ofRows
private theorem box27014_14_gram12_left_eq : splitChild? row27014Orientation.signs box27014_14_gram2_right 0 0 0 6 (80626329839070) false = box27014_14_gram12_left := by decide +kernel

private def box27014_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_14_gram2_right 0 0 0 6 (80626329839070) true).map Grid.toRows)
private def box27014_14_gram12_right : Option (Grid 12) := box27014_14_gram12_rightRows.map Grid.ofRows
private theorem box27014_14_gram12_right_eq : splitChild? row27014Orientation.signs box27014_14_gram2_right 0 0 0 6 (80626329839070) true = box27014_14_gram12_right := by decide +kernel

private def box27014_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_14_gram12_left.bind (run row27014Orientation.signs 12 0x42313250215092b7b2873265506287614260634061406520))).map Grid.toRows)
private def box27014_14_gram13_run0 : Option (Grid 12) := box27014_14_gram13_run0Rows.map Grid.ofRows
private theorem box27014_14_gram13_run0_eq : (box27014_14_gram12_left.bind (run row27014Orientation.signs 12 0x42313250215092b7b2873265506287614260634061406520)) = box27014_14_gram13_run0 := by decide +kernel

private theorem box27014_14_gram13_run : box27014_14_gram12_left.bind (run row27014Orientation.signs 12 0x42313250215092b7b2873265506287614260634061406520) = box27014_14_gram13_run0 :=
  box27014_14_gram13_run0_eq

private def box27014_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_14_gram13_run0 0 0 4 6 (-141622774436083) false).map Grid.toRows)
private def box27014_14_gram13_left : Option (Grid 12) := box27014_14_gram13_leftRows.map Grid.ofRows
private theorem box27014_14_gram13_left_eq : splitChild? row27014Orientation.signs box27014_14_gram13_run0 0 0 4 6 (-141622774436083) false = box27014_14_gram13_left := by decide +kernel

private def box27014_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_14_gram13_run0 0 0 4 6 (-141622774436083) true).map Grid.toRows)
private def box27014_14_gram13_right : Option (Grid 12) := box27014_14_gram13_rightRows.map Grid.ofRows
private theorem box27014_14_gram13_right_eq : splitChild? row27014Orientation.signs box27014_14_gram13_run0 0 0 4 6 (-141622774436083) true = box27014_14_gram13_right := by decide +kernel

private def box27014_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_14_gram13_left.bind (run row27014Orientation.signs 12 0x609490649053904390625042543242313240429693646340))).map Grid.toRows)
private def box27014_14_gram14_run0 : Option (Grid 12) := box27014_14_gram14_run0Rows.map Grid.ofRows
private theorem box27014_14_gram14_run0_eq : (box27014_14_gram13_left.bind (run row27014Orientation.signs 12 0x609490649053904390625042543242313240429693646340)) = box27014_14_gram14_run0 := by decide +kernel

private theorem box27014_14_gram14_run : box27014_14_gram13_left.bind (run row27014Orientation.signs 12 0x609490649053904390625042543242313240429693646340) = box27014_14_gram14_run0 :=
  box27014_14_gram14_run0_eq

def box27014_14_gram14 : Tree 12 := .close 12 0x609490649053904390625042543242313240429693646340
private theorem box27014_14_gram14_checked : box27014_14_gram14.checkToFrom row27014Orientation.signs (fun _ => false) box27014_14_gram13_left = true :=
  Tree.checkToFrom_close_eq box27014_14_gram14_run (by decide +kernel)

private def box27014_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_14_gram13_right.bind (run row27014Orientation.signs 20 0x90649053904390626052504254325041423121505240324054204296936442315460216063406140))).map Grid.toRows)
private def box27014_14_gram15_run0 : Option (Grid 12) := box27014_14_gram15_run0Rows.map Grid.ofRows
private theorem box27014_14_gram15_run0_eq : (box27014_14_gram13_right.bind (run row27014Orientation.signs 20 0x90649053904390626052504254325041423121505240324054204296936442315460216063406140)) = box27014_14_gram15_run0 := by decide +kernel

private theorem box27014_14_gram15_run : box27014_14_gram13_right.bind (run row27014Orientation.signs 20 0x90649053904390626052504254325041423121505240324054204296936442315460216063406140) = box27014_14_gram15_run0 :=
  box27014_14_gram15_run0_eq

def box27014_14_gram15 : Tree 12 := .close 20 0x90649053904390626052504254325041423121505240324054204296936442315460216063406140
private theorem box27014_14_gram15_checked : box27014_14_gram15.checkToFrom row27014Orientation.signs (fun _ => false) box27014_14_gram13_right = true :=
  Tree.checkToFrom_close_eq box27014_14_gram15_run (by decide +kernel)

def box27014_14_gram13 : Tree 12 := .split 12 0x42313250215092b7b2873265506287614260634061406520 4 6 (-141622774436083) box27014_14_gram14 box27014_14_gram15
private theorem box27014_14_gram13_checked : box27014_14_gram13.checkToFrom row27014Orientation.signs (fun _ => false) box27014_14_gram12_left = true :=
  Tree.checkToFrom_split_eq box27014_14_gram13_run box27014_14_gram13_left_eq box27014_14_gram13_right_eq box27014_14_gram14_checked box27014_14_gram15_checked

private def box27014_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_14_gram12_right.bind (run row27014Orientation.signs 6 0x914390439364614390626340))).map Grid.toRows)
private def box27014_14_gram16_run0 : Option (Grid 12) := box27014_14_gram16_run0Rows.map Grid.ofRows
private theorem box27014_14_gram16_run0_eq : (box27014_14_gram12_right.bind (run row27014Orientation.signs 6 0x914390439364614390626340)) = box27014_14_gram16_run0 := by decide +kernel

private theorem box27014_14_gram16_run : box27014_14_gram12_right.bind (run row27014Orientation.signs 6 0x914390439364614390626340) = box27014_14_gram16_run0 :=
  box27014_14_gram16_run0_eq

private def box27014_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_14_gram16_run0 0 0 4 6 (-141622774436083) false).map Grid.toRows)
private def box27014_14_gram16_left : Option (Grid 12) := box27014_14_gram16_leftRows.map Grid.ofRows
private theorem box27014_14_gram16_left_eq : splitChild? row27014Orientation.signs box27014_14_gram16_run0 0 0 4 6 (-141622774436083) false = box27014_14_gram16_left := by decide +kernel

private def box27014_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_14_gram16_run0 0 0 4 6 (-141622774436083) true).map Grid.toRows)
private def box27014_14_gram16_right : Option (Grid 12) := box27014_14_gram16_rightRows.map Grid.ofRows
private theorem box27014_14_gram16_right_eq : splitChild? row27014Orientation.signs box27014_14_gram16_run0 0 0 4 6 (-141622774436083) true = box27014_14_gram16_right := by decide +kernel

private def box27014_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_14_gram16_left.bind (run row27014Orientation.signs 10 0x609490649043906292b7b2879364876163406140))).map Grid.toRows)
private def box27014_14_gram17_run0 : Option (Grid 12) := box27014_14_gram17_run0Rows.map Grid.ofRows
private theorem box27014_14_gram17_run0_eq : (box27014_14_gram16_left.bind (run row27014Orientation.signs 10 0x609490649043906292b7b2879364876163406140)) = box27014_14_gram17_run0 := by decide +kernel

private theorem box27014_14_gram17_run : box27014_14_gram16_left.bind (run row27014Orientation.signs 10 0x609490649043906292b7b2879364876163406140) = box27014_14_gram17_run0 :=
  box27014_14_gram17_run0_eq

def box27014_14_gram17 : Tree 12 := .close 10 0x609490649043906292b7b2879364876163406140
private theorem box27014_14_gram17_checked : box27014_14_gram17.checkToFrom row27014Orientation.signs (fun _ => false) box27014_14_gram16_left = true :=
  Tree.checkToFrom_close_eq box27014_14_gram17_run (by decide +kernel)

private def box27014_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_14_gram16_right.bind (run row27014Orientation.signs 4 0x9430931093649064))).map Grid.toRows)
private def box27014_14_gram18_run0 : Option (Grid 12) := box27014_14_gram18_run0Rows.map Grid.ofRows
private theorem box27014_14_gram18_run0_eq : (box27014_14_gram16_right.bind (run row27014Orientation.signs 4 0x9430931093649064)) = box27014_14_gram18_run0 := by decide +kernel

private theorem box27014_14_gram18_run : box27014_14_gram16_right.bind (run row27014Orientation.signs 4 0x9430931093649064) = box27014_14_gram18_run0 :=
  box27014_14_gram18_run0_eq

def box27014_14_gram18 : Tree 12 := .close 4 0x9430931093649064
private theorem box27014_14_gram18_checked : box27014_14_gram18.checkToFrom row27014Orientation.signs (fun _ => false) box27014_14_gram16_right = true :=
  Tree.checkToFrom_close_eq box27014_14_gram18_run (by decide +kernel)

def box27014_14_gram16 : Tree 12 := .split 6 0x914390439364614390626340 4 6 (-141622774436083) box27014_14_gram17 box27014_14_gram18
private theorem box27014_14_gram16_checked : box27014_14_gram16.checkToFrom row27014Orientation.signs (fun _ => false) box27014_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box27014_14_gram16_run box27014_14_gram16_left_eq box27014_14_gram16_right_eq box27014_14_gram17_checked box27014_14_gram18_checked

def box27014_14_gram12 : Tree 12 := .split 0 0x0 0 6 (80626329839070) box27014_14_gram13 box27014_14_gram16
private theorem box27014_14_gram12_checked : box27014_14_gram12.checkToFrom row27014Orientation.signs (fun _ => false) box27014_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box27014_14_gram12_run box27014_14_gram12_left_eq box27014_14_gram12_right_eq box27014_14_gram13_checked box27014_14_gram16_checked

def box27014_14_gram2 : Tree 12 := .split 0 0x0 4 6 (-164191656871557) box27014_14_gram3 box27014_14_gram12
private theorem box27014_14_gram2_checked : box27014_14_gram2.checkToFrom row27014Orientation.signs (fun _ => false) box27014_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box27014_14_gram2_run box27014_14_gram2_left_eq box27014_14_gram2_right_eq box27014_14_gram3_checked box27014_14_gram12_checked

private def box27014_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_14_gram1_right.bind (run row27014Orientation.signs 2 0x32808062))).map Grid.toRows)
private def box27014_14_gram19_run0 : Option (Grid 12) := box27014_14_gram19_run0Rows.map Grid.ofRows
private theorem box27014_14_gram19_run0_eq : (box27014_14_gram1_right.bind (run row27014Orientation.signs 2 0x32808062)) = box27014_14_gram19_run0 := by decide +kernel

private theorem box27014_14_gram19_run : box27014_14_gram1_right.bind (run row27014Orientation.signs 2 0x32808062) = box27014_14_gram19_run0 :=
  box27014_14_gram19_run0_eq

private def box27014_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_14_gram19_run0 0 0 4 6 (-164191656871557) false).map Grid.toRows)
private def box27014_14_gram19_left : Option (Grid 12) := box27014_14_gram19_leftRows.map Grid.ofRows
private theorem box27014_14_gram19_left_eq : splitChild? row27014Orientation.signs box27014_14_gram19_run0 0 0 4 6 (-164191656871557) false = box27014_14_gram19_left := by decide +kernel

private def box27014_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_14_gram19_run0 0 0 4 6 (-164191656871557) true).map Grid.toRows)
private def box27014_14_gram19_right : Option (Grid 12) := box27014_14_gram19_rightRows.map Grid.ofRows
private theorem box27014_14_gram19_right_eq : splitChild? row27014Orientation.signs box27014_14_gram19_run0 0 0 4 6 (-164191656871557) true = box27014_14_gram19_right := by decide +kernel

private def box27014_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_14_gram19_left.bind (run row27014Orientation.signs 9 0x428092b7b287423187212180429680438460))).map Grid.toRows)
private def box27014_14_gram20_run0 : Option (Grid 12) := box27014_14_gram20_run0Rows.map Grid.ofRows
private theorem box27014_14_gram20_run0_eq : (box27014_14_gram19_left.bind (run row27014Orientation.signs 9 0x428092b7b287423187212180429680438460)) = box27014_14_gram20_run0 := by decide +kernel

private theorem box27014_14_gram20_run : box27014_14_gram19_left.bind (run row27014Orientation.signs 9 0x428092b7b287423187212180429680438460) = box27014_14_gram20_run0 :=
  box27014_14_gram20_run0_eq

private def box27014_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_14_gram20_run0 0 0 0 6 (159544316350623) false).map Grid.toRows)
private def box27014_14_gram20_left : Option (Grid 12) := box27014_14_gram20_leftRows.map Grid.ofRows
private theorem box27014_14_gram20_left_eq : splitChild? row27014Orientation.signs box27014_14_gram20_run0 0 0 0 6 (159544316350623) false = box27014_14_gram20_left := by decide +kernel

private def box27014_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_14_gram20_run0 0 0 0 6 (159544316350623) true).map Grid.toRows)
private def box27014_14_gram20_right : Option (Grid 12) := box27014_14_gram20_rightRows.map Grid.ofRows
private theorem box27014_14_gram20_right_eq : splitChild? row27014Orientation.signs box27014_14_gram20_run0 0 0 0 6 (159544316350623) true = box27014_14_gram20_right := by decide +kernel

private def box27014_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_14_gram20_left.bind (run row27014Orientation.signs 1 0x9062))).map Grid.toRows)
private def box27014_14_gram21_run0 : Option (Grid 12) := box27014_14_gram21_run0Rows.map Grid.ofRows
private theorem box27014_14_gram21_run0_eq : (box27014_14_gram20_left.bind (run row27014Orientation.signs 1 0x9062)) = box27014_14_gram21_run0 := by decide +kernel

private theorem box27014_14_gram21_run : box27014_14_gram20_left.bind (run row27014Orientation.signs 1 0x9062) = box27014_14_gram21_run0 :=
  box27014_14_gram21_run0_eq

private def box27014_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_14_gram21_run0 0 0 4 6 (-186760539307032) false).map Grid.toRows)
private def box27014_14_gram21_left : Option (Grid 12) := box27014_14_gram21_leftRows.map Grid.ofRows
private theorem box27014_14_gram21_left_eq : splitChild? row27014Orientation.signs box27014_14_gram21_run0 0 0 4 6 (-186760539307032) false = box27014_14_gram21_left := by decide +kernel

private def box27014_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_14_gram21_run0 0 0 4 6 (-186760539307032) true).map Grid.toRows)
private def box27014_14_gram21_right : Option (Grid 12) := box27014_14_gram21_rightRows.map Grid.ofRows
private theorem box27014_14_gram21_right_eq : splitChild? row27014Orientation.signs box27014_14_gram21_run0 0 0 4 6 (-186760539307032) true = box27014_14_gram21_right := by decide +kernel

private def box27014_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_14_gram21_left.bind (run row27014Orientation.signs 7 0x8240429692809086986480438460))).map Grid.toRows)
private def box27014_14_gram22_run0 : Option (Grid 12) := box27014_14_gram22_run0Rows.map Grid.ofRows
private theorem box27014_14_gram22_run0_eq : (box27014_14_gram21_left.bind (run row27014Orientation.signs 7 0x8240429692809086986480438460)) = box27014_14_gram22_run0 := by decide +kernel

private theorem box27014_14_gram22_run : box27014_14_gram21_left.bind (run row27014Orientation.signs 7 0x8240429692809086986480438460) = box27014_14_gram22_run0 :=
  box27014_14_gram22_run0_eq

def box27014_14_gram22 : Tree 12 := .close 7 0x8240429692809086986480438460
private theorem box27014_14_gram22_checked : box27014_14_gram22.checkToFrom row27014Orientation.signs (fun _ => false) box27014_14_gram21_left = true :=
  Tree.checkToFrom_close_eq box27014_14_gram22_run (by decide +kernel)

private def box27014_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_14_gram21_right.bind (run row27014Orientation.signs 9 0x843084208042428082408420429680969864))).map Grid.toRows)
private def box27014_14_gram23_run0 : Option (Grid 12) := box27014_14_gram23_run0Rows.map Grid.ofRows
private theorem box27014_14_gram23_run0_eq : (box27014_14_gram21_right.bind (run row27014Orientation.signs 9 0x843084208042428082408420429680969864)) = box27014_14_gram23_run0 := by decide +kernel

private theorem box27014_14_gram23_run : box27014_14_gram21_right.bind (run row27014Orientation.signs 9 0x843084208042428082408420429680969864) = box27014_14_gram23_run0 :=
  box27014_14_gram23_run0_eq

def box27014_14_gram23 : Tree 12 := .close 9 0x843084208042428082408420429680969864
private theorem box27014_14_gram23_checked : box27014_14_gram23.checkToFrom row27014Orientation.signs (fun _ => false) box27014_14_gram21_right = true :=
  Tree.checkToFrom_close_eq box27014_14_gram23_run (by decide +kernel)

def box27014_14_gram21 : Tree 12 := .split 1 0x9062 4 6 (-186760539307032) box27014_14_gram22 box27014_14_gram23
private theorem box27014_14_gram21_checked : box27014_14_gram21.checkToFrom row27014Orientation.signs (fun _ => false) box27014_14_gram20_left = true :=
  Tree.checkToFrom_split_eq box27014_14_gram21_run box27014_14_gram21_left_eq box27014_14_gram21_right_eq box27014_14_gram22_checked box27014_14_gram23_checked

private def box27014_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_14_gram20_right.bind (run row27014Orientation.signs 1 0x8460))).map Grid.toRows)
private def box27014_14_gram24_run0 : Option (Grid 12) := box27014_14_gram24_run0Rows.map Grid.ofRows
private theorem box27014_14_gram24_run0_eq : (box27014_14_gram20_right.bind (run row27014Orientation.signs 1 0x8460)) = box27014_14_gram24_run0 := by decide +kernel

private theorem box27014_14_gram24_run : box27014_14_gram20_right.bind (run row27014Orientation.signs 1 0x8460) = box27014_14_gram24_run0 :=
  box27014_14_gram24_run0_eq

def box27014_14_gram24 : Tree 12 := .close 1 0x8460
private theorem box27014_14_gram24_checked : box27014_14_gram24.checkToFrom row27014Orientation.signs (fun _ => false) box27014_14_gram20_right = true :=
  Tree.checkToFrom_close_eq box27014_14_gram24_run (by decide +kernel)

def box27014_14_gram20 : Tree 12 := .split 9 0x428092b7b287423187212180429680438460 0 6 (159544316350623) box27014_14_gram21 box27014_14_gram24
private theorem box27014_14_gram20_checked : box27014_14_gram20.checkToFrom row27014Orientation.signs (fun _ => false) box27014_14_gram19_left = true :=
  Tree.checkToFrom_split_eq box27014_14_gram20_run box27014_14_gram20_left_eq box27014_14_gram20_right_eq box27014_14_gram21_checked box27014_14_gram24_checked

private def box27014_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_14_gram19_right.bind (run row27014Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27014_14_gram25_run0 : Option (Grid 12) := box27014_14_gram25_run0Rows.map Grid.ofRows
private theorem box27014_14_gram25_run0_eq : (box27014_14_gram19_right.bind (run row27014Orientation.signs 1 0x4296)) = box27014_14_gram25_run0 := by decide +kernel

private theorem box27014_14_gram25_run : box27014_14_gram19_right.bind (run row27014Orientation.signs 1 0x4296) = box27014_14_gram25_run0 :=
  box27014_14_gram25_run0_eq

private def box27014_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_14_gram25_run0 0 0 0 6 (159544316350623) false).map Grid.toRows)
private def box27014_14_gram25_left : Option (Grid 12) := box27014_14_gram25_leftRows.map Grid.ofRows
private theorem box27014_14_gram25_left_eq : splitChild? row27014Orientation.signs box27014_14_gram25_run0 0 0 0 6 (159544316350623) false = box27014_14_gram25_left := by decide +kernel

private def box27014_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_14_gram25_run0 0 0 0 6 (159544316350623) true).map Grid.toRows)
private def box27014_14_gram25_right : Option (Grid 12) := box27014_14_gram25_rightRows.map Grid.ofRows
private theorem box27014_14_gram25_right_eq : splitChild? row27014Orientation.signs box27014_14_gram25_run0 0 0 0 6 (159544316350623) true = box27014_14_gram25_right := by decide +kernel

private def box27014_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_14_gram25_left.bind (run row27014Orientation.signs 3 0x906393646340))).map Grid.toRows)
private def box27014_14_gram26_run0 : Option (Grid 12) := box27014_14_gram26_run0Rows.map Grid.ofRows
private theorem box27014_14_gram26_run0_eq : (box27014_14_gram25_left.bind (run row27014Orientation.signs 3 0x906393646340)) = box27014_14_gram26_run0 := by decide +kernel

private theorem box27014_14_gram26_run : box27014_14_gram25_left.bind (run row27014Orientation.signs 3 0x906393646340) = box27014_14_gram26_run0 :=
  box27014_14_gram26_run0_eq

private def box27014_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_14_gram26_run0 0 0 4 6 (-141622774436083) false).map Grid.toRows)
private def box27014_14_gram26_left : Option (Grid 12) := box27014_14_gram26_leftRows.map Grid.ofRows
private theorem box27014_14_gram26_left_eq : splitChild? row27014Orientation.signs box27014_14_gram26_run0 0 0 4 6 (-141622774436083) false = box27014_14_gram26_left := by decide +kernel

private def box27014_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_14_gram26_run0 0 0 4 6 (-141622774436083) true).map Grid.toRows)
private def box27014_14_gram26_right : Option (Grid 12) := box27014_14_gram26_rightRows.map Grid.ofRows
private theorem box27014_14_gram26_right_eq : splitChild? row27014Orientation.signs box27014_14_gram26_run0 0 0 4 6 (-141622774436083) true = box27014_14_gram26_right := by decide +kernel

private def box27014_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_14_gram26_left.bind (run row27014Orientation.signs 29 0x10866094906490628042604292814231903132809860214042969253914380439062423132802160429698649364846361438043846063406140))).map Grid.toRows)
private def box27014_14_gram27_run0 : Option (Grid 12) := box27014_14_gram27_run0Rows.map Grid.ofRows
private theorem box27014_14_gram27_run0_eq : (box27014_14_gram26_left.bind (run row27014Orientation.signs 29 0x10866094906490628042604292814231903132809860214042969253914380439062423132802160429698649364846361438043846063406140)) = box27014_14_gram27_run0 := by decide +kernel

private theorem box27014_14_gram27_run : box27014_14_gram26_left.bind (run row27014Orientation.signs 29 0x10866094906490628042604292814231903132809860214042969253914380439062423132802160429698649364846361438043846063406140) = box27014_14_gram27_run0 :=
  box27014_14_gram27_run0_eq

def box27014_14_gram27 : Tree 12 := .close 29 0x10866094906490628042604292814231903132809860214042969253914380439062423132802160429698649364846361438043846063406140
private theorem box27014_14_gram27_checked : box27014_14_gram27.checkToFrom row27014Orientation.signs (fun _ => false) box27014_14_gram26_left = true :=
  Tree.checkToFrom_close_eq box27014_14_gram27_run (by decide +kernel)

private def box27014_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_14_gram26_right.bind (run row27014Orientation.signs 14 0x90649063906260424231324042969253426121606140936461436340))).map Grid.toRows)
private def box27014_14_gram28_run0 : Option (Grid 12) := box27014_14_gram28_run0Rows.map Grid.ofRows
private theorem box27014_14_gram28_run0_eq : (box27014_14_gram26_right.bind (run row27014Orientation.signs 14 0x90649063906260424231324042969253426121606140936461436340)) = box27014_14_gram28_run0 := by decide +kernel

private theorem box27014_14_gram28_run : box27014_14_gram26_right.bind (run row27014Orientation.signs 14 0x90649063906260424231324042969253426121606140936461436340) = box27014_14_gram28_run0 :=
  box27014_14_gram28_run0_eq

def box27014_14_gram28 : Tree 12 := .close 14 0x90649063906260424231324042969253426121606140936461436340
private theorem box27014_14_gram28_checked : box27014_14_gram28.checkToFrom row27014Orientation.signs (fun _ => false) box27014_14_gram26_right = true :=
  Tree.checkToFrom_close_eq box27014_14_gram28_run (by decide +kernel)

def box27014_14_gram26 : Tree 12 := .split 3 0x906393646340 4 6 (-141622774436083) box27014_14_gram27 box27014_14_gram28
private theorem box27014_14_gram26_checked : box27014_14_gram26.checkToFrom row27014Orientation.signs (fun _ => false) box27014_14_gram25_left = true :=
  Tree.checkToFrom_split_eq box27014_14_gram26_run box27014_14_gram26_left_eq box27014_14_gram26_right_eq box27014_14_gram27_checked box27014_14_gram28_checked

private def box27014_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_14_gram25_right.bind (run row27014Orientation.signs 6 0x804242313280218080438460))).map Grid.toRows)
private def box27014_14_gram29_run0 : Option (Grid 12) := box27014_14_gram29_run0Rows.map Grid.ofRows
private theorem box27014_14_gram29_run0_eq : (box27014_14_gram25_right.bind (run row27014Orientation.signs 6 0x804242313280218080438460)) = box27014_14_gram29_run0 := by decide +kernel

private theorem box27014_14_gram29_run : box27014_14_gram25_right.bind (run row27014Orientation.signs 6 0x804242313280218080438460) = box27014_14_gram29_run0 :=
  box27014_14_gram29_run0_eq

def box27014_14_gram29 : Tree 12 := .close 6 0x804242313280218080438460
private theorem box27014_14_gram29_checked : box27014_14_gram29.checkToFrom row27014Orientation.signs (fun _ => false) box27014_14_gram25_right = true :=
  Tree.checkToFrom_close_eq box27014_14_gram29_run (by decide +kernel)

def box27014_14_gram25 : Tree 12 := .split 1 0x4296 0 6 (159544316350623) box27014_14_gram26 box27014_14_gram29
private theorem box27014_14_gram25_checked : box27014_14_gram25.checkToFrom row27014Orientation.signs (fun _ => false) box27014_14_gram19_right = true :=
  Tree.checkToFrom_split_eq box27014_14_gram25_run box27014_14_gram25_left_eq box27014_14_gram25_right_eq box27014_14_gram26_checked box27014_14_gram29_checked

def box27014_14_gram19 : Tree 12 := .split 2 0x32808062 4 6 (-164191656871557) box27014_14_gram20 box27014_14_gram25
private theorem box27014_14_gram19_checked : box27014_14_gram19.checkToFrom row27014Orientation.signs (fun _ => false) box27014_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box27014_14_gram19_run box27014_14_gram19_left_eq box27014_14_gram19_right_eq box27014_14_gram20_checked box27014_14_gram25_checked

def box27014_14_gram1 : Tree 12 := .split 0 0x0 0 6 (120085323094847) box27014_14_gram2 box27014_14_gram19
private theorem box27014_14_gram1_checked : box27014_14_gram1.checkToFrom row27014Orientation.signs (fun _ => false) box27014_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box27014_14_gram1_run box27014_14_gram1_left_eq box27014_14_gram1_right_eq box27014_14_gram2_checked box27014_14_gram19_checked

private theorem box27014_14_gram30_run : box27014_14_gram0_right.bind (run row27014Orientation.signs 0 0x0) = box27014_14_gram0_right :=
  run_from_zero row27014Orientation.signs 0 box27014_14_gram0_right

private def box27014_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_14_gram0_right 0 0 0 6 (114591972197698) false).map Grid.toRows)
private def box27014_14_gram30_left : Option (Grid 12) := box27014_14_gram30_leftRows.map Grid.ofRows
private theorem box27014_14_gram30_left_eq : splitChild? row27014Orientation.signs box27014_14_gram0_right 0 0 0 6 (114591972197698) false = box27014_14_gram30_left := by decide +kernel

private def box27014_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_14_gram0_right 0 0 0 6 (114591972197698) true).map Grid.toRows)
private def box27014_14_gram30_right : Option (Grid 12) := box27014_14_gram30_rightRows.map Grid.ofRows
private theorem box27014_14_gram30_right_eq : splitChild? row27014Orientation.signs box27014_14_gram0_right 0 0 0 6 (114591972197698) true = box27014_14_gram30_right := by decide +kernel

private def box27014_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_14_gram30_left.bind (run row27014Orientation.signs 1 0x5062))).map Grid.toRows)
private def box27014_14_gram31_run0 : Option (Grid 12) := box27014_14_gram31_run0Rows.map Grid.ofRows
private theorem box27014_14_gram31_run0_eq : (box27014_14_gram30_left.bind (run row27014Orientation.signs 1 0x5062)) = box27014_14_gram31_run0 := by decide +kernel

private theorem box27014_14_gram31_run : box27014_14_gram30_left.bind (run row27014Orientation.signs 1 0x5062) = box27014_14_gram31_run0 :=
  box27014_14_gram31_run0_eq

private def box27014_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_14_gram31_run0 0 0 4 6 (-73916127129659) false).map Grid.toRows)
private def box27014_14_gram31_left : Option (Grid 12) := box27014_14_gram31_leftRows.map Grid.ofRows
private theorem box27014_14_gram31_left_eq : splitChild? row27014Orientation.signs box27014_14_gram31_run0 0 0 4 6 (-73916127129659) false = box27014_14_gram31_left := by decide +kernel

private def box27014_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_14_gram31_run0 0 0 4 6 (-73916127129659) true).map Grid.toRows)
private def box27014_14_gram31_right : Option (Grid 12) := box27014_14_gram31_rightRows.map Grid.ofRows
private theorem box27014_14_gram31_right_eq : splitChild? row27014Orientation.signs box27014_14_gram31_run0 0 0 4 6 (-73916127129659) true = box27014_14_gram31_right := by decide +kernel

private def box27014_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_14_gram31_left.bind (run row27014Orientation.signs 3 0x429661436340))).map Grid.toRows)
private def box27014_14_gram32_run0 : Option (Grid 12) := box27014_14_gram32_run0Rows.map Grid.ofRows
private theorem box27014_14_gram32_run0_eq : (box27014_14_gram31_left.bind (run row27014Orientation.signs 3 0x429661436340)) = box27014_14_gram32_run0 := by decide +kernel

private theorem box27014_14_gram32_run : box27014_14_gram31_left.bind (run row27014Orientation.signs 3 0x429661436340) = box27014_14_gram32_run0 :=
  box27014_14_gram32_run0_eq

private def box27014_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_14_gram32_run0 0 0 0 6 (77879654390496) false).map Grid.toRows)
private def box27014_14_gram32_left : Option (Grid 12) := box27014_14_gram32_leftRows.map Grid.ofRows
private theorem box27014_14_gram32_left_eq : splitChild? row27014Orientation.signs box27014_14_gram32_run0 0 0 0 6 (77879654390496) false = box27014_14_gram32_left := by decide +kernel

private def box27014_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_14_gram32_run0 0 0 0 6 (77879654390496) true).map Grid.toRows)
private def box27014_14_gram32_right : Option (Grid 12) := box27014_14_gram32_rightRows.map Grid.ofRows
private theorem box27014_14_gram32_right_eq : splitChild? row27014Orientation.signs box27014_14_gram32_run0 0 0 0 6 (77879654390496) true = box27014_14_gram32_right := by decide +kernel

private def box27014_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_14_gram32_left.bind (run row27014Orientation.signs 15 0x542054105210504250414231546021306520321050614260216061406520))).map Grid.toRows)
private def box27014_14_gram33_run0 : Option (Grid 12) := box27014_14_gram33_run0Rows.map Grid.ofRows
private theorem box27014_14_gram33_run0_eq : (box27014_14_gram32_left.bind (run row27014Orientation.signs 15 0x542054105210504250414231546021306520321050614260216061406520)) = box27014_14_gram33_run0 := by decide +kernel

private theorem box27014_14_gram33_run : box27014_14_gram32_left.bind (run row27014Orientation.signs 15 0x542054105210504250414231546021306520321050614260216061406520) = box27014_14_gram33_run0 :=
  box27014_14_gram33_run0_eq

def box27014_14_gram33 : Tree 12 := .close 15 0x542054105210504250414231546021306520321050614260216061406520
private theorem box27014_14_gram33_checked : box27014_14_gram33.checkToFrom row27014Orientation.signs (fun _ => false) box27014_14_gram32_left = true :=
  Tree.checkToFrom_close_eq box27014_14_gram33_run (by decide +kernel)

private def box27014_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_14_gram32_right.bind (run row27014Orientation.signs 1 0x9062))).map Grid.toRows)
private def box27014_14_gram34_run0 : Option (Grid 12) := box27014_14_gram34_run0Rows.map Grid.ofRows
private theorem box27014_14_gram34_run0_eq : (box27014_14_gram32_right.bind (run row27014Orientation.signs 1 0x9062)) = box27014_14_gram34_run0 := by decide +kernel

private theorem box27014_14_gram34_run : box27014_14_gram32_right.bind (run row27014Orientation.signs 1 0x9062) = box27014_14_gram34_run0 :=
  box27014_14_gram34_run0_eq

private def box27014_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_14_gram34_run0 0 0 4 6 (-96485009565134) false).map Grid.toRows)
private def box27014_14_gram34_left : Option (Grid 12) := box27014_14_gram34_leftRows.map Grid.ofRows
private theorem box27014_14_gram34_left_eq : splitChild? row27014Orientation.signs box27014_14_gram34_run0 0 0 4 6 (-96485009565134) false = box27014_14_gram34_left := by decide +kernel

private def box27014_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_14_gram34_run0 0 0 4 6 (-96485009565134) true).map Grid.toRows)
private def box27014_14_gram34_right : Option (Grid 12) := box27014_14_gram34_rightRows.map Grid.ofRows
private theorem box27014_14_gram34_right_eq : splitChild? row27014Orientation.signs box27014_14_gram34_run0 0 0 4 6 (-96485009565134) true = box27014_14_gram34_right := by decide +kernel

private def box27014_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_14_gram34_left.bind (run row27014Orientation.signs 6 0x903191409364916490646140))).map Grid.toRows)
private def box27014_14_gram35_run0 : Option (Grid 12) := box27014_14_gram35_run0Rows.map Grid.ofRows
private theorem box27014_14_gram35_run0_eq : (box27014_14_gram34_left.bind (run row27014Orientation.signs 6 0x903191409364916490646140)) = box27014_14_gram35_run0 := by decide +kernel

private theorem box27014_14_gram35_run : box27014_14_gram34_left.bind (run row27014Orientation.signs 6 0x903191409364916490646140) = box27014_14_gram35_run0 :=
  box27014_14_gram35_run0_eq

def box27014_14_gram35 : Tree 12 := .close 6 0x903191409364916490646140
private theorem box27014_14_gram35_checked : box27014_14_gram35.checkToFrom row27014Orientation.signs (fun _ => false) box27014_14_gram34_left = true :=
  Tree.checkToFrom_close_eq box27014_14_gram35_run (by decide +kernel)

private def box27014_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_14_gram34_right.bind (run row27014Orientation.signs 9 0x604242314230321042969276768121606140))).map Grid.toRows)
private def box27014_14_gram36_run0 : Option (Grid 12) := box27014_14_gram36_run0Rows.map Grid.ofRows
private theorem box27014_14_gram36_run0_eq : (box27014_14_gram34_right.bind (run row27014Orientation.signs 9 0x604242314230321042969276768121606140)) = box27014_14_gram36_run0 := by decide +kernel

private theorem box27014_14_gram36_run : box27014_14_gram34_right.bind (run row27014Orientation.signs 9 0x604242314230321042969276768121606140) = box27014_14_gram36_run0 :=
  box27014_14_gram36_run0_eq

def box27014_14_gram36 : Tree 12 := .close 9 0x604242314230321042969276768121606140
private theorem box27014_14_gram36_checked : box27014_14_gram36.checkToFrom row27014Orientation.signs (fun _ => false) box27014_14_gram34_right = true :=
  Tree.checkToFrom_close_eq box27014_14_gram36_run (by decide +kernel)

def box27014_14_gram34 : Tree 12 := .split 1 0x9062 4 6 (-96485009565134) box27014_14_gram35 box27014_14_gram36
private theorem box27014_14_gram34_checked : box27014_14_gram34.checkToFrom row27014Orientation.signs (fun _ => false) box27014_14_gram32_right = true :=
  Tree.checkToFrom_split_eq box27014_14_gram34_run box27014_14_gram34_left_eq box27014_14_gram34_right_eq box27014_14_gram35_checked box27014_14_gram36_checked

def box27014_14_gram32 : Tree 12 := .split 3 0x429661436340 0 6 (77879654390496) box27014_14_gram33 box27014_14_gram34
private theorem box27014_14_gram32_checked : box27014_14_gram32.checkToFrom row27014Orientation.signs (fun _ => false) box27014_14_gram31_left = true :=
  Tree.checkToFrom_split_eq box27014_14_gram32_run box27014_14_gram32_left_eq box27014_14_gram32_right_eq box27014_14_gram33_checked box27014_14_gram34_checked

private def box27014_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_14_gram31_right.bind (run row27014Orientation.signs 32 0x85a6927690645041546021602150654061406520a8b991436052768198619341504154606540614065209143605293415041546065406520605250415460654065206052504154606540652050415460654065209143506260529341654091435062546065406520936461435062605265406340))).map Grid.toRows)
private def box27014_14_gram37_run0 : Option (Grid 12) := box27014_14_gram37_run0Rows.map Grid.ofRows
private theorem box27014_14_gram37_run0_eq : (box27014_14_gram31_right.bind (run row27014Orientation.signs 32 0x85a6927690645041546021602150654061406520a8b991436052768198619341504154606540614065209143605293415041546065406520605250415460654065206052504154606540652050415460654065209143506260529341654091435062546065406520936461435062605265406340)) = box27014_14_gram37_run0 := by decide +kernel

private def box27014_14_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_14_gram37_run0.bind (run row27014Orientation.signs 26 0x85a6927690645041546021602150654061406520a8b9914360527681986193415041546065406140652091436052934150415460))).map Grid.toRows)
private def box27014_14_gram37_run32 : Option (Grid 12) := box27014_14_gram37_run32Rows.map Grid.ofRows
private theorem box27014_14_gram37_run32_eq : (box27014_14_gram37_run0.bind (run row27014Orientation.signs 26 0x85a6927690645041546021602150654061406520a8b9914360527681986193415041546065406140652091436052934150415460)) = box27014_14_gram37_run32 := by decide +kernel

private theorem box27014_14_gram37_run : box27014_14_gram31_right.bind (run row27014Orientation.signs 58 0x85a6927690645041546021602150654061406520a8b991436052768198619341504154606540614065209143605293415041546065406520605250415460654065206052504154606540652050415460654065209143506260529341654091435062546065406520936461435062605265406340) = box27014_14_gram37_run32 :=
  run_from_eq row27014Orientation.signs 32 26 0x85a6927690645041546021602150654061406520a8b991436052768198619341504154606540614065209143605293415041546065406520605250415460654065206052504154606540652050415460654065209143506260529341654091435062546065406520936461435062605265406340 box27014_14_gram37_run0_eq (box27014_14_gram37_run32_eq)

private def box27014_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_14_gram37_run32 0 0 0 6 (88702164553052) false).map Grid.toRows)
private def box27014_14_gram37_left : Option (Grid 12) := box27014_14_gram37_leftRows.map Grid.ofRows
private theorem box27014_14_gram37_left_eq : splitChild? row27014Orientation.signs box27014_14_gram37_run32 0 0 0 6 (88702164553052) false = box27014_14_gram37_left := by decide +kernel

private def box27014_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_14_gram37_run32 0 0 0 6 (88702164553052) true).map Grid.toRows)
private def box27014_14_gram37_right : Option (Grid 12) := box27014_14_gram37_rightRows.map Grid.ofRows
private theorem box27014_14_gram37_right_eq : splitChild? row27014Orientation.signs box27014_14_gram37_run32 0 0 0 6 (88702164553052) true = box27014_14_gram37_right := by decide +kernel

private def box27014_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_14_gram37_left.bind (run row27014Orientation.signs 32 0x846384536352853254915341546052608450645063503250954065409140652085a652a690549053805391439562856290625062605280329341534154605260654065203210))).map Grid.toRows)
private def box27014_14_gram38_run0 : Option (Grid 12) := box27014_14_gram38_run0Rows.map Grid.ofRows
private theorem box27014_14_gram38_run0_eq : (box27014_14_gram37_left.bind (run row27014Orientation.signs 32 0x846384536352853254915341546052608450645063503250954065409140652085a652a690549053805391439562856290625062605280329341534154605260654065203210)) = box27014_14_gram38_run0 := by decide +kernel

private def box27014_14_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_14_gram38_run0.bind (run row27014Orientation.signs 3 0x846384536352))).map Grid.toRows)
private def box27014_14_gram38_run32 : Option (Grid 12) := box27014_14_gram38_run32Rows.map Grid.ofRows
private theorem box27014_14_gram38_run32_eq : (box27014_14_gram38_run0.bind (run row27014Orientation.signs 3 0x846384536352)) = box27014_14_gram38_run32 := by decide +kernel

private theorem box27014_14_gram38_run : box27014_14_gram37_left.bind (run row27014Orientation.signs 35 0x846384536352853254915341546052608450645063503250954065409140652085a652a690549053805391439562856290625062605280329341534154605260654065203210) = box27014_14_gram38_run32 :=
  run_from_eq row27014Orientation.signs 32 3 0x846384536352853254915341546052608450645063503250954065409140652085a652a690549053805391439562856290625062605280329341534154605260654065203210 box27014_14_gram38_run0_eq (box27014_14_gram38_run32_eq)

def box27014_14_gram38 : Tree 12 := .close 35 0x846384536352853254915341546052608450645063503250954065409140652085a652a690549053805391439562856290625062605280329341534154605260654065203210
private theorem box27014_14_gram38_checked : box27014_14_gram38.checkToFrom row27014Orientation.signs (fun _ => false) box27014_14_gram37_left = true :=
  Tree.checkToFrom_close_eq box27014_14_gram38_run (by decide +kernel)

private def box27014_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_14_gram37_right.bind (run row27014Orientation.signs 32 0x31949350954095868532504190315460935065406520321090539143956290629341504154606540652052a68576927691437681934150415460216065406140))).map Grid.toRows)
private def box27014_14_gram39_run0 : Option (Grid 12) := box27014_14_gram39_run0Rows.map Grid.ofRows
private theorem box27014_14_gram39_run0_eq : (box27014_14_gram37_right.bind (run row27014Orientation.signs 32 0x31949350954095868532504190315460935065406520321090539143956290629341504154606540652052a68576927691437681934150415460216065406140)) = box27014_14_gram39_run0 := by decide +kernel

private theorem box27014_14_gram39_run : box27014_14_gram37_right.bind (run row27014Orientation.signs 32 0x31949350954095868532504190315460935065406520321090539143956290629341504154606540652052a68576927691437681934150415460216065406140) = box27014_14_gram39_run0 :=
  box27014_14_gram39_run0_eq

def box27014_14_gram39 : Tree 12 := .close 32 0x31949350954095868532504190315460935065406520321090539143956290629341504154606540652052a68576927691437681934150415460216065406140
private theorem box27014_14_gram39_checked : box27014_14_gram39.checkToFrom row27014Orientation.signs (fun _ => false) box27014_14_gram37_right = true :=
  Tree.checkToFrom_close_eq box27014_14_gram39_run (by decide +kernel)

def box27014_14_gram37 : Tree 12 := .split 58 0x85a6927690645041546021602150654061406520a8b991436052768198619341504154606540614065209143605293415041546065406520605250415460654065206052504154606540652050415460654065209143506260529341654091435062546065406520936461435062605265406340 0 6 (88702164553052) box27014_14_gram38 box27014_14_gram39
private theorem box27014_14_gram37_checked : box27014_14_gram37.checkToFrom row27014Orientation.signs (fun _ => false) box27014_14_gram31_right = true :=
  Tree.checkToFrom_split_eq box27014_14_gram37_run box27014_14_gram37_left_eq box27014_14_gram37_right_eq box27014_14_gram38_checked box27014_14_gram39_checked

def box27014_14_gram31 : Tree 12 := .split 1 0x5062 4 6 (-73916127129659) box27014_14_gram32 box27014_14_gram37
private theorem box27014_14_gram31_checked : box27014_14_gram31.checkToFrom row27014Orientation.signs (fun _ => false) box27014_14_gram30_left = true :=
  Tree.checkToFrom_split_eq box27014_14_gram31_run box27014_14_gram31_left_eq box27014_14_gram31_right_eq box27014_14_gram32_checked box27014_14_gram37_checked

private theorem box27014_14_gram40_run : box27014_14_gram30_right.bind (run row27014Orientation.signs 0 0x0) = box27014_14_gram30_right :=
  run_from_zero row27014Orientation.signs 0 box27014_14_gram30_right

private def box27014_14_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_14_gram30_right 0 0 4 6 (-73916127129659) false).map Grid.toRows)
private def box27014_14_gram40_left : Option (Grid 12) := box27014_14_gram40_leftRows.map Grid.ofRows
private theorem box27014_14_gram40_left_eq : splitChild? row27014Orientation.signs box27014_14_gram30_right 0 0 4 6 (-73916127129659) false = box27014_14_gram40_left := by decide +kernel

private def box27014_14_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_14_gram30_right 0 0 4 6 (-73916127129659) true).map Grid.toRows)
private def box27014_14_gram40_right : Option (Grid 12) := box27014_14_gram40_rightRows.map Grid.ofRows
private theorem box27014_14_gram40_right_eq : splitChild? row27014Orientation.signs box27014_14_gram30_right 0 0 4 6 (-73916127129659) true = box27014_14_gram40_right := by decide +kernel

private def box27014_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_14_gram40_left.bind (run row27014Orientation.signs 3 0x614363406043))).map Grid.toRows)
private def box27014_14_gram41_run0 : Option (Grid 12) := box27014_14_gram41_run0Rows.map Grid.ofRows
private theorem box27014_14_gram41_run0_eq : (box27014_14_gram40_left.bind (run row27014Orientation.signs 3 0x614363406043)) = box27014_14_gram41_run0 := by decide +kernel

private theorem box27014_14_gram41_run : box27014_14_gram40_left.bind (run row27014Orientation.signs 3 0x614363406043) = box27014_14_gram41_run0 :=
  box27014_14_gram41_run0_eq

private def box27014_14_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_14_gram41_run0 0 0 0 6 (149106416840845) false).map Grid.toRows)
private def box27014_14_gram41_left : Option (Grid 12) := box27014_14_gram41_leftRows.map Grid.ofRows
private theorem box27014_14_gram41_left_eq : splitChild? row27014Orientation.signs box27014_14_gram41_run0 0 0 0 6 (149106416840845) false = box27014_14_gram41_left := by decide +kernel

private def box27014_14_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_14_gram41_run0 0 0 0 6 (149106416840845) true).map Grid.toRows)
private def box27014_14_gram41_right : Option (Grid 12) := box27014_14_gram41_rightRows.map Grid.ofRows
private theorem box27014_14_gram41_right_eq : splitChild? row27014Orientation.signs box27014_14_gram41_run0 0 0 0 6 (149106416840845) true = box27014_14_gram41_right := by decide +kernel

private def box27014_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_14_gram41_left.bind (run row27014Orientation.signs 11 0x42606420604242313280421042969276768121606140))).map Grid.toRows)
private def box27014_14_gram42_run0 : Option (Grid 12) := box27014_14_gram42_run0Rows.map Grid.ofRows
private theorem box27014_14_gram42_run0_eq : (box27014_14_gram41_left.bind (run row27014Orientation.signs 11 0x42606420604242313280421042969276768121606140)) = box27014_14_gram42_run0 := by decide +kernel

private theorem box27014_14_gram42_run : box27014_14_gram41_left.bind (run row27014Orientation.signs 11 0x42606420604242313280421042969276768121606140) = box27014_14_gram42_run0 :=
  box27014_14_gram42_run0_eq

def box27014_14_gram42 : Tree 12 := .close 11 0x42606420604242313280421042969276768121606140
private theorem box27014_14_gram42_checked : box27014_14_gram42.checkToFrom row27014Orientation.signs (fun _ => false) box27014_14_gram41_left = true :=
  Tree.checkToFrom_close_eq box27014_14_gram42_run (by decide +kernel)

private def box27014_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_14_gram41_right.bind (run row27014Orientation.signs 15 0x108680426042423132802180843042104296927680637681216063406140))).map Grid.toRows)
private def box27014_14_gram43_run0 : Option (Grid 12) := box27014_14_gram43_run0Rows.map Grid.ofRows
private theorem box27014_14_gram43_run0_eq : (box27014_14_gram41_right.bind (run row27014Orientation.signs 15 0x108680426042423132802180843042104296927680637681216063406140)) = box27014_14_gram43_run0 := by decide +kernel

private theorem box27014_14_gram43_run : box27014_14_gram41_right.bind (run row27014Orientation.signs 15 0x108680426042423132802180843042104296927680637681216063406140) = box27014_14_gram43_run0 :=
  box27014_14_gram43_run0_eq

def box27014_14_gram43 : Tree 12 := .close 15 0x108680426042423132802180843042104296927680637681216063406140
private theorem box27014_14_gram43_checked : box27014_14_gram43.checkToFrom row27014Orientation.signs (fun _ => false) box27014_14_gram41_right = true :=
  Tree.checkToFrom_close_eq box27014_14_gram43_run (by decide +kernel)

def box27014_14_gram41 : Tree 12 := .split 3 0x614363406043 0 6 (149106416840845) box27014_14_gram42 box27014_14_gram43
private theorem box27014_14_gram41_checked : box27014_14_gram41.checkToFrom row27014Orientation.signs (fun _ => false) box27014_14_gram40_left = true :=
  Tree.checkToFrom_split_eq box27014_14_gram41_run box27014_14_gram41_left_eq box27014_14_gram41_right_eq box27014_14_gram42_checked box27014_14_gram43_checked

private def box27014_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_14_gram40_right.bind (run row27014Orientation.signs 7 0x9062927693647681614360436340))).map Grid.toRows)
private def box27014_14_gram44_run0 : Option (Grid 12) := box27014_14_gram44_run0Rows.map Grid.ofRows
private theorem box27014_14_gram44_run0_eq : (box27014_14_gram40_right.bind (run row27014Orientation.signs 7 0x9062927693647681614360436340)) = box27014_14_gram44_run0 := by decide +kernel

private theorem box27014_14_gram44_run : box27014_14_gram40_right.bind (run row27014Orientation.signs 7 0x9062927693647681614360436340) = box27014_14_gram44_run0 :=
  box27014_14_gram44_run0_eq

private def box27014_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_14_gram44_run0 0 0 4 6 (-51347244694185) false).map Grid.toRows)
private def box27014_14_gram44_left : Option (Grid 12) := box27014_14_gram44_leftRows.map Grid.ofRows
private theorem box27014_14_gram44_left_eq : splitChild? row27014Orientation.signs box27014_14_gram44_run0 0 0 4 6 (-51347244694185) false = box27014_14_gram44_left := by decide +kernel

private def box27014_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_14_gram44_run0 0 0 4 6 (-51347244694185) true).map Grid.toRows)
private def box27014_14_gram44_right : Option (Grid 12) := box27014_14_gram44_rightRows.map Grid.ofRows
private theorem box27014_14_gram44_right_eq : splitChild? row27014Orientation.signs box27014_14_gram44_run0 0 0 4 6 (-51347244694185) true = box27014_14_gram44_right := by decide +kernel

private def box27014_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_14_gram44_left.bind (run row27014Orientation.signs 8 0x31909340914091309364906491436043))).map Grid.toRows)
private def box27014_14_gram45_run0 : Option (Grid 12) := box27014_14_gram45_run0Rows.map Grid.ofRows
private theorem box27014_14_gram45_run0_eq : (box27014_14_gram44_left.bind (run row27014Orientation.signs 8 0x31909340914091309364906491436043)) = box27014_14_gram45_run0 := by decide +kernel

private theorem box27014_14_gram45_run : box27014_14_gram44_left.bind (run row27014Orientation.signs 8 0x31909340914091309364906491436043) = box27014_14_gram45_run0 :=
  box27014_14_gram45_run0_eq

def box27014_14_gram45 : Tree 12 := .close 8 0x31909340914091309364906491436043
private theorem box27014_14_gram45_checked : box27014_14_gram45.checkToFrom row27014Orientation.signs (fun _ => false) box27014_14_gram44_left = true :=
  Tree.checkToFrom_close_eq box27014_14_gram45_run (by decide +kernel)

private def box27014_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_14_gram44_right.bind (run row27014Orientation.signs 12 0x934193409140904390629341936491649064614360436340))).map Grid.toRows)
private def box27014_14_gram46_run0 : Option (Grid 12) := box27014_14_gram46_run0Rows.map Grid.ofRows
private theorem box27014_14_gram46_run0_eq : (box27014_14_gram44_right.bind (run row27014Orientation.signs 12 0x934193409140904390629341936491649064614360436340)) = box27014_14_gram46_run0 := by decide +kernel

private theorem box27014_14_gram46_run : box27014_14_gram44_right.bind (run row27014Orientation.signs 12 0x934193409140904390629341936491649064614360436340) = box27014_14_gram46_run0 :=
  box27014_14_gram46_run0_eq

def box27014_14_gram46 : Tree 12 := .close 12 0x934193409140904390629341936491649064614360436340
private theorem box27014_14_gram46_checked : box27014_14_gram46.checkToFrom row27014Orientation.signs (fun _ => false) box27014_14_gram44_right = true :=
  Tree.checkToFrom_close_eq box27014_14_gram46_run (by decide +kernel)

def box27014_14_gram44 : Tree 12 := .split 7 0x9062927693647681614360436340 4 6 (-51347244694185) box27014_14_gram45 box27014_14_gram46
private theorem box27014_14_gram44_checked : box27014_14_gram44.checkToFrom row27014Orientation.signs (fun _ => false) box27014_14_gram40_right = true :=
  Tree.checkToFrom_split_eq box27014_14_gram44_run box27014_14_gram44_left_eq box27014_14_gram44_right_eq box27014_14_gram45_checked box27014_14_gram46_checked

def box27014_14_gram40 : Tree 12 := .split 0 0x0 4 6 (-73916127129659) box27014_14_gram41 box27014_14_gram44
private theorem box27014_14_gram40_checked : box27014_14_gram40.checkToFrom row27014Orientation.signs (fun _ => false) box27014_14_gram30_right = true :=
  Tree.checkToFrom_split_eq box27014_14_gram40_run box27014_14_gram40_left_eq box27014_14_gram40_right_eq box27014_14_gram41_checked box27014_14_gram44_checked

def box27014_14_gram30 : Tree 12 := .split 0 0x0 0 6 (114591972197698) box27014_14_gram31 box27014_14_gram40
private theorem box27014_14_gram30_checked : box27014_14_gram30.checkToFrom row27014Orientation.signs (fun _ => false) box27014_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box27014_14_gram30_run box27014_14_gram30_left_eq box27014_14_gram30_right_eq box27014_14_gram31_checked box27014_14_gram40_checked

def box27014_14_gram0 : Tree 12 := .split 5 0x215092b7b28761526052 4 6 (-119053892000608) box27014_14_gram1 box27014_14_gram30
private theorem box27014_14_gram0_checked : box27014_14_gram0.checkToFrom row27014Orientation.signs (fun _ => false) box27014_14_start = true :=
  Tree.checkToFrom_split_eq box27014_14_gram0_run box27014_14_gram0_left_eq box27014_14_gram0_right_eq box27014_14_gram1_checked box27014_14_gram30_checked

def box27014_14 : CoherenceTree 12 := .box box27014_14_gram0

theorem box27014_14_checked : box27014_14.withAngles row27014Pattern row27014Orientation.signs row27014Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27014Pattern) (s := row27014Orientation.signs) (cuts := row27014Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27014_14_gram0)
    box27014_14_start_eq box27014_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
