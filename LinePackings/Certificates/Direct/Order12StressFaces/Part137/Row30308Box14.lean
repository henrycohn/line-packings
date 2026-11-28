module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30308Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30308Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30308 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30308_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30308Pattern row30308Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box30308_14_start : Option (Grid 12) := box30308_14_startRows.map Grid.ofRows
private theorem box30308_14_start_eq : (some (angleStart row30308Pattern row30308Cuts (208959985835573, 209329421742506))) = box30308_14_start := by decide +kernel

private def box30308_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_14_start.bind (run row30308Orientation.signs 5 0xba7691a48753657254a1))).map Grid.toRows)
private def box30308_14_gram0_run0 : Option (Grid 12) := box30308_14_gram0_run0Rows.map Grid.ofRows
private theorem box30308_14_gram0_run0_eq : (box30308_14_start.bind (run row30308Orientation.signs 5 0xba7691a48753657254a1)) = box30308_14_gram0_run0 := by decide +kernel

private theorem box30308_14_gram0_run : box30308_14_start.bind (run row30308Orientation.signs 5 0xba7691a48753657254a1) = box30308_14_gram0_run0 :=
  box30308_14_gram0_run0_eq

private def box30308_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_14_gram0_run0 0 0 7 11 (113890835932555) false).map Grid.toRows)
private def box30308_14_gram0_left : Option (Grid 12) := box30308_14_gram0_leftRows.map Grid.ofRows
private theorem box30308_14_gram0_left_eq : splitChild? row30308Orientation.signs box30308_14_gram0_run0 0 0 7 11 (113890835932555) false = box30308_14_gram0_left := by decide +kernel

private def box30308_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_14_gram0_run0 0 0 7 11 (113890835932555) true).map Grid.toRows)
private def box30308_14_gram0_right : Option (Grid 12) := box30308_14_gram0_rightRows.map Grid.ofRows
private theorem box30308_14_gram0_right_eq : splitChild? row30308Orientation.signs box30308_14_gram0_run0 0 0 7 11 (113890835932555) true = box30308_14_gram0_right := by decide +kernel

private theorem box30308_14_gram1_run : box30308_14_gram0_left.bind (run row30308Orientation.signs 0 0x0) = box30308_14_gram0_left :=
  run_from_zero row30308Orientation.signs 0 box30308_14_gram0_left

private def box30308_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_14_gram0_left 0 0 10 11 (117249782644779) false).map Grid.toRows)
private def box30308_14_gram1_left : Option (Grid 12) := box30308_14_gram1_leftRows.map Grid.ofRows
private theorem box30308_14_gram1_left_eq : splitChild? row30308Orientation.signs box30308_14_gram0_left 0 0 10 11 (117249782644779) false = box30308_14_gram1_left := by decide +kernel

private def box30308_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_14_gram0_left 0 0 10 11 (117249782644779) true).map Grid.toRows)
private def box30308_14_gram1_right : Option (Grid 12) := box30308_14_gram1_rightRows.map Grid.ofRows
private theorem box30308_14_gram1_right_eq : splitChild? row30308Orientation.signs box30308_14_gram0_left 0 0 10 11 (117249782644779) true = box30308_14_gram1_right := by decide +kernel

private def box30308_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_14_gram1_left.bind (run row30308Orientation.signs 4 0xb194a3b8b4a8b1a8))).map Grid.toRows)
private def box30308_14_gram2_run0 : Option (Grid 12) := box30308_14_gram2_run0Rows.map Grid.ofRows
private theorem box30308_14_gram2_run0_eq : (box30308_14_gram1_left.bind (run row30308Orientation.signs 4 0xb194a3b8b4a8b1a8)) = box30308_14_gram2_run0 := by decide +kernel

private theorem box30308_14_gram2_run : box30308_14_gram1_left.bind (run row30308Orientation.signs 4 0xb194a3b8b4a8b1a8) = box30308_14_gram2_run0 :=
  box30308_14_gram2_run0_eq

private def box30308_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_14_gram2_run0 0 0 7 11 (71334599095632) false).map Grid.toRows)
private def box30308_14_gram2_left : Option (Grid 12) := box30308_14_gram2_leftRows.map Grid.ofRows
private theorem box30308_14_gram2_left_eq : splitChild? row30308Orientation.signs box30308_14_gram2_run0 0 0 7 11 (71334599095632) false = box30308_14_gram2_left := by decide +kernel

private def box30308_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_14_gram2_run0 0 0 7 11 (71334599095632) true).map Grid.toRows)
private def box30308_14_gram2_right : Option (Grid 12) := box30308_14_gram2_rightRows.map Grid.ofRows
private theorem box30308_14_gram2_right_eq : splitChild? row30308Orientation.signs box30308_14_gram2_run0 0 0 7 11 (71334599095632) true = box30308_14_gram2_right := by decide +kernel

private def box30308_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_14_gram2_left.bind (run row30308Orientation.signs 2 0xa2b6b276))).map Grid.toRows)
private def box30308_14_gram3_run0 : Option (Grid 12) := box30308_14_gram3_run0Rows.map Grid.ofRows
private theorem box30308_14_gram3_run0_eq : (box30308_14_gram2_left.bind (run row30308Orientation.signs 2 0xa2b6b276)) = box30308_14_gram3_run0 := by decide +kernel

private theorem box30308_14_gram3_run : box30308_14_gram2_left.bind (run row30308Orientation.signs 2 0xa2b6b276) = box30308_14_gram3_run0 :=
  box30308_14_gram3_run0_eq

private def box30308_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_14_gram3_run0 0 0 10 11 (74983650737726) false).map Grid.toRows)
private def box30308_14_gram3_left : Option (Grid 12) := box30308_14_gram3_leftRows.map Grid.ofRows
private theorem box30308_14_gram3_left_eq : splitChild? row30308Orientation.signs box30308_14_gram3_run0 0 0 10 11 (74983650737726) false = box30308_14_gram3_left := by decide +kernel

private def box30308_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_14_gram3_run0 0 0 10 11 (74983650737726) true).map Grid.toRows)
private def box30308_14_gram3_right : Option (Grid 12) := box30308_14_gram3_rightRows.map Grid.ofRows
private theorem box30308_14_gram3_right_eq : splitChild? row30308Orientation.signs box30308_14_gram3_run0 0 0 10 11 (74983650737726) true = box30308_14_gram3_right := by decide +kernel

private def box30308_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_14_gram3_left.bind (run row30308Orientation.signs 5 0x43ba43b9b4a9a3b8a3b7))).map Grid.toRows)
private def box30308_14_gram4_run0 : Option (Grid 12) := box30308_14_gram4_run0Rows.map Grid.ofRows
private theorem box30308_14_gram4_run0_eq : (box30308_14_gram3_left.bind (run row30308Orientation.signs 5 0x43ba43b9b4a9a3b8a3b7)) = box30308_14_gram4_run0 := by decide +kernel

private theorem box30308_14_gram4_run : box30308_14_gram3_left.bind (run row30308Orientation.signs 5 0x43ba43b9b4a9a3b8a3b7) = box30308_14_gram4_run0 :=
  box30308_14_gram4_run0_eq

def box30308_14_gram4 : Tree 12 := .close 5 0x43ba43b9b4a9a3b8a3b7
private theorem box30308_14_gram4_checked : box30308_14_gram4.checkToFrom row30308Orientation.signs (fun _ => false) box30308_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box30308_14_gram4_run (by decide +kernel)

private def box30308_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_14_gram3_right.bind (run row30308Orientation.signs 1 0xb5a6))).map Grid.toRows)
private def box30308_14_gram5_run0 : Option (Grid 12) := box30308_14_gram5_run0Rows.map Grid.ofRows
private theorem box30308_14_gram5_run0_eq : (box30308_14_gram3_right.bind (run row30308Orientation.signs 1 0xb5a6)) = box30308_14_gram5_run0 := by decide +kernel

private theorem box30308_14_gram5_run : box30308_14_gram3_right.bind (run row30308Orientation.signs 1 0xb5a6) = box30308_14_gram5_run0 :=
  box30308_14_gram5_run0_eq

private def box30308_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_14_gram5_run0 0 0 7 11 (50056480677171) false).map Grid.toRows)
private def box30308_14_gram5_left : Option (Grid 12) := box30308_14_gram5_leftRows.map Grid.ofRows
private theorem box30308_14_gram5_left_eq : splitChild? row30308Orientation.signs box30308_14_gram5_run0 0 0 7 11 (50056480677171) false = box30308_14_gram5_left := by decide +kernel

private def box30308_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_14_gram5_run0 0 0 7 11 (50056480677171) true).map Grid.toRows)
private def box30308_14_gram5_right : Option (Grid 12) := box30308_14_gram5_rightRows.map Grid.ofRows
private theorem box30308_14_gram5_right_eq : splitChild? row30308Orientation.signs box30308_14_gram5_run0 0 0 7 11 (50056480677171) true = box30308_14_gram5_right := by decide +kernel

private def box30308_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_14_gram5_left.bind (run row30308Orientation.signs 16 0xb17671b561b5b1a5b17571b371b26152213031ba21baa3b732b7b5a7b597b276))).map Grid.toRows)
private def box30308_14_gram6_run0 : Option (Grid 12) := box30308_14_gram6_run0Rows.map Grid.ofRows
private theorem box30308_14_gram6_run0_eq : (box30308_14_gram5_left.bind (run row30308Orientation.signs 16 0xb17671b561b5b1a5b17571b371b26152213031ba21baa3b732b7b5a7b597b276)) = box30308_14_gram6_run0 := by decide +kernel

private theorem box30308_14_gram6_run : box30308_14_gram5_left.bind (run row30308Orientation.signs 16 0xb17671b561b5b1a5b17571b371b26152213031ba21baa3b732b7b5a7b597b276) = box30308_14_gram6_run0 :=
  box30308_14_gram6_run0_eq

def box30308_14_gram6 : Tree 12 := .close 16 0xb17671b561b5b1a5b17571b371b26152213031ba21baa3b732b7b5a7b597b276
private theorem box30308_14_gram6_checked : box30308_14_gram6.checkToFrom row30308Orientation.signs (fun _ => false) box30308_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box30308_14_gram6_run (by decide +kernel)

private def box30308_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_14_gram5_right.bind (run row30308Orientation.signs 3 0xb597957393b7))).map Grid.toRows)
private def box30308_14_gram7_run0 : Option (Grid 12) := box30308_14_gram7_run0Rows.map Grid.ofRows
private theorem box30308_14_gram7_run0_eq : (box30308_14_gram5_right.bind (run row30308Orientation.signs 3 0xb597957393b7)) = box30308_14_gram7_run0 := by decide +kernel

private theorem box30308_14_gram7_run : box30308_14_gram5_right.bind (run row30308Orientation.signs 3 0xb597957393b7) = box30308_14_gram7_run0 :=
  box30308_14_gram7_run0_eq

private def box30308_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_14_gram7_run0 0 0 10 11 (96116716691252) false).map Grid.toRows)
private def box30308_14_gram7_left : Option (Grid 12) := box30308_14_gram7_leftRows.map Grid.ofRows
private theorem box30308_14_gram7_left_eq : splitChild? row30308Orientation.signs box30308_14_gram7_run0 0 0 10 11 (96116716691252) false = box30308_14_gram7_left := by decide +kernel

private def box30308_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_14_gram7_run0 0 0 10 11 (96116716691252) true).map Grid.toRows)
private def box30308_14_gram7_right : Option (Grid 12) := box30308_14_gram7_rightRows.map Grid.ofRows
private theorem box30308_14_gram7_right_eq : splitChild? row30308Orientation.signs box30308_14_gram7_run0 0 0 10 11 (96116716691252) true = box30308_14_gram7_right := by decide +kernel

private def box30308_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_14_gram7_left.bind (run row30308Orientation.signs 2 0x75bab5a7))).map Grid.toRows)
private def box30308_14_gram8_run0 : Option (Grid 12) := box30308_14_gram8_run0Rows.map Grid.ofRows
private theorem box30308_14_gram8_run0_eq : (box30308_14_gram7_left.bind (run row30308Orientation.signs 2 0x75bab5a7)) = box30308_14_gram8_run0 := by decide +kernel

private theorem box30308_14_gram8_run : box30308_14_gram7_left.bind (run row30308Orientation.signs 2 0x75bab5a7) = box30308_14_gram8_run0 :=
  box30308_14_gram8_run0_eq

def box30308_14_gram8 : Tree 12 := .close 2 0x75bab5a7
private theorem box30308_14_gram8_checked : box30308_14_gram8.checkToFrom row30308Orientation.signs (fun _ => false) box30308_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box30308_14_gram8_run (by decide +kernel)

private def box30308_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_14_gram7_right.bind (run row30308Orientation.signs 5 0x927696b7b27686ba76ba))).map Grid.toRows)
private def box30308_14_gram9_run0 : Option (Grid 12) := box30308_14_gram9_run0Rows.map Grid.ofRows
private theorem box30308_14_gram9_run0_eq : (box30308_14_gram7_right.bind (run row30308Orientation.signs 5 0x927696b7b27686ba76ba)) = box30308_14_gram9_run0 := by decide +kernel

private theorem box30308_14_gram9_run : box30308_14_gram7_right.bind (run row30308Orientation.signs 5 0x927696b7b27686ba76ba) = box30308_14_gram9_run0 :=
  box30308_14_gram9_run0_eq

private def box30308_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_14_gram9_run0 0 0 7 11 (60695539886401) false).map Grid.toRows)
private def box30308_14_gram9_left : Option (Grid 12) := box30308_14_gram9_leftRows.map Grid.ofRows
private theorem box30308_14_gram9_left_eq : splitChild? row30308Orientation.signs box30308_14_gram9_run0 0 0 7 11 (60695539886401) false = box30308_14_gram9_left := by decide +kernel

private def box30308_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_14_gram9_run0 0 0 7 11 (60695539886401) true).map Grid.toRows)
private def box30308_14_gram9_right : Option (Grid 12) := box30308_14_gram9_rightRows.map Grid.ofRows
private theorem box30308_14_gram9_right_eq : splitChild? row30308Orientation.signs box30308_14_gram9_run0 0 0 7 11 (60695539886401) true = box30308_14_gram9_right := by decide +kernel

private def box30308_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_14_gram9_left.bind (run row30308Orientation.signs 17 0x41b991b7b487b176917671b561b5b1a5615287ba76ba65ba21ba65b7b5a7b59787b6))).map Grid.toRows)
private def box30308_14_gram10_run0 : Option (Grid 12) := box30308_14_gram10_run0Rows.map Grid.ofRows
private theorem box30308_14_gram10_run0_eq : (box30308_14_gram9_left.bind (run row30308Orientation.signs 17 0x41b991b7b487b176917671b561b5b1a5615287ba76ba65ba21ba65b7b5a7b59787b6)) = box30308_14_gram10_run0 := by decide +kernel

private theorem box30308_14_gram10_run : box30308_14_gram9_left.bind (run row30308Orientation.signs 17 0x41b991b7b487b176917671b561b5b1a5615287ba76ba65ba21ba65b7b5a7b59787b6) = box30308_14_gram10_run0 :=
  box30308_14_gram10_run0_eq

def box30308_14_gram10 : Tree 12 := .close 17 0x41b991b7b487b176917671b561b5b1a5615287ba76ba65ba21ba65b7b5a7b59787b6
private theorem box30308_14_gram10_checked : box30308_14_gram10.checkToFrom row30308Orientation.signs (fun _ => false) box30308_14_gram9_left = true :=
  Tree.checkToFrom_close_eq box30308_14_gram10_run (by decide +kernel)

private def box30308_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_14_gram9_right.bind (run row30308Orientation.signs 24 0x932121303120321093b792b732b731a7a397b27672b571b521b5b1a5b385ba7576ba85ba21ba53b7a2b7b5a7b597b573))).map Grid.toRows)
private def box30308_14_gram11_run0 : Option (Grid 12) := box30308_14_gram11_run0Rows.map Grid.ofRows
private theorem box30308_14_gram11_run0_eq : (box30308_14_gram9_right.bind (run row30308Orientation.signs 24 0x932121303120321093b792b732b731a7a397b27672b571b521b5b1a5b385ba7576ba85ba21ba53b7a2b7b5a7b597b573)) = box30308_14_gram11_run0 := by decide +kernel

private theorem box30308_14_gram11_run : box30308_14_gram9_right.bind (run row30308Orientation.signs 24 0x932121303120321093b792b732b731a7a397b27672b571b521b5b1a5b385ba7576ba85ba21ba53b7a2b7b5a7b597b573) = box30308_14_gram11_run0 :=
  box30308_14_gram11_run0_eq

def box30308_14_gram11 : Tree 12 := .close 24 0x932121303120321093b792b732b731a7a397b27672b571b521b5b1a5b385ba7576ba85ba21ba53b7a2b7b5a7b597b573
private theorem box30308_14_gram11_checked : box30308_14_gram11.checkToFrom row30308Orientation.signs (fun _ => false) box30308_14_gram9_right = true :=
  Tree.checkToFrom_close_eq box30308_14_gram11_run (by decide +kernel)

def box30308_14_gram9 : Tree 12 := .split 5 0x927696b7b27686ba76ba 7 11 (60695539886401) box30308_14_gram10 box30308_14_gram11
private theorem box30308_14_gram9_checked : box30308_14_gram9.checkToFrom row30308Orientation.signs (fun _ => false) box30308_14_gram7_right = true :=
  Tree.checkToFrom_split_eq box30308_14_gram9_run box30308_14_gram9_left_eq box30308_14_gram9_right_eq box30308_14_gram10_checked box30308_14_gram11_checked

def box30308_14_gram7 : Tree 12 := .split 3 0xb597957393b7 10 11 (96116716691252) box30308_14_gram8 box30308_14_gram9
private theorem box30308_14_gram7_checked : box30308_14_gram7.checkToFrom row30308Orientation.signs (fun _ => false) box30308_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box30308_14_gram7_run box30308_14_gram7_left_eq box30308_14_gram7_right_eq box30308_14_gram8_checked box30308_14_gram9_checked

def box30308_14_gram5 : Tree 12 := .split 1 0xb5a6 7 11 (50056480677171) box30308_14_gram6 box30308_14_gram7
private theorem box30308_14_gram5_checked : box30308_14_gram5.checkToFrom row30308Orientation.signs (fun _ => false) box30308_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box30308_14_gram5_run box30308_14_gram5_left_eq box30308_14_gram5_right_eq box30308_14_gram6_checked box30308_14_gram7_checked

def box30308_14_gram3 : Tree 12 := .split 2 0xa2b6b276 10 11 (74983650737726) box30308_14_gram4 box30308_14_gram5
private theorem box30308_14_gram3_checked : box30308_14_gram3.checkToFrom row30308Orientation.signs (fun _ => false) box30308_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box30308_14_gram3_run box30308_14_gram3_left_eq box30308_14_gram3_right_eq box30308_14_gram4_checked box30308_14_gram5_checked

private def box30308_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_14_gram2_right.bind (run row30308Orientation.signs 3 0x957393b7b573))).map Grid.toRows)
private def box30308_14_gram12_run0 : Option (Grid 12) := box30308_14_gram12_run0Rows.map Grid.ofRows
private theorem box30308_14_gram12_run0_eq : (box30308_14_gram2_right.bind (run row30308Orientation.signs 3 0x957393b7b573)) = box30308_14_gram12_run0 := by decide +kernel

private theorem box30308_14_gram12_run : box30308_14_gram2_right.bind (run row30308Orientation.signs 3 0x957393b7b573) = box30308_14_gram12_run0 :=
  box30308_14_gram12_run0_eq

private def box30308_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_14_gram12_run0 0 0 10 11 (74983650737726) false).map Grid.toRows)
private def box30308_14_gram12_left : Option (Grid 12) := box30308_14_gram12_leftRows.map Grid.ofRows
private theorem box30308_14_gram12_left_eq : splitChild? row30308Orientation.signs box30308_14_gram12_run0 0 0 10 11 (74983650737726) false = box30308_14_gram12_left := by decide +kernel

private def box30308_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_14_gram12_run0 0 0 10 11 (74983650737726) true).map Grid.toRows)
private def box30308_14_gram12_right : Option (Grid 12) := box30308_14_gram12_rightRows.map Grid.ofRows
private theorem box30308_14_gram12_right_eq : splitChild? row30308Orientation.signs box30308_14_gram12_run0 0 0 10 11 (74983650737726) true = box30308_14_gram12_right := by decide +kernel

private def box30308_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_14_gram12_left.bind (run row30308Orientation.signs 13 0xb3a9a3b893b7b7a4b3a4a4b343baa4b974b943b9b4a9a3b8b4a8))).map Grid.toRows)
private def box30308_14_gram13_run0 : Option (Grid 12) := box30308_14_gram13_run0Rows.map Grid.ofRows
private theorem box30308_14_gram13_run0_eq : (box30308_14_gram12_left.bind (run row30308Orientation.signs 13 0xb3a9a3b893b7b7a4b3a4a4b343baa4b974b943b9b4a9a3b8b4a8)) = box30308_14_gram13_run0 := by decide +kernel

private theorem box30308_14_gram13_run : box30308_14_gram12_left.bind (run row30308Orientation.signs 13 0xb3a9a3b893b7b7a4b3a4a4b343baa4b974b943b9b4a9a3b8b4a8) = box30308_14_gram13_run0 :=
  box30308_14_gram13_run0_eq

def box30308_14_gram13 : Tree 12 := .close 13 0xb3a9a3b893b7b7a4b3a4a4b343baa4b974b943b9b4a9a3b8b4a8
private theorem box30308_14_gram13_checked : box30308_14_gram13.checkToFrom row30308Orientation.signs (fun _ => false) box30308_14_gram12_left = true :=
  Tree.checkToFrom_close_eq box30308_14_gram13_run (by decide +kernel)

private def box30308_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_14_gram12_right.bind (run row30308Orientation.signs 2 0x63a886ba))).map Grid.toRows)
private def box30308_14_gram14_run0 : Option (Grid 12) := box30308_14_gram14_run0Rows.map Grid.ofRows
private theorem box30308_14_gram14_run0_eq : (box30308_14_gram12_right.bind (run row30308Orientation.signs 2 0x63a886ba)) = box30308_14_gram14_run0 := by decide +kernel

private theorem box30308_14_gram14_run : box30308_14_gram12_right.bind (run row30308Orientation.signs 2 0x63a886ba) = box30308_14_gram14_run0 :=
  box30308_14_gram14_run0_eq

private def box30308_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_14_gram14_run0 0 0 7 11 (92612717514093) false).map Grid.toRows)
private def box30308_14_gram14_left : Option (Grid 12) := box30308_14_gram14_leftRows.map Grid.ofRows
private theorem box30308_14_gram14_left_eq : splitChild? row30308Orientation.signs box30308_14_gram14_run0 0 0 7 11 (92612717514093) false = box30308_14_gram14_left := by decide +kernel

private def box30308_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_14_gram14_run0 0 0 7 11 (92612717514093) true).map Grid.toRows)
private def box30308_14_gram14_right : Option (Grid 12) := box30308_14_gram14_rightRows.map Grid.ofRows
private theorem box30308_14_gram14_right_eq : splitChild? row30308Orientation.signs box30308_14_gram14_run0 0 0 7 11 (92612717514093) true = box30308_14_gram14_right := by decide +kernel

private def box30308_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_14_gram14_left.bind (run row30308Orientation.signs 13 0xb19474b94297b487875353b792b7b5979276957396b793b7b276))).map Grid.toRows)
private def box30308_14_gram15_run0 : Option (Grid 12) := box30308_14_gram15_run0Rows.map Grid.ofRows
private theorem box30308_14_gram15_run0_eq : (box30308_14_gram14_left.bind (run row30308Orientation.signs 13 0xb19474b94297b487875353b792b7b5979276957396b793b7b276)) = box30308_14_gram15_run0 := by decide +kernel

private theorem box30308_14_gram15_run : box30308_14_gram14_left.bind (run row30308Orientation.signs 13 0xb19474b94297b487875353b792b7b5979276957396b793b7b276) = box30308_14_gram15_run0 :=
  box30308_14_gram15_run0_eq

private def box30308_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_14_gram15_run0 0 0 10 11 (96116716691252) false).map Grid.toRows)
private def box30308_14_gram15_left : Option (Grid 12) := box30308_14_gram15_leftRows.map Grid.ofRows
private theorem box30308_14_gram15_left_eq : splitChild? row30308Orientation.signs box30308_14_gram15_run0 0 0 10 11 (96116716691252) false = box30308_14_gram15_left := by decide +kernel

private def box30308_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_14_gram15_run0 0 0 10 11 (96116716691252) true).map Grid.toRows)
private def box30308_14_gram15_right : Option (Grid 12) := box30308_14_gram15_rightRows.map Grid.ofRows
private theorem box30308_14_gram15_right_eq : splitChild? row30308Orientation.signs box30308_14_gram15_run0 0 0 10 11 (96116716691252) true = box30308_14_gram15_right := by decide +kernel

private def box30308_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_14_gram15_left.bind (run row30308Orientation.signs 3 0x75b995b7b5a7))).map Grid.toRows)
private def box30308_14_gram16_run0 : Option (Grid 12) := box30308_14_gram16_run0Rows.map Grid.ofRows
private theorem box30308_14_gram16_run0_eq : (box30308_14_gram15_left.bind (run row30308Orientation.signs 3 0x75b995b7b5a7)) = box30308_14_gram16_run0 := by decide +kernel

private theorem box30308_14_gram16_run : box30308_14_gram15_left.bind (run row30308Orientation.signs 3 0x75b995b7b5a7) = box30308_14_gram16_run0 :=
  box30308_14_gram16_run0_eq

def box30308_14_gram16 : Tree 12 := .close 3 0x75b995b7b5a7
private theorem box30308_14_gram16_checked : box30308_14_gram16.checkToFrom row30308Orientation.signs (fun _ => false) box30308_14_gram15_left = true :=
  Tree.checkToFrom_close_eq box30308_14_gram16_run (by decide +kernel)

private def box30308_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_14_gram15_right.bind (run row30308Orientation.signs 12 0x719595b7427665b3957364b863a893b7b57386bab3a8a3b7))).map Grid.toRows)
private def box30308_14_gram17_run0 : Option (Grid 12) := box30308_14_gram17_run0Rows.map Grid.ofRows
private theorem box30308_14_gram17_run0_eq : (box30308_14_gram15_right.bind (run row30308Orientation.signs 12 0x719595b7427665b3957364b863a893b7b57386bab3a8a3b7)) = box30308_14_gram17_run0 := by decide +kernel

private theorem box30308_14_gram17_run : box30308_14_gram15_right.bind (run row30308Orientation.signs 12 0x719595b7427665b3957364b863a893b7b57386bab3a8a3b7) = box30308_14_gram17_run0 :=
  box30308_14_gram17_run0_eq

private def box30308_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_14_gram17_run0 0 0 7 11 (81973658304862) false).map Grid.toRows)
private def box30308_14_gram17_left : Option (Grid 12) := box30308_14_gram17_leftRows.map Grid.ofRows
private theorem box30308_14_gram17_left_eq : splitChild? row30308Orientation.signs box30308_14_gram17_run0 0 0 7 11 (81973658304862) false = box30308_14_gram17_left := by decide +kernel

private def box30308_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_14_gram17_run0 0 0 7 11 (81973658304862) true).map Grid.toRows)
private def box30308_14_gram17_right : Option (Grid 12) := box30308_14_gram17_rightRows.map Grid.ofRows
private theorem box30308_14_gram17_right_eq : splitChild? row30308Orientation.signs box30308_14_gram17_run0 0 0 7 11 (81973658304862) true = box30308_14_gram17_right := by decide +kernel

private def box30308_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_14_gram17_left.bind (run row30308Orientation.signs 32 0x7241742174b971b991b721b7b1a691a671b5b1a4b194b472425174b961a954b7619791a671b5b1942174b573b472617261524251b3a854b721b76197b48771b5b1a57195a3759175b5738753b3a896b795b7a3b753b7b597b276))).map Grid.toRows)
private def box30308_14_gram18_run0 : Option (Grid 12) := box30308_14_gram18_run0Rows.map Grid.ofRows
private theorem box30308_14_gram18_run0_eq : (box30308_14_gram17_left.bind (run row30308Orientation.signs 32 0x7241742174b971b991b721b7b1a691a671b5b1a4b194b472425174b961a954b7619791a671b5b1942174b573b472617261524251b3a854b721b76197b48771b5b1a57195a3759175b5738753b3a896b795b7a3b753b7b597b276)) = box30308_14_gram18_run0 := by decide +kernel

private def box30308_14_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_14_gram18_run0.bind (run row30308Orientation.signs 13 0x7241742174b971b991b721b7b1a691a671b5b1a4b194b4724251))).map Grid.toRows)
private def box30308_14_gram18_run32 : Option (Grid 12) := box30308_14_gram18_run32Rows.map Grid.ofRows
private theorem box30308_14_gram18_run32_eq : (box30308_14_gram18_run0.bind (run row30308Orientation.signs 13 0x7241742174b971b991b721b7b1a691a671b5b1a4b194b4724251)) = box30308_14_gram18_run32 := by decide +kernel

private theorem box30308_14_gram18_run : box30308_14_gram17_left.bind (run row30308Orientation.signs 45 0x7241742174b971b991b721b7b1a691a671b5b1a4b194b472425174b961a954b7619791a671b5b1942174b573b472617261524251b3a854b721b76197b48771b5b1a57195a3759175b5738753b3a896b795b7a3b753b7b597b276) = box30308_14_gram18_run32 :=
  run_from_eq row30308Orientation.signs 32 13 0x7241742174b971b991b721b7b1a691a671b5b1a4b194b472425174b961a954b7619791a671b5b1942174b573b472617261524251b3a854b721b76197b48771b5b1a57195a3759175b5738753b3a896b795b7a3b753b7b597b276 box30308_14_gram18_run0_eq (box30308_14_gram18_run32_eq)

def box30308_14_gram18 : Tree 12 := .close 45 0x7241742174b971b991b721b7b1a691a671b5b1a4b194b472425174b961a954b7619791a671b5b1942174b573b472617261524251b3a854b721b76197b48771b5b1a57195a3759175b5738753b3a896b795b7a3b753b7b597b276
private theorem box30308_14_gram18_checked : box30308_14_gram18.checkToFrom row30308Orientation.signs (fun _ => false) box30308_14_gram17_left = true :=
  Tree.checkToFrom_close_eq box30308_14_gram18_run (by decide +kernel)

private def box30308_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_14_gram17_right.bind (run row30308Orientation.signs 15 0x76946472746276424271425174b964b896b754b721b7b48771b5b1a5b573))).map Grid.toRows)
private def box30308_14_gram19_run0 : Option (Grid 12) := box30308_14_gram19_run0Rows.map Grid.ofRows
private theorem box30308_14_gram19_run0_eq : (box30308_14_gram17_right.bind (run row30308Orientation.signs 15 0x76946472746276424271425174b964b896b754b721b7b48771b5b1a5b573)) = box30308_14_gram19_run0 := by decide +kernel

private theorem box30308_14_gram19_run : box30308_14_gram17_right.bind (run row30308Orientation.signs 15 0x76946472746276424271425174b964b896b754b721b7b48771b5b1a5b573) = box30308_14_gram19_run0 :=
  box30308_14_gram19_run0_eq

def box30308_14_gram19 : Tree 12 := .close 15 0x76946472746276424271425174b964b896b754b721b7b48771b5b1a5b573
private theorem box30308_14_gram19_checked : box30308_14_gram19.checkToFrom row30308Orientation.signs (fun _ => false) box30308_14_gram17_right = true :=
  Tree.checkToFrom_close_eq box30308_14_gram19_run (by decide +kernel)

def box30308_14_gram17 : Tree 12 := .split 12 0x719595b7427665b3957364b863a893b7b57386bab3a8a3b7 7 11 (81973658304862) box30308_14_gram18 box30308_14_gram19
private theorem box30308_14_gram17_checked : box30308_14_gram17.checkToFrom row30308Orientation.signs (fun _ => false) box30308_14_gram15_right = true :=
  Tree.checkToFrom_split_eq box30308_14_gram17_run box30308_14_gram17_left_eq box30308_14_gram17_right_eq box30308_14_gram18_checked box30308_14_gram19_checked

def box30308_14_gram15 : Tree 12 := .split 13 0xb19474b94297b487875353b792b7b5979276957396b793b7b276 10 11 (96116716691252) box30308_14_gram16 box30308_14_gram17
private theorem box30308_14_gram15_checked : box30308_14_gram15.checkToFrom row30308Orientation.signs (fun _ => false) box30308_14_gram14_left = true :=
  Tree.checkToFrom_split_eq box30308_14_gram15_run box30308_14_gram15_left_eq box30308_14_gram15_right_eq box30308_14_gram16_checked box30308_14_gram17_checked

private def box30308_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_14_gram14_right.bind (run row30308Orientation.signs 29 0x746276424271425174b964b842b721b754a74297b487b276927671b5b1a5b1a4b1947194917496b3b573875376b974b963b753b7b597b397b487))).map Grid.toRows)
private def box30308_14_gram20_run0 : Option (Grid 12) := box30308_14_gram20_run0Rows.map Grid.ofRows
private theorem box30308_14_gram20_run0_eq : (box30308_14_gram14_right.bind (run row30308Orientation.signs 29 0x746276424271425174b964b842b721b754a74297b487b276927671b5b1a5b1a4b1947194917496b3b573875376b974b963b753b7b597b397b487)) = box30308_14_gram20_run0 := by decide +kernel

private theorem box30308_14_gram20_run : box30308_14_gram14_right.bind (run row30308Orientation.signs 29 0x746276424271425174b964b842b721b754a74297b487b276927671b5b1a5b1a4b1947194917496b3b573875376b974b963b753b7b597b397b487) = box30308_14_gram20_run0 :=
  box30308_14_gram20_run0_eq

def box30308_14_gram20 : Tree 12 := .close 29 0x746276424271425174b964b842b721b754a74297b487b276927671b5b1a5b1a4b1947194917496b3b573875376b974b963b753b7b597b397b487
private theorem box30308_14_gram20_checked : box30308_14_gram20.checkToFrom row30308Orientation.signs (fun _ => false) box30308_14_gram14_right = true :=
  Tree.checkToFrom_close_eq box30308_14_gram20_run (by decide +kernel)

def box30308_14_gram14 : Tree 12 := .split 2 0x63a886ba 7 11 (92612717514093) box30308_14_gram15 box30308_14_gram20
private theorem box30308_14_gram14_checked : box30308_14_gram14.checkToFrom row30308Orientation.signs (fun _ => false) box30308_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box30308_14_gram14_run box30308_14_gram14_left_eq box30308_14_gram14_right_eq box30308_14_gram15_checked box30308_14_gram20_checked

def box30308_14_gram12 : Tree 12 := .split 3 0x957393b7b573 10 11 (74983650737726) box30308_14_gram13 box30308_14_gram14
private theorem box30308_14_gram12_checked : box30308_14_gram12.checkToFrom row30308Orientation.signs (fun _ => false) box30308_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box30308_14_gram12_run box30308_14_gram12_left_eq box30308_14_gram12_right_eq box30308_14_gram13_checked box30308_14_gram14_checked

def box30308_14_gram2 : Tree 12 := .split 4 0xb194a3b8b4a8b1a8 7 11 (71334599095632) box30308_14_gram3 box30308_14_gram12
private theorem box30308_14_gram2_checked : box30308_14_gram2.checkToFrom row30308Orientation.signs (fun _ => false) box30308_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box30308_14_gram2_run box30308_14_gram2_left_eq box30308_14_gram2_right_eq box30308_14_gram3_checked box30308_14_gram12_checked

private def box30308_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_14_gram1_right.bind (run row30308Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box30308_14_gram21_run0 : Option (Grid 12) := box30308_14_gram21_run0Rows.map Grid.ofRows
private theorem box30308_14_gram21_run0_eq : (box30308_14_gram1_right.bind (run row30308Orientation.signs 1 0xb4a9)) = box30308_14_gram21_run0 := by decide +kernel

private theorem box30308_14_gram21_run : box30308_14_gram1_right.bind (run row30308Orientation.signs 1 0xb4a9) = box30308_14_gram21_run0 :=
  box30308_14_gram21_run0_eq

private def box30308_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_14_gram21_run0 0 0 7 11 (71334599095632) false).map Grid.toRows)
private def box30308_14_gram21_left : Option (Grid 12) := box30308_14_gram21_leftRows.map Grid.ofRows
private theorem box30308_14_gram21_left_eq : splitChild? row30308Orientation.signs box30308_14_gram21_run0 0 0 7 11 (71334599095632) false = box30308_14_gram21_left := by decide +kernel

private def box30308_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_14_gram21_run0 0 0 7 11 (71334599095632) true).map Grid.toRows)
private def box30308_14_gram21_right : Option (Grid 12) := box30308_14_gram21_rightRows.map Grid.ofRows
private theorem box30308_14_gram21_right_eq : splitChild? row30308Orientation.signs box30308_14_gram21_run0 0 0 7 11 (71334599095632) true = box30308_14_gram21_right := by decide +kernel

private def box30308_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_14_gram21_left.bind (run row30308Orientation.signs 2 0x82b6b276))).map Grid.toRows)
private def box30308_14_gram22_run0 : Option (Grid 12) := box30308_14_gram22_run0Rows.map Grid.ofRows
private theorem box30308_14_gram22_run0_eq : (box30308_14_gram21_left.bind (run row30308Orientation.signs 2 0x82b6b276)) = box30308_14_gram22_run0 := by decide +kernel

private theorem box30308_14_gram22_run : box30308_14_gram21_left.bind (run row30308Orientation.signs 2 0x82b6b276) = box30308_14_gram22_run0 :=
  box30308_14_gram22_run0_eq

private def box30308_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_14_gram22_run0 0 0 10 11 (159515914551832) false).map Grid.toRows)
private def box30308_14_gram22_left : Option (Grid 12) := box30308_14_gram22_leftRows.map Grid.ofRows
private theorem box30308_14_gram22_left_eq : splitChild? row30308Orientation.signs box30308_14_gram22_run0 0 0 10 11 (159515914551832) false = box30308_14_gram22_left := by decide +kernel

private def box30308_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_14_gram22_run0 0 0 10 11 (159515914551832) true).map Grid.toRows)
private def box30308_14_gram22_right : Option (Grid 12) := box30308_14_gram22_rightRows.map Grid.ofRows
private theorem box30308_14_gram22_right_eq : splitChild? row30308Orientation.signs box30308_14_gram22_run0 0 0 10 11 (159515914551832) true = box30308_14_gram22_right := by decide +kernel

private def box30308_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_14_gram22_left.bind (run row30308Orientation.signs 3 0xb19491a4a4b8))).map Grid.toRows)
private def box30308_14_gram23_run0 : Option (Grid 12) := box30308_14_gram23_run0Rows.map Grid.ofRows
private theorem box30308_14_gram23_run0_eq : (box30308_14_gram22_left.bind (run row30308Orientation.signs 3 0xb19491a4a4b8)) = box30308_14_gram23_run0 := by decide +kernel

private theorem box30308_14_gram23_run : box30308_14_gram22_left.bind (run row30308Orientation.signs 3 0xb19491a4a4b8) = box30308_14_gram23_run0 :=
  box30308_14_gram23_run0_eq

private def box30308_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_14_gram23_run0 0 0 7 11 (50056480677171) false).map Grid.toRows)
private def box30308_14_gram23_left : Option (Grid 12) := box30308_14_gram23_leftRows.map Grid.ofRows
private theorem box30308_14_gram23_left_eq : splitChild? row30308Orientation.signs box30308_14_gram23_run0 0 0 7 11 (50056480677171) false = box30308_14_gram23_left := by decide +kernel

private def box30308_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_14_gram23_run0 0 0 7 11 (50056480677171) true).map Grid.toRows)
private def box30308_14_gram23_right : Option (Grid 12) := box30308_14_gram23_rightRows.map Grid.ofRows
private theorem box30308_14_gram23_right_eq : splitChild? row30308Orientation.signs box30308_14_gram23_run0 0 0 7 11 (50056480677171) true = box30308_14_gram23_right := by decide +kernel

private def box30308_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_14_gram23_left.bind (run row30308Orientation.signs 8 0x3270706363b732b7b3a896b7a3b7b276))).map Grid.toRows)
private def box30308_14_gram24_run0 : Option (Grid 12) := box30308_14_gram24_run0Rows.map Grid.ofRows
private theorem box30308_14_gram24_run0_eq : (box30308_14_gram23_left.bind (run row30308Orientation.signs 8 0x3270706363b732b7b3a896b7a3b7b276)) = box30308_14_gram24_run0 := by decide +kernel

private theorem box30308_14_gram24_run : box30308_14_gram23_left.bind (run row30308Orientation.signs 8 0x3270706363b732b7b3a896b7a3b7b276) = box30308_14_gram24_run0 :=
  box30308_14_gram24_run0_eq

private def box30308_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_14_gram24_run0 0 0 10 11 (138382848598305) false).map Grid.toRows)
private def box30308_14_gram24_left : Option (Grid 12) := box30308_14_gram24_leftRows.map Grid.ofRows
private theorem box30308_14_gram24_left_eq : splitChild? row30308Orientation.signs box30308_14_gram24_run0 0 0 10 11 (138382848598305) false = box30308_14_gram24_left := by decide +kernel

private def box30308_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_14_gram24_run0 0 0 10 11 (138382848598305) true).map Grid.toRows)
private def box30308_14_gram24_right : Option (Grid 12) := box30308_14_gram24_rightRows.map Grid.ofRows
private theorem box30308_14_gram24_right_eq : splitChild? row30308Orientation.signs box30308_14_gram24_run0 0 0 10 11 (138382848598305) true = box30308_14_gram24_right := by decide +kernel

private def box30308_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_14_gram24_left.bind (run row30308Orientation.signs 4 0xb18586baa2b6b5a6))).map Grid.toRows)
private def box30308_14_gram25_run0 : Option (Grid 12) := box30308_14_gram25_run0Rows.map Grid.ofRows
private theorem box30308_14_gram25_run0_eq : (box30308_14_gram24_left.bind (run row30308Orientation.signs 4 0xb18586baa2b6b5a6)) = box30308_14_gram25_run0 := by decide +kernel

private theorem box30308_14_gram25_run : box30308_14_gram24_left.bind (run row30308Orientation.signs 4 0xb18586baa2b6b5a6) = box30308_14_gram25_run0 :=
  box30308_14_gram25_run0_eq

private def box30308_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_14_gram25_run0 0 0 7 11 (39417421467940) false).map Grid.toRows)
private def box30308_14_gram25_left : Option (Grid 12) := box30308_14_gram25_leftRows.map Grid.ofRows
private theorem box30308_14_gram25_left_eq : splitChild? row30308Orientation.signs box30308_14_gram25_run0 0 0 7 11 (39417421467940) false = box30308_14_gram25_left := by decide +kernel

private def box30308_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_14_gram25_run0 0 0 7 11 (39417421467940) true).map Grid.toRows)
private def box30308_14_gram25_right : Option (Grid 12) := box30308_14_gram25_rightRows.map Grid.ofRows
private theorem box30308_14_gram25_right_eq : splitChild? row30308Orientation.signs box30308_14_gram25_run0 0 0 7 11 (39417421467940) true = box30308_14_gram25_right := by decide +kernel

private def box30308_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_14_gram25_left.bind (run row30308Orientation.signs 17 0xb16261526532b13221303120321031ba21ba63a865b7a3b753b7a2b732b7b5a7b276))).map Grid.toRows)
private def box30308_14_gram26_run0 : Option (Grid 12) := box30308_14_gram26_run0Rows.map Grid.ofRows
private theorem box30308_14_gram26_run0_eq : (box30308_14_gram25_left.bind (run row30308Orientation.signs 17 0xb16261526532b13221303120321031ba21ba63a865b7a3b753b7a2b732b7b5a7b276)) = box30308_14_gram26_run0 := by decide +kernel

private theorem box30308_14_gram26_run : box30308_14_gram25_left.bind (run row30308Orientation.signs 17 0xb16261526532b13221303120321031ba21ba63a865b7a3b753b7a2b732b7b5a7b276) = box30308_14_gram26_run0 :=
  box30308_14_gram26_run0_eq

def box30308_14_gram26 : Tree 12 := .close 17 0xb16261526532b13221303120321031ba21ba63a865b7a3b753b7a2b732b7b5a7b276
private theorem box30308_14_gram26_checked : box30308_14_gram26.checkToFrom row30308Orientation.signs (fun _ => false) box30308_14_gram25_left = true :=
  Tree.checkToFrom_close_eq box30308_14_gram26_run (by decide +kernel)

private def box30308_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_14_gram25_right.bind (run row30308Orientation.signs 13 0x321032b721b731a7b27671b5b1a5312076ba21bab3a8a3b7b5a7))).map Grid.toRows)
private def box30308_14_gram27_run0 : Option (Grid 12) := box30308_14_gram27_run0Rows.map Grid.ofRows
private theorem box30308_14_gram27_run0_eq : (box30308_14_gram25_right.bind (run row30308Orientation.signs 13 0x321032b721b731a7b27671b5b1a5312076ba21bab3a8a3b7b5a7)) = box30308_14_gram27_run0 := by decide +kernel

private theorem box30308_14_gram27_run : box30308_14_gram25_right.bind (run row30308Orientation.signs 13 0x321032b721b731a7b27671b5b1a5312076ba21bab3a8a3b7b5a7) = box30308_14_gram27_run0 :=
  box30308_14_gram27_run0_eq

def box30308_14_gram27 : Tree 12 := .close 13 0x321032b721b731a7b27671b5b1a5312076ba21bab3a8a3b7b5a7
private theorem box30308_14_gram27_checked : box30308_14_gram27.checkToFrom row30308Orientation.signs (fun _ => false) box30308_14_gram25_right = true :=
  Tree.checkToFrom_close_eq box30308_14_gram27_run (by decide +kernel)

def box30308_14_gram25 : Tree 12 := .split 4 0xb18586baa2b6b5a6 7 11 (39417421467940) box30308_14_gram26 box30308_14_gram27
private theorem box30308_14_gram25_checked : box30308_14_gram25.checkToFrom row30308Orientation.signs (fun _ => false) box30308_14_gram24_left = true :=
  Tree.checkToFrom_split_eq box30308_14_gram25_run box30308_14_gram25_left_eq box30308_14_gram25_right_eq box30308_14_gram26_checked box30308_14_gram27_checked

private def box30308_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_14_gram24_right.bind (run row30308Orientation.signs 32 0xb251b531312021b7b1a6b1a4b19461936172312091a471b321b33120a4b893b763b732b7b5a6b1a4b19421b36152312021bab4a9b1a9a4b8b3a8a3b7b5a7a2b6))).map Grid.toRows)
private def box30308_14_gram28_run0 : Option (Grid 12) := box30308_14_gram28_run0Rows.map Grid.ofRows
private theorem box30308_14_gram28_run0_eq : (box30308_14_gram24_right.bind (run row30308Orientation.signs 32 0xb251b531312021b7b1a6b1a4b19461936172312091a471b321b33120a4b893b763b732b7b5a6b1a4b19421b36152312021bab4a9b1a9a4b8b3a8a3b7b5a7a2b6)) = box30308_14_gram28_run0 := by decide +kernel

private theorem box30308_14_gram28_run : box30308_14_gram24_right.bind (run row30308Orientation.signs 32 0xb251b531312021b7b1a6b1a4b19461936172312091a471b321b33120a4b893b763b732b7b5a6b1a4b19421b36152312021bab4a9b1a9a4b8b3a8a3b7b5a7a2b6) = box30308_14_gram28_run0 :=
  box30308_14_gram28_run0_eq

def box30308_14_gram28 : Tree 12 := .close 32 0xb251b531312021b7b1a6b1a4b19461936172312091a471b321b33120a4b893b763b732b7b5a6b1a4b19421b36152312021bab4a9b1a9a4b8b3a8a3b7b5a7a2b6
private theorem box30308_14_gram28_checked : box30308_14_gram28.checkToFrom row30308Orientation.signs (fun _ => false) box30308_14_gram24_right = true :=
  Tree.checkToFrom_close_eq box30308_14_gram28_run (by decide +kernel)

def box30308_14_gram24 : Tree 12 := .split 8 0x3270706363b732b7b3a896b7a3b7b276 10 11 (138382848598305) box30308_14_gram25 box30308_14_gram28
private theorem box30308_14_gram24_checked : box30308_14_gram24.checkToFrom row30308Orientation.signs (fun _ => false) box30308_14_gram23_left = true :=
  Tree.checkToFrom_split_eq box30308_14_gram24_run box30308_14_gram24_left_eq box30308_14_gram24_right_eq box30308_14_gram25_checked box30308_14_gram28_checked

private def box30308_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_14_gram23_right.bind (run row30308Orientation.signs 8 0x957393b763b79276b573b3a896b7a3b7))).map Grid.toRows)
private def box30308_14_gram29_run0 : Option (Grid 12) := box30308_14_gram29_run0Rows.map Grid.ofRows
private theorem box30308_14_gram29_run0_eq : (box30308_14_gram23_right.bind (run row30308Orientation.signs 8 0x957393b763b79276b573b3a896b7a3b7)) = box30308_14_gram29_run0 := by decide +kernel

private theorem box30308_14_gram29_run : box30308_14_gram23_right.bind (run row30308Orientation.signs 8 0x957393b763b79276b573b3a896b7a3b7) = box30308_14_gram29_run0 :=
  box30308_14_gram29_run0_eq

private def box30308_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_14_gram29_run0 0 0 10 11 (138382848598305) false).map Grid.toRows)
private def box30308_14_gram29_left : Option (Grid 12) := box30308_14_gram29_leftRows.map Grid.ofRows
private theorem box30308_14_gram29_left_eq : splitChild? row30308Orientation.signs box30308_14_gram29_run0 0 0 10 11 (138382848598305) false = box30308_14_gram29_left := by decide +kernel

private def box30308_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_14_gram29_run0 0 0 10 11 (138382848598305) true).map Grid.toRows)
private def box30308_14_gram29_right : Option (Grid 12) := box30308_14_gram29_rightRows.map Grid.ofRows
private theorem box30308_14_gram29_right_eq : splitChild? row30308Orientation.signs box30308_14_gram29_run0 0 0 10 11 (138382848598305) true = box30308_14_gram29_right := by decide +kernel

private def box30308_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_14_gram29_left.bind (run row30308Orientation.signs 4 0x63a8b1a586baa2b6))).map Grid.toRows)
private def box30308_14_gram30_run0 : Option (Grid 12) := box30308_14_gram30_run0Rows.map Grid.ofRows
private theorem box30308_14_gram30_run0_eq : (box30308_14_gram29_left.bind (run row30308Orientation.signs 4 0x63a8b1a586baa2b6)) = box30308_14_gram30_run0 := by decide +kernel

private theorem box30308_14_gram30_run : box30308_14_gram29_left.bind (run row30308Orientation.signs 4 0x63a8b1a586baa2b6) = box30308_14_gram30_run0 :=
  box30308_14_gram30_run0_eq

private def box30308_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_14_gram30_run0 0 0 7 11 (60695539886401) false).map Grid.toRows)
private def box30308_14_gram30_left : Option (Grid 12) := box30308_14_gram30_leftRows.map Grid.ofRows
private theorem box30308_14_gram30_left_eq : splitChild? row30308Orientation.signs box30308_14_gram30_run0 0 0 7 11 (60695539886401) false = box30308_14_gram30_left := by decide +kernel

private def box30308_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_14_gram30_run0 0 0 7 11 (60695539886401) true).map Grid.toRows)
private def box30308_14_gram30_right : Option (Grid 12) := box30308_14_gram30_rightRows.map Grid.ofRows
private theorem box30308_14_gram30_right_eq : splitChild? row30308Orientation.signs box30308_14_gram30_run0 0 0 7 11 (60695539886401) true = box30308_14_gram30_right := by decide +kernel

private def box30308_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_14_gram30_left.bind (run row30308Orientation.signs 32 0xb321321031b921b7b1a6b19471b36193916371b26152312021ba6197b1a5b19471b391636152312021ba31a9b5a6b1a5b19465b391636152312065b763b732b7b597b5a665b3957321bab3a896b7a3b793b763b7b597a2b6b276))).map Grid.toRows)
private def box30308_14_gram31_run0 : Option (Grid 12) := box30308_14_gram31_run0Rows.map Grid.ofRows
private theorem box30308_14_gram31_run0_eq : (box30308_14_gram30_left.bind (run row30308Orientation.signs 32 0xb321321031b921b7b1a6b19471b36193916371b26152312021ba6197b1a5b19471b391636152312021ba31a9b5a6b1a5b19465b391636152312065b763b732b7b597b5a665b3957321bab3a896b7a3b793b763b7b597a2b6b276)) = box30308_14_gram31_run0 := by decide +kernel

private def box30308_14_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_14_gram31_run0.bind (run row30308Orientation.signs 13 0xb321321031b921b7b1a6b19471b36193916371b26152312021ba))).map Grid.toRows)
private def box30308_14_gram31_run32 : Option (Grid 12) := box30308_14_gram31_run32Rows.map Grid.ofRows
private theorem box30308_14_gram31_run32_eq : (box30308_14_gram31_run0.bind (run row30308Orientation.signs 13 0xb321321031b921b7b1a6b19471b36193916371b26152312021ba)) = box30308_14_gram31_run32 := by decide +kernel

private theorem box30308_14_gram31_run : box30308_14_gram30_left.bind (run row30308Orientation.signs 45 0xb321321031b921b7b1a6b19471b36193916371b26152312021ba6197b1a5b19471b391636152312021ba31a9b5a6b1a5b19465b391636152312065b763b732b7b597b5a665b3957321bab3a896b7a3b793b763b7b597a2b6b276) = box30308_14_gram31_run32 :=
  run_from_eq row30308Orientation.signs 32 13 0xb321321031b921b7b1a6b19471b36193916371b26152312021ba6197b1a5b19471b391636152312021ba31a9b5a6b1a5b19465b391636152312065b763b732b7b597b5a665b3957321bab3a896b7a3b793b763b7b597a2b6b276 box30308_14_gram31_run0_eq (box30308_14_gram31_run32_eq)

def box30308_14_gram31 : Tree 12 := .close 45 0xb321321031b921b7b1a6b19471b36193916371b26152312021ba6197b1a5b19471b391636152312021ba31a9b5a6b1a5b19465b391636152312065b763b732b7b597b5a665b3957321bab3a896b7a3b793b763b7b597a2b6b276
private theorem box30308_14_gram31_checked : box30308_14_gram31.checkToFrom row30308Orientation.signs (fun _ => false) box30308_14_gram30_left = true :=
  Tree.checkToFrom_close_eq box30308_14_gram31_run (by decide +kernel)

private def box30308_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_14_gram30_right.bind (run row30308Orientation.signs 32 0x432121303120321031b921b7b1a632b571b5b1a57195b1946193916361524251312021a995b754b793b792b742b7b59742976197b5a6927632b565b371b3b573957374b943b931a9b3a896b7a3b793b763b7b597))).map Grid.toRows)
private def box30308_14_gram32_run0 : Option (Grid 12) := box30308_14_gram32_run0Rows.map Grid.ofRows
private theorem box30308_14_gram32_run0_eq : (box30308_14_gram30_right.bind (run row30308Orientation.signs 32 0x432121303120321031b921b7b1a632b571b5b1a57195b1946193916361524251312021a995b754b793b792b742b7b59742976197b5a6927632b565b371b3b573957374b943b931a9b3a896b7a3b793b763b7b597)) = box30308_14_gram32_run0 := by decide +kernel

private def box30308_14_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_14_gram32_run0.bind (run row30308Orientation.signs 10 0x432121303120321031b921b7b1a632b571b5b1a5))).map Grid.toRows)
private def box30308_14_gram32_run32 : Option (Grid 12) := box30308_14_gram32_run32Rows.map Grid.ofRows
private theorem box30308_14_gram32_run32_eq : (box30308_14_gram32_run0.bind (run row30308Orientation.signs 10 0x432121303120321031b921b7b1a632b571b5b1a5)) = box30308_14_gram32_run32 := by decide +kernel

private theorem box30308_14_gram32_run : box30308_14_gram30_right.bind (run row30308Orientation.signs 42 0x432121303120321031b921b7b1a632b571b5b1a57195b1946193916361524251312021a995b754b793b792b742b7b59742976197b5a6927632b565b371b3b573957374b943b931a9b3a896b7a3b793b763b7b597) = box30308_14_gram32_run32 :=
  run_from_eq row30308Orientation.signs 32 10 0x432121303120321031b921b7b1a632b571b5b1a57195b1946193916361524251312021a995b754b793b792b742b7b59742976197b5a6927632b565b371b3b573957374b943b931a9b3a896b7a3b793b763b7b597 box30308_14_gram32_run0_eq (box30308_14_gram32_run32_eq)

def box30308_14_gram32 : Tree 12 := .close 42 0x432121303120321031b921b7b1a632b571b5b1a57195b1946193916361524251312021a995b754b793b792b742b7b59742976197b5a6927632b565b371b3b573957374b943b931a9b3a896b7a3b793b763b7b597
private theorem box30308_14_gram32_checked : box30308_14_gram32.checkToFrom row30308Orientation.signs (fun _ => false) box30308_14_gram30_right = true :=
  Tree.checkToFrom_close_eq box30308_14_gram32_run (by decide +kernel)

def box30308_14_gram30 : Tree 12 := .split 4 0x63a8b1a586baa2b6 7 11 (60695539886401) box30308_14_gram31 box30308_14_gram32
private theorem box30308_14_gram30_checked : box30308_14_gram30.checkToFrom row30308Orientation.signs (fun _ => false) box30308_14_gram29_left = true :=
  Tree.checkToFrom_split_eq box30308_14_gram30_run box30308_14_gram30_left_eq box30308_14_gram30_right_eq box30308_14_gram31_checked box30308_14_gram32_checked

private def box30308_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_14_gram29_right.bind (run row30308Orientation.signs 19 0xb1a6b194619391636152312021a993b763b732b591a465b392b3b573a4b8b3a8a3b7b5a7a2b6))).map Grid.toRows)
private def box30308_14_gram33_run0 : Option (Grid 12) := box30308_14_gram33_run0Rows.map Grid.ofRows
private theorem box30308_14_gram33_run0_eq : (box30308_14_gram29_right.bind (run row30308Orientation.signs 19 0xb1a6b194619391636152312021a993b763b732b591a465b392b3b573a4b8b3a8a3b7b5a7a2b6)) = box30308_14_gram33_run0 := by decide +kernel

private theorem box30308_14_gram33_run : box30308_14_gram29_right.bind (run row30308Orientation.signs 19 0xb1a6b194619391636152312021a993b763b732b591a465b392b3b573a4b8b3a8a3b7b5a7a2b6) = box30308_14_gram33_run0 :=
  box30308_14_gram33_run0_eq

def box30308_14_gram33 : Tree 12 := .close 19 0xb1a6b194619391636152312021a993b763b732b591a465b392b3b573a4b8b3a8a3b7b5a7a2b6
private theorem box30308_14_gram33_checked : box30308_14_gram33.checkToFrom row30308Orientation.signs (fun _ => false) box30308_14_gram29_right = true :=
  Tree.checkToFrom_close_eq box30308_14_gram33_run (by decide +kernel)

def box30308_14_gram29 : Tree 12 := .split 8 0x957393b763b79276b573b3a896b7a3b7 10 11 (138382848598305) box30308_14_gram30 box30308_14_gram33
private theorem box30308_14_gram29_checked : box30308_14_gram29.checkToFrom row30308Orientation.signs (fun _ => false) box30308_14_gram23_right = true :=
  Tree.checkToFrom_split_eq box30308_14_gram29_run box30308_14_gram29_left_eq box30308_14_gram29_right_eq box30308_14_gram30_checked box30308_14_gram33_checked

def box30308_14_gram23 : Tree 12 := .split 3 0xb19491a4a4b8 7 11 (50056480677171) box30308_14_gram24 box30308_14_gram29
private theorem box30308_14_gram23_checked : box30308_14_gram23.checkToFrom row30308Orientation.signs (fun _ => false) box30308_14_gram22_left = true :=
  Tree.checkToFrom_split_eq box30308_14_gram23_run box30308_14_gram23_left_eq box30308_14_gram23_right_eq box30308_14_gram24_checked box30308_14_gram29_checked

private def box30308_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_14_gram22_right.bind (run row30308Orientation.signs 11 0x8276b19486b791a4a4b8b57387ba86bab4a9b3a8a3b7))).map Grid.toRows)
private def box30308_14_gram34_run0 : Option (Grid 12) := box30308_14_gram34_run0Rows.map Grid.ofRows
private theorem box30308_14_gram34_run0_eq : (box30308_14_gram22_right.bind (run row30308Orientation.signs 11 0x8276b19486b791a4a4b8b57387ba86bab4a9b3a8a3b7)) = box30308_14_gram34_run0 := by decide +kernel

private theorem box30308_14_gram34_run : box30308_14_gram22_right.bind (run row30308Orientation.signs 11 0x8276b19486b791a4a4b8b57387ba86bab4a9b3a8a3b7) = box30308_14_gram34_run0 :=
  box30308_14_gram34_run0_eq

private def box30308_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_14_gram34_run0 0 0 7 11 (50056480677171) false).map Grid.toRows)
private def box30308_14_gram34_left : Option (Grid 12) := box30308_14_gram34_leftRows.map Grid.ofRows
private theorem box30308_14_gram34_left_eq : splitChild? row30308Orientation.signs box30308_14_gram34_run0 0 0 7 11 (50056480677171) false = box30308_14_gram34_left := by decide +kernel

private def box30308_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_14_gram34_run0 0 0 7 11 (50056480677171) true).map Grid.toRows)
private def box30308_14_gram34_right : Option (Grid 12) := box30308_14_gram34_rightRows.map Grid.ofRows
private theorem box30308_14_gram34_right_eq : splitChild? row30308Orientation.signs box30308_14_gram34_run0 0 0 7 11 (50056480677171) true = box30308_14_gram34_right := by decide +kernel

private def box30308_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_14_gram34_left.bind (run row30308Orientation.signs 32 0x704374b243b243b132b1b2514251b531312054b842b7b5a6b1a632b521b54285b19465b361b321b391636152b531312082b532b565b321b3b53132703120b1a661b321b370636152b13260323120b19421b3b1523270312021b732b591a465b3706371b274b9b1a954b8a9b796b793b763b7b5a7b276))).map Grid.toRows)
private def box30308_14_gram35_run0 : Option (Grid 12) := box30308_14_gram35_run0Rows.map Grid.ofRows
private theorem box30308_14_gram35_run0_eq : (box30308_14_gram34_left.bind (run row30308Orientation.signs 32 0x704374b243b243b132b1b2514251b531312054b842b7b5a6b1a632b521b54285b19465b361b321b391636152b531312082b532b565b321b3b53132703120b1a661b321b370636152b13260323120b19421b3b1523270312021b732b591a465b3706371b274b9b1a954b8a9b796b793b763b7b5a7b276)) = box30308_14_gram35_run0 := by decide +kernel

private def box30308_14_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_14_gram35_run0.bind (run row30308Orientation.signs 27 0x704374b243b243b132b1b2514251b531312054b842b7b5a6b1a632b521b54285b19465b361b321b391636152b531312082b532b565b3))).map Grid.toRows)
private def box30308_14_gram35_run32 : Option (Grid 12) := box30308_14_gram35_run32Rows.map Grid.ofRows
private theorem box30308_14_gram35_run32_eq : (box30308_14_gram35_run0.bind (run row30308Orientation.signs 27 0x704374b243b243b132b1b2514251b531312054b842b7b5a6b1a632b521b54285b19465b361b321b391636152b531312082b532b565b3)) = box30308_14_gram35_run32 := by decide +kernel

private theorem box30308_14_gram35_run : box30308_14_gram34_left.bind (run row30308Orientation.signs 59 0x704374b243b243b132b1b2514251b531312054b842b7b5a6b1a632b521b54285b19465b361b321b391636152b531312082b532b565b321b3b53132703120b1a661b321b370636152b13260323120b19421b3b1523270312021b732b591a465b3706371b274b9b1a954b8a9b796b793b763b7b5a7b276) = box30308_14_gram35_run32 :=
  run_from_eq row30308Orientation.signs 32 27 0x704374b243b243b132b1b2514251b531312054b842b7b5a6b1a632b521b54285b19465b361b321b391636152b531312082b532b565b321b3b53132703120b1a661b321b370636152b13260323120b19421b3b1523270312021b732b591a465b3706371b274b9b1a954b8a9b796b793b763b7b5a7b276 box30308_14_gram35_run0_eq (box30308_14_gram35_run32_eq)

def box30308_14_gram35 : Tree 12 := .close 59 0x704374b243b243b132b1b2514251b531312054b842b7b5a6b1a632b521b54285b19465b361b321b391636152b531312082b532b565b321b3b53132703120b1a661b321b370636152b13260323120b19421b3b1523270312021b732b591a465b3706371b274b9b1a954b8a9b796b793b763b7b5a7b276
private theorem box30308_14_gram35_checked : box30308_14_gram35.checkToFrom row30308Orientation.signs (fun _ => false) box30308_14_gram34_left = true :=
  Tree.checkToFrom_close_eq box30308_14_gram35_run (by decide +kernel)

private def box30308_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_14_gram34_right.bind (run row30308Orientation.signs 1 0xb0a7))).map Grid.toRows)
private def box30308_14_gram36_run0 : Option (Grid 12) := box30308_14_gram36_run0Rows.map Grid.ofRows
private theorem box30308_14_gram36_run0_eq : (box30308_14_gram34_right.bind (run row30308Orientation.signs 1 0xb0a7)) = box30308_14_gram36_run0 := by decide +kernel

private theorem box30308_14_gram36_run : box30308_14_gram34_right.bind (run row30308Orientation.signs 1 0xb0a7) = box30308_14_gram36_run0 :=
  box30308_14_gram36_run0_eq

def box30308_14_gram36 : Tree 12 := .close 1 0xb0a7
private theorem box30308_14_gram36_checked : box30308_14_gram36.checkToFrom row30308Orientation.signs (fun _ => false) box30308_14_gram34_right = true :=
  Tree.checkToFrom_close_eq box30308_14_gram36_run (by decide +kernel)

def box30308_14_gram34 : Tree 12 := .split 11 0x8276b19486b791a4a4b8b57387ba86bab4a9b3a8a3b7 7 11 (50056480677171) box30308_14_gram35 box30308_14_gram36
private theorem box30308_14_gram34_checked : box30308_14_gram34.checkToFrom row30308Orientation.signs (fun _ => false) box30308_14_gram22_right = true :=
  Tree.checkToFrom_split_eq box30308_14_gram34_run box30308_14_gram34_left_eq box30308_14_gram34_right_eq box30308_14_gram35_checked box30308_14_gram36_checked

def box30308_14_gram22 : Tree 12 := .split 2 0x82b6b276 10 11 (159515914551832) box30308_14_gram23 box30308_14_gram34
private theorem box30308_14_gram22_checked : box30308_14_gram22.checkToFrom row30308Orientation.signs (fun _ => false) box30308_14_gram21_left = true :=
  Tree.checkToFrom_split_eq box30308_14_gram22_run box30308_14_gram22_left_eq box30308_14_gram22_right_eq box30308_14_gram23_checked box30308_14_gram34_checked

private def box30308_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_14_gram21_right.bind (run row30308Orientation.signs 11 0xb19491a474b9a4b8b487ba738753215353a7a3b7b5a7))).map Grid.toRows)
private def box30308_14_gram37_run0 : Option (Grid 12) := box30308_14_gram37_run0Rows.map Grid.ofRows
private theorem box30308_14_gram37_run0_eq : (box30308_14_gram21_right.bind (run row30308Orientation.signs 11 0xb19491a474b9a4b8b487ba738753215353a7a3b7b5a7)) = box30308_14_gram37_run0 := by decide +kernel

private theorem box30308_14_gram37_run : box30308_14_gram21_right.bind (run row30308Orientation.signs 11 0xb19491a474b9a4b8b487ba738753215353a7a3b7b5a7) = box30308_14_gram37_run0 :=
  box30308_14_gram37_run0_eq

private def box30308_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_14_gram37_run0 0 0 10 11 (139456577022065) false).map Grid.toRows)
private def box30308_14_gram37_left : Option (Grid 12) := box30308_14_gram37_leftRows.map Grid.ofRows
private theorem box30308_14_gram37_left_eq : splitChild? row30308Orientation.signs box30308_14_gram37_run0 0 0 10 11 (139456577022065) false = box30308_14_gram37_left := by decide +kernel

private def box30308_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_14_gram37_run0 0 0 10 11 (139456577022065) true).map Grid.toRows)
private def box30308_14_gram37_right : Option (Grid 12) := box30308_14_gram37_rightRows.map Grid.ofRows
private theorem box30308_14_gram37_right_eq : splitChild? row30308Orientation.signs box30308_14_gram37_run0 0 0 10 11 (139456577022065) true = box30308_14_gram37_right := by decide +kernel

private def box30308_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_14_gram37_left.bind (run row30308Orientation.signs 8 0x95b364b863a893b7b1a5b57386bab3a8))).map Grid.toRows)
private def box30308_14_gram38_run0 : Option (Grid 12) := box30308_14_gram38_run0Rows.map Grid.ofRows
private theorem box30308_14_gram38_run0_eq : (box30308_14_gram37_left.bind (run row30308Orientation.signs 8 0x95b364b863a893b7b1a5b57386bab3a8)) = box30308_14_gram38_run0 := by decide +kernel

private theorem box30308_14_gram38_run : box30308_14_gram37_left.bind (run row30308Orientation.signs 8 0x95b364b863a893b7b1a5b57386bab3a8) = box30308_14_gram38_run0 :=
  box30308_14_gram38_run0_eq

private def box30308_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_14_gram38_run0 0 0 7 11 (92612717514093) false).map Grid.toRows)
private def box30308_14_gram38_left : Option (Grid 12) := box30308_14_gram38_leftRows.map Grid.ofRows
private theorem box30308_14_gram38_left_eq : splitChild? row30308Orientation.signs box30308_14_gram38_run0 0 0 7 11 (92612717514093) false = box30308_14_gram38_left := by decide +kernel

private def box30308_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_14_gram38_run0 0 0 7 11 (92612717514093) true).map Grid.toRows)
private def box30308_14_gram38_right : Option (Grid 12) := box30308_14_gram38_rightRows.map Grid.ofRows
private theorem box30308_14_gram38_right_eq : splitChild? row30308Orientation.signs box30308_14_gram38_run0 0 0 7 11 (92612717514093) true = box30308_14_gram38_right := by decide +kernel

private def box30308_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_14_gram38_left.bind (run row30308Orientation.signs 18 0x91757164617271626152647161a921b7619771b5719596b3615295b793b763b7b597b276))).map Grid.toRows)
private def box30308_14_gram39_run0 : Option (Grid 12) := box30308_14_gram39_run0Rows.map Grid.ofRows
private theorem box30308_14_gram39_run0_eq : (box30308_14_gram38_left.bind (run row30308Orientation.signs 18 0x91757164617271626152647161a921b7619771b5719596b3615295b793b763b7b597b276)) = box30308_14_gram39_run0 := by decide +kernel

private theorem box30308_14_gram39_run : box30308_14_gram38_left.bind (run row30308Orientation.signs 18 0x91757164617271626152647161a921b7619771b5719596b3615295b793b763b7b597b276) = box30308_14_gram39_run0 :=
  box30308_14_gram39_run0_eq

def box30308_14_gram39 : Tree 12 := .close 18 0x91757164617271626152647161a921b7619771b5719596b3615295b793b763b7b597b276
private theorem box30308_14_gram39_checked : box30308_14_gram39.checkToFrom row30308Orientation.signs (fun _ => false) box30308_14_gram38_left = true :=
  Tree.checkToFrom_close_eq box30308_14_gram39_run (by decide +kernel)

private def box30308_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_14_gram38_right.bind (run row30308Orientation.signs 1 0xb0a7))).map Grid.toRows)
private def box30308_14_gram40_run0 : Option (Grid 12) := box30308_14_gram40_run0Rows.map Grid.ofRows
private theorem box30308_14_gram40_run0_eq : (box30308_14_gram38_right.bind (run row30308Orientation.signs 1 0xb0a7)) = box30308_14_gram40_run0 := by decide +kernel

private theorem box30308_14_gram40_run : box30308_14_gram38_right.bind (run row30308Orientation.signs 1 0xb0a7) = box30308_14_gram40_run0 :=
  box30308_14_gram40_run0_eq

def box30308_14_gram40 : Tree 12 := .close 1 0xb0a7
private theorem box30308_14_gram40_checked : box30308_14_gram40.checkToFrom row30308Orientation.signs (fun _ => false) box30308_14_gram38_right = true :=
  Tree.checkToFrom_close_eq box30308_14_gram40_run (by decide +kernel)

def box30308_14_gram38 : Tree 12 := .split 8 0x95b364b863a893b7b1a5b57386bab3a8 7 11 (92612717514093) box30308_14_gram39 box30308_14_gram40
private theorem box30308_14_gram38_checked : box30308_14_gram38.checkToFrom row30308Orientation.signs (fun _ => false) box30308_14_gram37_left = true :=
  Tree.checkToFrom_split_eq box30308_14_gram38_run box30308_14_gram38_left_eq box30308_14_gram38_right_eq box30308_14_gram39_checked box30308_14_gram40_checked

private def box30308_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_14_gram37_right.bind (run row30308Orientation.signs 1 0xb0a7))).map Grid.toRows)
private def box30308_14_gram41_run0 : Option (Grid 12) := box30308_14_gram41_run0Rows.map Grid.ofRows
private theorem box30308_14_gram41_run0_eq : (box30308_14_gram37_right.bind (run row30308Orientation.signs 1 0xb0a7)) = box30308_14_gram41_run0 := by decide +kernel

private theorem box30308_14_gram41_run : box30308_14_gram37_right.bind (run row30308Orientation.signs 1 0xb0a7) = box30308_14_gram41_run0 :=
  box30308_14_gram41_run0_eq

def box30308_14_gram41 : Tree 12 := .close 1 0xb0a7
private theorem box30308_14_gram41_checked : box30308_14_gram41.checkToFrom row30308Orientation.signs (fun _ => false) box30308_14_gram37_right = true :=
  Tree.checkToFrom_close_eq box30308_14_gram41_run (by decide +kernel)

def box30308_14_gram37 : Tree 12 := .split 11 0xb19491a474b9a4b8b487ba738753215353a7a3b7b5a7 10 11 (139456577022065) box30308_14_gram38 box30308_14_gram41
private theorem box30308_14_gram37_checked : box30308_14_gram37.checkToFrom row30308Orientation.signs (fun _ => false) box30308_14_gram21_right = true :=
  Tree.checkToFrom_split_eq box30308_14_gram37_run box30308_14_gram37_left_eq box30308_14_gram37_right_eq box30308_14_gram38_checked box30308_14_gram41_checked

def box30308_14_gram21 : Tree 12 := .split 1 0xb4a9 7 11 (71334599095632) box30308_14_gram22 box30308_14_gram37
private theorem box30308_14_gram21_checked : box30308_14_gram21.checkToFrom row30308Orientation.signs (fun _ => false) box30308_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box30308_14_gram21_run box30308_14_gram21_left_eq box30308_14_gram21_right_eq box30308_14_gram22_checked box30308_14_gram37_checked

def box30308_14_gram1 : Tree 12 := .split 0 0x0 10 11 (117249782644779) box30308_14_gram2 box30308_14_gram21
private theorem box30308_14_gram1_checked : box30308_14_gram1.checkToFrom row30308Orientation.signs (fun _ => false) box30308_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box30308_14_gram1_run box30308_14_gram1_left_eq box30308_14_gram1_right_eq box30308_14_gram2_checked box30308_14_gram21_checked

private def box30308_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_14_gram0_right.bind (run row30308Orientation.signs 1 0xb397))).map Grid.toRows)
private def box30308_14_gram42_run0 : Option (Grid 12) := box30308_14_gram42_run0Rows.map Grid.ofRows
private theorem box30308_14_gram42_run0_eq : (box30308_14_gram0_right.bind (run row30308Orientation.signs 1 0xb397)) = box30308_14_gram42_run0 := by decide +kernel

private theorem box30308_14_gram42_run : box30308_14_gram0_right.bind (run row30308Orientation.signs 1 0xb397) = box30308_14_gram42_run0 :=
  box30308_14_gram42_run0_eq

def box30308_14_gram42 : Tree 12 := .close 1 0xb397
private theorem box30308_14_gram42_checked : box30308_14_gram42.checkToFrom row30308Orientation.signs (fun _ => false) box30308_14_gram0_right = true :=
  Tree.checkToFrom_close_eq box30308_14_gram42_run (by decide +kernel)

def box30308_14_gram0 : Tree 12 := .split 5 0xba7691a48753657254a1 7 11 (113890835932555) box30308_14_gram1 box30308_14_gram42
private theorem box30308_14_gram0_checked : box30308_14_gram0.checkToFrom row30308Orientation.signs (fun _ => false) box30308_14_start = true :=
  Tree.checkToFrom_split_eq box30308_14_gram0_run box30308_14_gram0_left_eq box30308_14_gram0_right_eq box30308_14_gram1_checked box30308_14_gram42_checked

def box30308_14 : CoherenceTree 12 := .box box30308_14_gram0

theorem box30308_14_checked : box30308_14.withAngles row30308Pattern row30308Orientation.signs row30308Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30308Pattern) (s := row30308Orientation.signs) (cuts := row30308Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box30308_14_gram0)
    box30308_14_start_eq box30308_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
