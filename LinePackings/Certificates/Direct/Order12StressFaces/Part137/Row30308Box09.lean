module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30308Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30308Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30308 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30308_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30308Pattern row30308Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box30308_9_start : Option (Grid 12) := box30308_9_startRows.map Grid.ofRows
private theorem box30308_9_start_eq : (some (angleStart row30308Pattern row30308Cuts (207112806300908, 207482242207841))) = box30308_9_start := by decide +kernel

private def box30308_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_9_start.bind (run row30308Orientation.signs 4 0xba76a27691a46572))).map Grid.toRows)
private def box30308_9_gram0_run0 : Option (Grid 12) := box30308_9_gram0_run0Rows.map Grid.ofRows
private theorem box30308_9_gram0_run0_eq : (box30308_9_start.bind (run row30308Orientation.signs 4 0xba76a27691a46572)) = box30308_9_gram0_run0 := by decide +kernel

private theorem box30308_9_gram0_run : box30308_9_start.bind (run row30308Orientation.signs 4 0xba76a27691a46572) = box30308_9_gram0_run0 :=
  box30308_9_gram0_run0_eq

private def box30308_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_9_gram0_run0 0 0 7 11 (113236925640754) false).map Grid.toRows)
private def box30308_9_gram0_left : Option (Grid 12) := box30308_9_gram0_leftRows.map Grid.ofRows
private theorem box30308_9_gram0_left_eq : splitChild? row30308Orientation.signs box30308_9_gram0_run0 0 0 7 11 (113236925640754) false = box30308_9_gram0_left := by decide +kernel

private def box30308_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_9_gram0_run0 0 0 7 11 (113236925640754) true).map Grid.toRows)
private def box30308_9_gram0_right : Option (Grid 12) := box30308_9_gram0_rightRows.map Grid.ofRows
private theorem box30308_9_gram0_right_eq : splitChild? row30308Orientation.signs box30308_9_gram0_run0 0 0 7 11 (113236925640754) true = box30308_9_gram0_right := by decide +kernel

private theorem box30308_9_gram1_run : box30308_9_gram0_left.bind (run row30308Orientation.signs 0 0x0) = box30308_9_gram0_left :=
  run_from_zero row30308Orientation.signs 0 box30308_9_gram0_left

private def box30308_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_9_gram0_left 0 0 10 11 (117001101917044) false).map Grid.toRows)
private def box30308_9_gram1_left : Option (Grid 12) := box30308_9_gram1_leftRows.map Grid.ofRows
private theorem box30308_9_gram1_left_eq : splitChild? row30308Orientation.signs box30308_9_gram0_left 0 0 10 11 (117001101917044) false = box30308_9_gram1_left := by decide +kernel

private def box30308_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_9_gram0_left 0 0 10 11 (117001101917044) true).map Grid.toRows)
private def box30308_9_gram1_right : Option (Grid 12) := box30308_9_gram1_rightRows.map Grid.ofRows
private theorem box30308_9_gram1_right_eq : splitChild? row30308Orientation.signs box30308_9_gram0_left 0 0 10 11 (117001101917044) true = box30308_9_gram1_right := by decide +kernel

private def box30308_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_9_gram1_left.bind (run row30308Orientation.signs 3 0xb194b4a8b1a8))).map Grid.toRows)
private def box30308_9_gram2_run0 : Option (Grid 12) := box30308_9_gram2_run0Rows.map Grid.ofRows
private theorem box30308_9_gram2_run0_eq : (box30308_9_gram1_left.bind (run row30308Orientation.signs 3 0xb194b4a8b1a8)) = box30308_9_gram2_run0 := by decide +kernel

private theorem box30308_9_gram2_run : box30308_9_gram1_left.bind (run row30308Orientation.signs 3 0xb194b4a8b1a8) = box30308_9_gram2_run0 :=
  box30308_9_gram2_run0_eq

private def box30308_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_9_gram2_run0 0 0 7 11 (68277166251334) false).map Grid.toRows)
private def box30308_9_gram2_left : Option (Grid 12) := box30308_9_gram2_leftRows.map Grid.ofRows
private theorem box30308_9_gram2_left_eq : splitChild? row30308Orientation.signs box30308_9_gram2_run0 0 0 7 11 (68277166251334) false = box30308_9_gram2_left := by decide +kernel

private def box30308_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_9_gram2_run0 0 0 7 11 (68277166251334) true).map Grid.toRows)
private def box30308_9_gram2_right : Option (Grid 12) := box30308_9_gram2_rightRows.map Grid.ofRows
private theorem box30308_9_gram2_right_eq : splitChild? row30308Orientation.signs box30308_9_gram2_run0 0 0 7 11 (68277166251334) true = box30308_9_gram2_right := by decide +kernel

private def box30308_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_9_gram2_left.bind (run row30308Orientation.signs 1 0xb276))).map Grid.toRows)
private def box30308_9_gram3_run0 : Option (Grid 12) := box30308_9_gram3_run0Rows.map Grid.ofRows
private theorem box30308_9_gram3_run0_eq : (box30308_9_gram2_left.bind (run row30308Orientation.signs 1 0xb276)) = box30308_9_gram3_run0 := by decide +kernel

private theorem box30308_9_gram3_run : box30308_9_gram2_left.bind (run row30308Orientation.signs 1 0xb276) = box30308_9_gram3_run0 :=
  box30308_9_gram3_run0_eq

private def box30308_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_9_gram3_run0 0 0 10 11 (72287998934570) false).map Grid.toRows)
private def box30308_9_gram3_left : Option (Grid 12) := box30308_9_gram3_leftRows.map Grid.ofRows
private theorem box30308_9_gram3_left_eq : splitChild? row30308Orientation.signs box30308_9_gram3_run0 0 0 10 11 (72287998934570) false = box30308_9_gram3_left := by decide +kernel

private def box30308_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_9_gram3_run0 0 0 10 11 (72287998934570) true).map Grid.toRows)
private def box30308_9_gram3_right : Option (Grid 12) := box30308_9_gram3_rightRows.map Grid.ofRows
private theorem box30308_9_gram3_right_eq : splitChild? row30308Orientation.signs box30308_9_gram3_run0 0 0 10 11 (72287998934570) true = box30308_9_gram3_right := by decide +kernel

private def box30308_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_9_gram3_left.bind (run row30308Orientation.signs 4 0x43ba43b9b4a9a3b7))).map Grid.toRows)
private def box30308_9_gram4_run0 : Option (Grid 12) := box30308_9_gram4_run0Rows.map Grid.ofRows
private theorem box30308_9_gram4_run0_eq : (box30308_9_gram3_left.bind (run row30308Orientation.signs 4 0x43ba43b9b4a9a3b7)) = box30308_9_gram4_run0 := by decide +kernel

private theorem box30308_9_gram4_run : box30308_9_gram3_left.bind (run row30308Orientation.signs 4 0x43ba43b9b4a9a3b7) = box30308_9_gram4_run0 :=
  box30308_9_gram4_run0_eq

def box30308_9_gram4 : Tree 12 := .close 4 0x43ba43b9b4a9a3b7
private theorem box30308_9_gram4_checked : box30308_9_gram4.checkToFrom row30308Orientation.signs (fun _ => false) box30308_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box30308_9_gram4_run (by decide +kernel)

private def box30308_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_9_gram3_right.bind (run row30308Orientation.signs 1 0xb5a6))).map Grid.toRows)
private def box30308_9_gram5_run0 : Option (Grid 12) := box30308_9_gram5_run0Rows.map Grid.ofRows
private theorem box30308_9_gram5_run0_eq : (box30308_9_gram3_right.bind (run row30308Orientation.signs 1 0xb5a6)) = box30308_9_gram5_run0 := by decide +kernel

private theorem box30308_9_gram5_run : box30308_9_gram3_right.bind (run row30308Orientation.signs 1 0xb5a6) = box30308_9_gram5_run0 :=
  box30308_9_gram5_run0_eq

private def box30308_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_9_gram5_run0 0 0 7 11 (45797286556624) false).map Grid.toRows)
private def box30308_9_gram5_left : Option (Grid 12) := box30308_9_gram5_leftRows.map Grid.ofRows
private theorem box30308_9_gram5_left_eq : splitChild? row30308Orientation.signs box30308_9_gram5_run0 0 0 7 11 (45797286556624) false = box30308_9_gram5_left := by decide +kernel

private def box30308_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_9_gram5_run0 0 0 7 11 (45797286556624) true).map Grid.toRows)
private def box30308_9_gram5_right : Option (Grid 12) := box30308_9_gram5_rightRows.map Grid.ofRows
private theorem box30308_9_gram5_right_eq : splitChild? row30308Orientation.signs box30308_9_gram5_run0 0 0 7 11 (45797286556624) true = box30308_9_gram5_right := by decide +kernel

private def box30308_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_9_gram5_left.bind (run row30308Orientation.signs 9 0xb32121303120321031ba21baa3b732b7b276))).map Grid.toRows)
private def box30308_9_gram6_run0 : Option (Grid 12) := box30308_9_gram6_run0Rows.map Grid.ofRows
private theorem box30308_9_gram6_run0_eq : (box30308_9_gram5_left.bind (run row30308Orientation.signs 9 0xb32121303120321031ba21baa3b732b7b276)) = box30308_9_gram6_run0 := by decide +kernel

private theorem box30308_9_gram6_run : box30308_9_gram5_left.bind (run row30308Orientation.signs 9 0xb32121303120321031ba21baa3b732b7b276) = box30308_9_gram6_run0 :=
  box30308_9_gram6_run0_eq

def box30308_9_gram6 : Tree 12 := .close 9 0xb32121303120321031ba21baa3b732b7b276
private theorem box30308_9_gram6_checked : box30308_9_gram6.checkToFrom row30308Orientation.signs (fun _ => false) box30308_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box30308_9_gram6_run (by decide +kernel)

private def box30308_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_9_gram5_right.bind (run row30308Orientation.signs 25 0x71b9b1a9a1b791b7b197b176917671b5b1a5ba75615265b7b5a7b597619771b39573b532321021ba31a996b7a3b793b7a2b7))).map Grid.toRows)
private def box30308_9_gram7_run0 : Option (Grid 12) := box30308_9_gram7_run0Rows.map Grid.ofRows
private theorem box30308_9_gram7_run0_eq : (box30308_9_gram5_right.bind (run row30308Orientation.signs 25 0x71b9b1a9a1b791b7b197b176917671b5b1a5ba75615265b7b5a7b597619771b39573b532321021ba31a996b7a3b793b7a2b7)) = box30308_9_gram7_run0 := by decide +kernel

private theorem box30308_9_gram7_run : box30308_9_gram5_right.bind (run row30308Orientation.signs 25 0x71b9b1a9a1b791b7b197b176917671b5b1a5ba75615265b7b5a7b597619771b39573b532321021ba31a996b7a3b793b7a2b7) = box30308_9_gram7_run0 :=
  box30308_9_gram7_run0_eq

def box30308_9_gram7 : Tree 12 := .close 25 0x71b9b1a9a1b791b7b197b176917671b5b1a5ba75615265b7b5a7b597619771b39573b532321021ba31a996b7a3b793b7a2b7
private theorem box30308_9_gram7_checked : box30308_9_gram7.checkToFrom row30308Orientation.signs (fun _ => false) box30308_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box30308_9_gram7_run (by decide +kernel)

def box30308_9_gram5 : Tree 12 := .split 1 0xb5a6 7 11 (45797286556624) box30308_9_gram6 box30308_9_gram7
private theorem box30308_9_gram5_checked : box30308_9_gram5.checkToFrom row30308Orientation.signs (fun _ => false) box30308_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box30308_9_gram5_run box30308_9_gram5_left_eq box30308_9_gram5_right_eq box30308_9_gram6_checked box30308_9_gram7_checked

def box30308_9_gram3 : Tree 12 := .split 1 0xb276 10 11 (72287998934570) box30308_9_gram4 box30308_9_gram5
private theorem box30308_9_gram3_checked : box30308_9_gram3.checkToFrom row30308Orientation.signs (fun _ => false) box30308_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box30308_9_gram3_run box30308_9_gram3_left_eq box30308_9_gram3_right_eq box30308_9_gram4_checked box30308_9_gram5_checked

private def box30308_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_9_gram2_right.bind (run row30308Orientation.signs 5 0xb597a397957393b7b573))).map Grid.toRows)
private def box30308_9_gram8_run0 : Option (Grid 12) := box30308_9_gram8_run0Rows.map Grid.ofRows
private theorem box30308_9_gram8_run0_eq : (box30308_9_gram2_right.bind (run row30308Orientation.signs 5 0xb597a397957393b7b573)) = box30308_9_gram8_run0 := by decide +kernel

private theorem box30308_9_gram8_run : box30308_9_gram2_right.bind (run row30308Orientation.signs 5 0xb597a397957393b7b573) = box30308_9_gram8_run0 :=
  box30308_9_gram8_run0_eq

private def box30308_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_9_gram8_run0 0 0 10 11 (72287998934570) false).map Grid.toRows)
private def box30308_9_gram8_left : Option (Grid 12) := box30308_9_gram8_leftRows.map Grid.ofRows
private theorem box30308_9_gram8_left_eq : splitChild? row30308Orientation.signs box30308_9_gram8_run0 0 0 10 11 (72287998934570) false = box30308_9_gram8_left := by decide +kernel

private def box30308_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_9_gram8_run0 0 0 10 11 (72287998934570) true).map Grid.toRows)
private def box30308_9_gram8_right : Option (Grid 12) := box30308_9_gram8_rightRows.map Grid.ofRows
private theorem box30308_9_gram8_right_eq : splitChild? row30308Orientation.signs box30308_9_gram8_run0 0 0 10 11 (72287998934570) true = box30308_9_gram8_right := by decide +kernel

private def box30308_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_9_gram8_left.bind (run row30308Orientation.signs 10 0x704374ba43baa4b9a3b9b4a9b3a9b4a8a3b5a9b3))).map Grid.toRows)
private def box30308_9_gram9_run0 : Option (Grid 12) := box30308_9_gram9_run0Rows.map Grid.ofRows
private theorem box30308_9_gram9_run0_eq : (box30308_9_gram8_left.bind (run row30308Orientation.signs 10 0x704374ba43baa4b9a3b9b4a9b3a9b4a8a3b5a9b3)) = box30308_9_gram9_run0 := by decide +kernel

private theorem box30308_9_gram9_run : box30308_9_gram8_left.bind (run row30308Orientation.signs 10 0x704374ba43baa4b9a3b9b4a9b3a9b4a8a3b5a9b3) = box30308_9_gram9_run0 :=
  box30308_9_gram9_run0_eq

def box30308_9_gram9 : Tree 12 := .close 10 0x704374ba43baa4b9a3b9b4a9b3a9b4a8a3b5a9b3
private theorem box30308_9_gram9_checked : box30308_9_gram9.checkToFrom row30308Orientation.signs (fun _ => false) box30308_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box30308_9_gram9_run (by decide +kernel)

private def box30308_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_9_gram8_right.bind (run row30308Orientation.signs 2 0x63a886ba))).map Grid.toRows)
private def box30308_9_gram10_run0 : Option (Grid 12) := box30308_9_gram10_run0Rows.map Grid.ofRows
private theorem box30308_9_gram10_run0_eq : (box30308_9_gram8_right.bind (run row30308Orientation.signs 2 0x63a886ba)) = box30308_9_gram10_run0 := by decide +kernel

private theorem box30308_9_gram10_run : box30308_9_gram8_right.bind (run row30308Orientation.signs 2 0x63a886ba) = box30308_9_gram10_run0 :=
  box30308_9_gram10_run0_eq

private def box30308_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_9_gram10_run0 0 0 7 11 (90757045946044) false).map Grid.toRows)
private def box30308_9_gram10_left : Option (Grid 12) := box30308_9_gram10_leftRows.map Grid.ofRows
private theorem box30308_9_gram10_left_eq : splitChild? row30308Orientation.signs box30308_9_gram10_run0 0 0 7 11 (90757045946044) false = box30308_9_gram10_left := by decide +kernel

private def box30308_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_9_gram10_run0 0 0 7 11 (90757045946044) true).map Grid.toRows)
private def box30308_9_gram10_right : Option (Grid 12) := box30308_9_gram10_rightRows.map Grid.ofRows
private theorem box30308_9_gram10_right_eq : splitChild? row30308Orientation.signs box30308_9_gram10_run0 0 0 7 11 (90757045946044) true = box30308_9_gram10_right := by decide +kernel

private def box30308_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_9_gram10_left.bind (run row30308Orientation.signs 8 0x65b353b7b597957396b793b763b7b276))).map Grid.toRows)
private def box30308_9_gram11_run0 : Option (Grid 12) := box30308_9_gram11_run0Rows.map Grid.ofRows
private theorem box30308_9_gram11_run0_eq : (box30308_9_gram10_left.bind (run row30308Orientation.signs 8 0x65b353b7b597957396b793b763b7b276)) = box30308_9_gram11_run0 := by decide +kernel

private theorem box30308_9_gram11_run : box30308_9_gram10_left.bind (run row30308Orientation.signs 8 0x65b353b7b597957396b793b763b7b276) = box30308_9_gram11_run0 :=
  box30308_9_gram11_run0_eq

private def box30308_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_9_gram11_run0 0 0 10 11 (94644550425807) false).map Grid.toRows)
private def box30308_9_gram11_left : Option (Grid 12) := box30308_9_gram11_leftRows.map Grid.ofRows
private theorem box30308_9_gram11_left_eq : splitChild? row30308Orientation.signs box30308_9_gram11_run0 0 0 10 11 (94644550425807) false = box30308_9_gram11_left := by decide +kernel

private def box30308_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_9_gram11_run0 0 0 10 11 (94644550425807) true).map Grid.toRows)
private def box30308_9_gram11_right : Option (Grid 12) := box30308_9_gram11_rightRows.map Grid.ofRows
private theorem box30308_9_gram11_right_eq : splitChild? row30308Orientation.signs box30308_9_gram11_run0 0 0 10 11 (94644550425807) true = box30308_9_gram11_right := by decide +kernel

private def box30308_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_9_gram11_left.bind (run row30308Orientation.signs 1 0xb5a7))).map Grid.toRows)
private def box30308_9_gram12_run0 : Option (Grid 12) := box30308_9_gram12_run0Rows.map Grid.ofRows
private theorem box30308_9_gram12_run0_eq : (box30308_9_gram11_left.bind (run row30308Orientation.signs 1 0xb5a7)) = box30308_9_gram12_run0 := by decide +kernel

private theorem box30308_9_gram12_run : box30308_9_gram11_left.bind (run row30308Orientation.signs 1 0xb5a7) = box30308_9_gram12_run0 :=
  box30308_9_gram12_run0_eq

def box30308_9_gram12 : Tree 12 := .close 1 0xb5a7
private theorem box30308_9_gram12_checked : box30308_9_gram12.checkToFrom row30308Orientation.signs (fun _ => false) box30308_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box30308_9_gram12_run (by decide +kernel)

private def box30308_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_9_gram11_right.bind (run row30308Orientation.signs 19 0xb197b1a67196917571626152213061a931a993b7619732b5719565b321bab3a895b7b5a6a3b5))).map Grid.toRows)
private def box30308_9_gram13_run0 : Option (Grid 12) := box30308_9_gram13_run0Rows.map Grid.ofRows
private theorem box30308_9_gram13_run0_eq : (box30308_9_gram11_right.bind (run row30308Orientation.signs 19 0xb197b1a67196917571626152213061a931a993b7619732b5719565b321bab3a895b7b5a6a3b5)) = box30308_9_gram13_run0 := by decide +kernel

private theorem box30308_9_gram13_run : box30308_9_gram11_right.bind (run row30308Orientation.signs 19 0xb197b1a67196917571626152213061a931a993b7619732b5719565b321bab3a895b7b5a6a3b5) = box30308_9_gram13_run0 :=
  box30308_9_gram13_run0_eq

def box30308_9_gram13 : Tree 12 := .close 19 0xb197b1a67196917571626152213061a931a993b7619732b5719565b321bab3a895b7b5a6a3b5
private theorem box30308_9_gram13_checked : box30308_9_gram13.checkToFrom row30308Orientation.signs (fun _ => false) box30308_9_gram11_right = true :=
  Tree.checkToFrom_close_eq box30308_9_gram13_run (by decide +kernel)

def box30308_9_gram11 : Tree 12 := .split 8 0x65b353b7b597957396b793b763b7b276 10 11 (94644550425807) box30308_9_gram12 box30308_9_gram13
private theorem box30308_9_gram11_checked : box30308_9_gram11.checkToFrom row30308Orientation.signs (fun _ => false) box30308_9_gram10_left = true :=
  Tree.checkToFrom_split_eq box30308_9_gram11_run box30308_9_gram11_left_eq box30308_9_gram11_right_eq box30308_9_gram12_checked box30308_9_gram13_checked

private def box30308_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_9_gram10_right.bind (run row30308Orientation.signs 22 0x76424271425174b964a964b842972197b48792767195917596b38753549195b793b763b7b597b39795b3b573))).map Grid.toRows)
private def box30308_9_gram14_run0 : Option (Grid 12) := box30308_9_gram14_run0Rows.map Grid.ofRows
private theorem box30308_9_gram14_run0_eq : (box30308_9_gram10_right.bind (run row30308Orientation.signs 22 0x76424271425174b964a964b842972197b48792767195917596b38753549195b793b763b7b597b39795b3b573)) = box30308_9_gram14_run0 := by decide +kernel

private theorem box30308_9_gram14_run : box30308_9_gram10_right.bind (run row30308Orientation.signs 22 0x76424271425174b964a964b842972197b48792767195917596b38753549195b793b763b7b597b39795b3b573) = box30308_9_gram14_run0 :=
  box30308_9_gram14_run0_eq

def box30308_9_gram14 : Tree 12 := .close 22 0x76424271425174b964a964b842972197b48792767195917596b38753549195b793b763b7b597b39795b3b573
private theorem box30308_9_gram14_checked : box30308_9_gram14.checkToFrom row30308Orientation.signs (fun _ => false) box30308_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box30308_9_gram14_run (by decide +kernel)

def box30308_9_gram10 : Tree 12 := .split 2 0x63a886ba 7 11 (90757045946044) box30308_9_gram11 box30308_9_gram14
private theorem box30308_9_gram10_checked : box30308_9_gram10.checkToFrom row30308Orientation.signs (fun _ => false) box30308_9_gram8_right = true :=
  Tree.checkToFrom_split_eq box30308_9_gram10_run box30308_9_gram10_left_eq box30308_9_gram10_right_eq box30308_9_gram11_checked box30308_9_gram14_checked

def box30308_9_gram8 : Tree 12 := .split 5 0xb597a397957393b7b573 10 11 (72287998934570) box30308_9_gram9 box30308_9_gram10
private theorem box30308_9_gram8_checked : box30308_9_gram8.checkToFrom row30308Orientation.signs (fun _ => false) box30308_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box30308_9_gram8_run box30308_9_gram8_left_eq box30308_9_gram8_right_eq box30308_9_gram9_checked box30308_9_gram10_checked

def box30308_9_gram2 : Tree 12 := .split 3 0xb194b4a8b1a8 7 11 (68277166251334) box30308_9_gram3 box30308_9_gram8
private theorem box30308_9_gram2_checked : box30308_9_gram2.checkToFrom row30308Orientation.signs (fun _ => false) box30308_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box30308_9_gram2_run box30308_9_gram2_left_eq box30308_9_gram2_right_eq box30308_9_gram3_checked box30308_9_gram8_checked

private def box30308_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_9_gram1_right.bind (run row30308Orientation.signs 3 0xb194b4a9a2b6))).map Grid.toRows)
private def box30308_9_gram15_run0 : Option (Grid 12) := box30308_9_gram15_run0Rows.map Grid.ofRows
private theorem box30308_9_gram15_run0_eq : (box30308_9_gram1_right.bind (run row30308Orientation.signs 3 0xb194b4a9a2b6)) = box30308_9_gram15_run0 := by decide +kernel

private theorem box30308_9_gram15_run : box30308_9_gram1_right.bind (run row30308Orientation.signs 3 0xb194b4a9a2b6) = box30308_9_gram15_run0 :=
  box30308_9_gram15_run0_eq

private def box30308_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_9_gram15_run0 0 0 7 11 (68277166251334) false).map Grid.toRows)
private def box30308_9_gram15_left : Option (Grid 12) := box30308_9_gram15_leftRows.map Grid.ofRows
private theorem box30308_9_gram15_left_eq : splitChild? row30308Orientation.signs box30308_9_gram15_run0 0 0 7 11 (68277166251334) false = box30308_9_gram15_left := by decide +kernel

private def box30308_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_9_gram15_run0 0 0 7 11 (68277166251334) true).map Grid.toRows)
private def box30308_9_gram15_right : Option (Grid 12) := box30308_9_gram15_rightRows.map Grid.ofRows
private theorem box30308_9_gram15_right_eq : splitChild? row30308Orientation.signs box30308_9_gram15_run0 0 0 7 11 (68277166251334) true = box30308_9_gram15_right := by decide +kernel

private def box30308_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_9_gram15_left.bind (run row30308Orientation.signs 4 0x3270706363b7b276))).map Grid.toRows)
private def box30308_9_gram16_run0 : Option (Grid 12) := box30308_9_gram16_run0Rows.map Grid.ofRows
private theorem box30308_9_gram16_run0_eq : (box30308_9_gram15_left.bind (run row30308Orientation.signs 4 0x3270706363b7b276)) = box30308_9_gram16_run0 := by decide +kernel

private theorem box30308_9_gram16_run : box30308_9_gram15_left.bind (run row30308Orientation.signs 4 0x3270706363b7b276) = box30308_9_gram16_run0 :=
  box30308_9_gram16_run0_eq

private def box30308_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_9_gram16_run0 0 0 10 11 (161714204899518) false).map Grid.toRows)
private def box30308_9_gram16_left : Option (Grid 12) := box30308_9_gram16_leftRows.map Grid.ofRows
private theorem box30308_9_gram16_left_eq : splitChild? row30308Orientation.signs box30308_9_gram16_run0 0 0 10 11 (161714204899518) false = box30308_9_gram16_left := by decide +kernel

private def box30308_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_9_gram16_run0 0 0 10 11 (161714204899518) true).map Grid.toRows)
private def box30308_9_gram16_right : Option (Grid 12) := box30308_9_gram16_rightRows.map Grid.ofRows
private theorem box30308_9_gram16_right_eq : splitChild? row30308Orientation.signs box30308_9_gram16_run0 0 0 10 11 (161714204899518) true = box30308_9_gram16_right := by decide +kernel

private def box30308_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_9_gram16_left.bind (run row30308Orientation.signs 1 0xb5a6))).map Grid.toRows)
private def box30308_9_gram17_run0 : Option (Grid 12) := box30308_9_gram17_run0Rows.map Grid.ofRows
private theorem box30308_9_gram17_run0_eq : (box30308_9_gram16_left.bind (run row30308Orientation.signs 1 0xb5a6)) = box30308_9_gram17_run0 := by decide +kernel

private theorem box30308_9_gram17_run : box30308_9_gram16_left.bind (run row30308Orientation.signs 1 0xb5a6) = box30308_9_gram17_run0 :=
  box30308_9_gram17_run0_eq

private def box30308_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_9_gram17_run0 0 0 7 11 (45797286556624) false).map Grid.toRows)
private def box30308_9_gram17_left : Option (Grid 12) := box30308_9_gram17_leftRows.map Grid.ofRows
private theorem box30308_9_gram17_left_eq : splitChild? row30308Orientation.signs box30308_9_gram17_run0 0 0 7 11 (45797286556624) false = box30308_9_gram17_left := by decide +kernel

private def box30308_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_9_gram17_run0 0 0 7 11 (45797286556624) true).map Grid.toRows)
private def box30308_9_gram17_right : Option (Grid 12) := box30308_9_gram17_rightRows.map Grid.ofRows
private theorem box30308_9_gram17_right_eq : splitChild? row30308Orientation.signs box30308_9_gram17_run0 0 0 7 11 (45797286556624) true = box30308_9_gram17_right := by decide +kernel

private def box30308_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_9_gram17_left.bind (run row30308Orientation.signs 4 0x603263b732b7b276))).map Grid.toRows)
private def box30308_9_gram18_run0 : Option (Grid 12) := box30308_9_gram18_run0Rows.map Grid.ofRows
private theorem box30308_9_gram18_run0_eq : (box30308_9_gram17_left.bind (run row30308Orientation.signs 4 0x603263b732b7b276)) = box30308_9_gram18_run0 := by decide +kernel

private theorem box30308_9_gram18_run : box30308_9_gram17_left.bind (run row30308Orientation.signs 4 0x603263b732b7b276) = box30308_9_gram18_run0 :=
  box30308_9_gram18_run0_eq

private def box30308_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_9_gram18_run0 0 0 10 11 (139357653408281) false).map Grid.toRows)
private def box30308_9_gram18_left : Option (Grid 12) := box30308_9_gram18_leftRows.map Grid.ofRows
private theorem box30308_9_gram18_left_eq : splitChild? row30308Orientation.signs box30308_9_gram18_run0 0 0 10 11 (139357653408281) false = box30308_9_gram18_left := by decide +kernel

private def box30308_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_9_gram18_run0 0 0 10 11 (139357653408281) true).map Grid.toRows)
private def box30308_9_gram18_right : Option (Grid 12) := box30308_9_gram18_rightRows.map Grid.ofRows
private theorem box30308_9_gram18_right_eq : splitChild? row30308Orientation.signs box30308_9_gram18_run0 0 0 10 11 (139357653408281) true = box30308_9_gram18_right := by decide +kernel

private def box30308_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_9_gram18_left.bind (run row30308Orientation.signs 9 0xb1a5b17571b2213031bab1a8a3b7b5a7b5a6))).map Grid.toRows)
private def box30308_9_gram19_run0 : Option (Grid 12) := box30308_9_gram19_run0Rows.map Grid.ofRows
private theorem box30308_9_gram19_run0_eq : (box30308_9_gram18_left.bind (run row30308Orientation.signs 9 0xb1a5b17571b2213031bab1a8a3b7b5a7b5a6)) = box30308_9_gram19_run0 := by decide +kernel

private theorem box30308_9_gram19_run : box30308_9_gram18_left.bind (run row30308Orientation.signs 9 0xb1a5b17571b2213031bab1a8a3b7b5a7b5a6) = box30308_9_gram19_run0 :=
  box30308_9_gram19_run0_eq

def box30308_9_gram19 : Tree 12 := .close 9 0xb1a5b17571b2213031bab1a8a3b7b5a7b5a6
private theorem box30308_9_gram19_checked : box30308_9_gram19.checkToFrom row30308Orientation.signs (fun _ => false) box30308_9_gram18_left = true :=
  Tree.checkToFrom_close_eq box30308_9_gram19_run (by decide +kernel)

private def box30308_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_9_gram18_right.bind (run row30308Orientation.signs 19 0xb19491b3b153b132b120312093b732b721b3b073b063312021bab4a9b3a8a3b7b5a7a2b6b1a5))).map Grid.toRows)
private def box30308_9_gram20_run0 : Option (Grid 12) := box30308_9_gram20_run0Rows.map Grid.ofRows
private theorem box30308_9_gram20_run0_eq : (box30308_9_gram18_right.bind (run row30308Orientation.signs 19 0xb19491b3b153b132b120312093b732b721b3b073b063312021bab4a9b3a8a3b7b5a7a2b6b1a5)) = box30308_9_gram20_run0 := by decide +kernel

private theorem box30308_9_gram20_run : box30308_9_gram18_right.bind (run row30308Orientation.signs 19 0xb19491b3b153b132b120312093b732b721b3b073b063312021bab4a9b3a8a3b7b5a7a2b6b1a5) = box30308_9_gram20_run0 :=
  box30308_9_gram20_run0_eq

def box30308_9_gram20 : Tree 12 := .close 19 0xb19491b3b153b132b120312093b732b721b3b073b063312021bab4a9b3a8a3b7b5a7a2b6b1a5
private theorem box30308_9_gram20_checked : box30308_9_gram20.checkToFrom row30308Orientation.signs (fun _ => false) box30308_9_gram18_right = true :=
  Tree.checkToFrom_close_eq box30308_9_gram20_run (by decide +kernel)

def box30308_9_gram18 : Tree 12 := .split 4 0x603263b732b7b276 10 11 (139357653408281) box30308_9_gram19 box30308_9_gram20
private theorem box30308_9_gram18_checked : box30308_9_gram18.checkToFrom row30308Orientation.signs (fun _ => false) box30308_9_gram17_left = true :=
  Tree.checkToFrom_split_eq box30308_9_gram18_run box30308_9_gram18_left_eq box30308_9_gram18_right_eq box30308_9_gram19_checked box30308_9_gram20_checked

private def box30308_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_9_gram17_right.bind (run row30308Orientation.signs 32 0x532121303120321031b921b7b1a6b19471b3916371b261522130312031a921a9b19465b392b36193916361522130312031a921a993b763b732b7b59761979276b1a571b3b573957331a9b3a896b7a3b793b792b7))).map Grid.toRows)
private def box30308_9_gram21_run0 : Option (Grid 12) := box30308_9_gram21_run0Rows.map Grid.ofRows
private theorem box30308_9_gram21_run0_eq : (box30308_9_gram17_right.bind (run row30308Orientation.signs 32 0x532121303120321031b921b7b1a6b19471b3916371b261522130312031a921a9b19465b392b36193916361522130312031a921a993b763b732b7b59761979276b1a571b3b573957331a9b3a896b7a3b793b792b7)) = box30308_9_gram21_run0 := by decide +kernel

private def box30308_9_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_9_gram21_run0.bind (run row30308Orientation.signs 10 0x532121303120321031b921b7b1a6b19471b39163))).map Grid.toRows)
private def box30308_9_gram21_run32 : Option (Grid 12) := box30308_9_gram21_run32Rows.map Grid.ofRows
private theorem box30308_9_gram21_run32_eq : (box30308_9_gram21_run0.bind (run row30308Orientation.signs 10 0x532121303120321031b921b7b1a6b19471b39163)) = box30308_9_gram21_run32 := by decide +kernel

private theorem box30308_9_gram21_run : box30308_9_gram17_right.bind (run row30308Orientation.signs 42 0x532121303120321031b921b7b1a6b19471b3916371b261522130312031a921a9b19465b392b36193916361522130312031a921a993b763b732b7b59761979276b1a571b3b573957331a9b3a896b7a3b793b792b7) = box30308_9_gram21_run32 :=
  run_from_eq row30308Orientation.signs 32 10 0x532121303120321031b921b7b1a6b19471b3916371b261522130312031a921a9b19465b392b36193916361522130312031a921a993b763b732b7b59761979276b1a571b3b573957331a9b3a896b7a3b793b792b7 box30308_9_gram21_run0_eq (box30308_9_gram21_run32_eq)

def box30308_9_gram21 : Tree 12 := .close 42 0x532121303120321031b921b7b1a6b19471b3916371b261522130312031a921a9b19465b392b36193916361522130312031a921a993b763b732b7b59761979276b1a571b3b573957331a9b3a896b7a3b793b792b7
private theorem box30308_9_gram21_checked : box30308_9_gram21.checkToFrom row30308Orientation.signs (fun _ => false) box30308_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box30308_9_gram21_run (by decide +kernel)

def box30308_9_gram17 : Tree 12 := .split 1 0xb5a6 7 11 (45797286556624) box30308_9_gram18 box30308_9_gram21
private theorem box30308_9_gram17_checked : box30308_9_gram17.checkToFrom row30308Orientation.signs (fun _ => false) box30308_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box30308_9_gram17_run box30308_9_gram17_left_eq box30308_9_gram17_right_eq box30308_9_gram18_checked box30308_9_gram21_checked

private def box30308_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_9_gram16_right.bind (run row30308Orientation.signs 2 0xb194b4a9))).map Grid.toRows)
private def box30308_9_gram22_run0 : Option (Grid 12) := box30308_9_gram22_run0Rows.map Grid.ofRows
private theorem box30308_9_gram22_run0_eq : (box30308_9_gram16_right.bind (run row30308Orientation.signs 2 0xb194b4a9)) = box30308_9_gram22_run0 := by decide +kernel

private theorem box30308_9_gram22_run : box30308_9_gram16_right.bind (run row30308Orientation.signs 2 0xb194b4a9) = box30308_9_gram22_run0 :=
  box30308_9_gram22_run0_eq

private def box30308_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_9_gram22_run0 0 0 7 11 (45797286556624) false).map Grid.toRows)
private def box30308_9_gram22_left : Option (Grid 12) := box30308_9_gram22_leftRows.map Grid.ofRows
private theorem box30308_9_gram22_left_eq : splitChild? row30308Orientation.signs box30308_9_gram22_run0 0 0 7 11 (45797286556624) false = box30308_9_gram22_left := by decide +kernel

private def box30308_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_9_gram22_run0 0 0 7 11 (45797286556624) true).map Grid.toRows)
private def box30308_9_gram22_right : Option (Grid 12) := box30308_9_gram22_rightRows.map Grid.ofRows
private theorem box30308_9_gram22_right_eq : splitChild? row30308Orientation.signs box30308_9_gram22_run0 0 0 7 11 (45797286556624) true = box30308_9_gram22_right := by decide +kernel

private def box30308_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_9_gram22_left.bind (run row30308Orientation.signs 32 0xa1b6b19461b3916331b26152b1323270b1a9b19421b3916361523120b19421b370323270312091a421b3706365a23120b1a921a9a9b796b793b763b792b732b7a2b6b276))).map Grid.toRows)
private def box30308_9_gram23_run0 : Option (Grid 12) := box30308_9_gram23_run0Rows.map Grid.ofRows
private theorem box30308_9_gram23_run0_eq : (box30308_9_gram22_left.bind (run row30308Orientation.signs 32 0xa1b6b19461b3916331b26152b1323270b1a9b19421b3916361523120b19421b370323270312091a421b3706365a23120b1a921a9a9b796b793b763b792b732b7a2b6b276)) = box30308_9_gram23_run0 := by decide +kernel

private def box30308_9_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_9_gram23_run0.bind (run row30308Orientation.signs 2 0xa1b6b194))).map Grid.toRows)
private def box30308_9_gram23_run32 : Option (Grid 12) := box30308_9_gram23_run32Rows.map Grid.ofRows
private theorem box30308_9_gram23_run32_eq : (box30308_9_gram23_run0.bind (run row30308Orientation.signs 2 0xa1b6b194)) = box30308_9_gram23_run32 := by decide +kernel

private theorem box30308_9_gram23_run : box30308_9_gram22_left.bind (run row30308Orientation.signs 34 0xa1b6b19461b3916331b26152b1323270b1a9b19421b3916361523120b19421b370323270312091a421b3706365a23120b1a921a9a9b796b793b763b792b732b7a2b6b276) = box30308_9_gram23_run32 :=
  run_from_eq row30308Orientation.signs 32 2 0xa1b6b19461b3916331b26152b1323270b1a9b19421b3916361523120b19421b370323270312091a421b3706365a23120b1a921a9a9b796b793b763b792b732b7a2b6b276 box30308_9_gram23_run0_eq (box30308_9_gram23_run32_eq)

def box30308_9_gram23 : Tree 12 := .close 34 0xa1b6b19461b3916331b26152b1323270b1a9b19421b3916361523120b19421b370323270312091a421b3706365a23120b1a921a9a9b796b793b763b792b732b7a2b6b276
private theorem box30308_9_gram23_checked : box30308_9_gram23.checkToFrom row30308Orientation.signs (fun _ => false) box30308_9_gram22_left = true :=
  Tree.checkToFrom_close_eq box30308_9_gram23_run (by decide +kernel)

private def box30308_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_9_gram22_right.bind (run row30308Orientation.signs 1 0xb0a7))).map Grid.toRows)
private def box30308_9_gram24_run0 : Option (Grid 12) := box30308_9_gram24_run0Rows.map Grid.ofRows
private theorem box30308_9_gram24_run0_eq : (box30308_9_gram22_right.bind (run row30308Orientation.signs 1 0xb0a7)) = box30308_9_gram24_run0 := by decide +kernel

private theorem box30308_9_gram24_run : box30308_9_gram22_right.bind (run row30308Orientation.signs 1 0xb0a7) = box30308_9_gram24_run0 :=
  box30308_9_gram24_run0_eq

def box30308_9_gram24 : Tree 12 := .close 1 0xb0a7
private theorem box30308_9_gram24_checked : box30308_9_gram24.checkToFrom row30308Orientation.signs (fun _ => false) box30308_9_gram22_right = true :=
  Tree.checkToFrom_close_eq box30308_9_gram24_run (by decide +kernel)

def box30308_9_gram22 : Tree 12 := .split 2 0xb194b4a9 7 11 (45797286556624) box30308_9_gram23 box30308_9_gram24
private theorem box30308_9_gram22_checked : box30308_9_gram22.checkToFrom row30308Orientation.signs (fun _ => false) box30308_9_gram16_right = true :=
  Tree.checkToFrom_split_eq box30308_9_gram22_run box30308_9_gram22_left_eq box30308_9_gram22_right_eq box30308_9_gram23_checked box30308_9_gram24_checked

def box30308_9_gram16 : Tree 12 := .split 4 0x3270706363b7b276 10 11 (161714204899518) box30308_9_gram17 box30308_9_gram22
private theorem box30308_9_gram16_checked : box30308_9_gram16.checkToFrom row30308Orientation.signs (fun _ => false) box30308_9_gram15_left = true :=
  Tree.checkToFrom_split_eq box30308_9_gram16_run box30308_9_gram16_left_eq box30308_9_gram16_right_eq box30308_9_gram17_checked box30308_9_gram22_checked

private def box30308_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_9_gram15_right.bind (run row30308Orientation.signs 11 0x86bab59795b3b573b3a886b7a3b793b763b7b5a7ba76))).map Grid.toRows)
private def box30308_9_gram25_run0 : Option (Grid 12) := box30308_9_gram25_run0Rows.map Grid.ofRows
private theorem box30308_9_gram25_run0_eq : (box30308_9_gram15_right.bind (run row30308Orientation.signs 11 0x86bab59795b3b573b3a886b7a3b793b763b7b5a7ba76)) = box30308_9_gram25_run0 := by decide +kernel

private theorem box30308_9_gram25_run : box30308_9_gram15_right.bind (run row30308Orientation.signs 11 0x86bab59795b3b573b3a886b7a3b793b763b7b5a7ba76) = box30308_9_gram25_run0 :=
  box30308_9_gram25_run0_eq

private def box30308_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_9_gram25_run0 0 0 10 11 (144084479607029) false).map Grid.toRows)
private def box30308_9_gram25_left : Option (Grid 12) := box30308_9_gram25_leftRows.map Grid.ofRows
private theorem box30308_9_gram25_left_eq : splitChild? row30308Orientation.signs box30308_9_gram25_run0 0 0 10 11 (144084479607029) false = box30308_9_gram25_left := by decide +kernel

private def box30308_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_9_gram25_run0 0 0 10 11 (144084479607029) true).map Grid.toRows)
private def box30308_9_gram25_right : Option (Grid 12) := box30308_9_gram25_rightRows.map Grid.ofRows
private theorem box30308_9_gram25_right_eq : splitChild? row30308Orientation.signs box30308_9_gram25_run0 0 0 10 11 (144084479607029) true = box30308_9_gram25_right := by decide +kernel

private def box30308_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_9_gram25_left.bind (run row30308Orientation.signs 12 0x31a963a893b7927696b395b365b386ba63bab3a863a893b7))).map Grid.toRows)
private def box30308_9_gram26_run0 : Option (Grid 12) := box30308_9_gram26_run0Rows.map Grid.ofRows
private theorem box30308_9_gram26_run0_eq : (box30308_9_gram25_left.bind (run row30308Orientation.signs 12 0x31a963a893b7927696b395b365b386ba63bab3a863a893b7)) = box30308_9_gram26_run0 := by decide +kernel

private theorem box30308_9_gram26_run : box30308_9_gram25_left.bind (run row30308Orientation.signs 12 0x31a963a893b7927696b395b365b386ba63bab3a863a893b7) = box30308_9_gram26_run0 :=
  box30308_9_gram26_run0_eq

private def box30308_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_9_gram26_run0 0 0 7 11 (90757045946044) false).map Grid.toRows)
private def box30308_9_gram26_left : Option (Grid 12) := box30308_9_gram26_leftRows.map Grid.ofRows
private theorem box30308_9_gram26_left_eq : splitChild? row30308Orientation.signs box30308_9_gram26_run0 0 0 7 11 (90757045946044) false = box30308_9_gram26_left := by decide +kernel

private def box30308_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_9_gram26_run0 0 0 7 11 (90757045946044) true).map Grid.toRows)
private def box30308_9_gram26_right : Option (Grid 12) := box30308_9_gram26_rightRows.map Grid.ofRows
private theorem box30308_9_gram26_right_eq : splitChild? row30308Orientation.signs box30308_9_gram26_run0 0 0 7 11 (90757045946044) true = box30308_9_gram26_right := by decide +kernel

private def box30308_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_9_gram26_left.bind (run row30308Orientation.signs 26 0xb32121303120321021a9b19791a63196927632b5b1a5719596b3b573615221a9b3a895b7a3b793b763b792b7b5976197b27671b3))).map Grid.toRows)
private def box30308_9_gram27_run0 : Option (Grid 12) := box30308_9_gram27_run0Rows.map Grid.ofRows
private theorem box30308_9_gram27_run0_eq : (box30308_9_gram26_left.bind (run row30308Orientation.signs 26 0xb32121303120321021a9b19791a63196927632b5b1a5719596b3b573615221a9b3a895b7a3b793b763b792b7b5976197b27671b3)) = box30308_9_gram27_run0 := by decide +kernel

private theorem box30308_9_gram27_run : box30308_9_gram26_left.bind (run row30308Orientation.signs 26 0xb32121303120321021a9b19791a63196927632b5b1a5719596b3b573615221a9b3a895b7a3b793b763b792b7b5976197b27671b3) = box30308_9_gram27_run0 :=
  box30308_9_gram27_run0_eq

def box30308_9_gram27 : Tree 12 := .close 26 0xb32121303120321021a9b19791a63196927632b5b1a5719596b3b573615221a9b3a895b7a3b793b763b792b7b5976197b27671b3
private theorem box30308_9_gram27_checked : box30308_9_gram27.checkToFrom row30308Orientation.signs (fun _ => false) box30308_9_gram26_left = true :=
  Tree.checkToFrom_close_eq box30308_9_gram27_run (by decide +kernel)

private def box30308_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_9_gram26_right.bind (run row30308Orientation.signs 1 0xb0a7))).map Grid.toRows)
private def box30308_9_gram28_run0 : Option (Grid 12) := box30308_9_gram28_run0Rows.map Grid.ofRows
private theorem box30308_9_gram28_run0_eq : (box30308_9_gram26_right.bind (run row30308Orientation.signs 1 0xb0a7)) = box30308_9_gram28_run0 := by decide +kernel

private theorem box30308_9_gram28_run : box30308_9_gram26_right.bind (run row30308Orientation.signs 1 0xb0a7) = box30308_9_gram28_run0 :=
  box30308_9_gram28_run0_eq

def box30308_9_gram28 : Tree 12 := .close 1 0xb0a7
private theorem box30308_9_gram28_checked : box30308_9_gram28.checkToFrom row30308Orientation.signs (fun _ => false) box30308_9_gram26_right = true :=
  Tree.checkToFrom_close_eq box30308_9_gram28_run (by decide +kernel)

def box30308_9_gram26 : Tree 12 := .split 12 0x31a963a893b7927696b395b365b386ba63bab3a863a893b7 7 11 (90757045946044) box30308_9_gram27 box30308_9_gram28
private theorem box30308_9_gram26_checked : box30308_9_gram26.checkToFrom row30308Orientation.signs (fun _ => false) box30308_9_gram25_left = true :=
  Tree.checkToFrom_split_eq box30308_9_gram26_run box30308_9_gram26_left_eq box30308_9_gram26_right_eq box30308_9_gram27_checked box30308_9_gram28_checked

private def box30308_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_9_gram25_right.bind (run row30308Orientation.signs 1 0xb0a7))).map Grid.toRows)
private def box30308_9_gram29_run0 : Option (Grid 12) := box30308_9_gram29_run0Rows.map Grid.ofRows
private theorem box30308_9_gram29_run0_eq : (box30308_9_gram25_right.bind (run row30308Orientation.signs 1 0xb0a7)) = box30308_9_gram29_run0 := by decide +kernel

private theorem box30308_9_gram29_run : box30308_9_gram25_right.bind (run row30308Orientation.signs 1 0xb0a7) = box30308_9_gram29_run0 :=
  box30308_9_gram29_run0_eq

def box30308_9_gram29 : Tree 12 := .close 1 0xb0a7
private theorem box30308_9_gram29_checked : box30308_9_gram29.checkToFrom row30308Orientation.signs (fun _ => false) box30308_9_gram25_right = true :=
  Tree.checkToFrom_close_eq box30308_9_gram29_run (by decide +kernel)

def box30308_9_gram25 : Tree 12 := .split 11 0x86bab59795b3b573b3a886b7a3b793b763b7b5a7ba76 10 11 (144084479607029) box30308_9_gram26 box30308_9_gram29
private theorem box30308_9_gram25_checked : box30308_9_gram25.checkToFrom row30308Orientation.signs (fun _ => false) box30308_9_gram15_right = true :=
  Tree.checkToFrom_split_eq box30308_9_gram25_run box30308_9_gram25_left_eq box30308_9_gram25_right_eq box30308_9_gram26_checked box30308_9_gram29_checked

def box30308_9_gram15 : Tree 12 := .split 3 0xb194b4a9a2b6 7 11 (68277166251334) box30308_9_gram16 box30308_9_gram25
private theorem box30308_9_gram15_checked : box30308_9_gram15.checkToFrom row30308Orientation.signs (fun _ => false) box30308_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box30308_9_gram15_run box30308_9_gram15_left_eq box30308_9_gram15_right_eq box30308_9_gram16_checked box30308_9_gram25_checked

def box30308_9_gram1 : Tree 12 := .split 0 0x0 10 11 (117001101917044) box30308_9_gram2 box30308_9_gram15
private theorem box30308_9_gram1_checked : box30308_9_gram1.checkToFrom row30308Orientation.signs (fun _ => false) box30308_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box30308_9_gram1_run box30308_9_gram1_left_eq box30308_9_gram1_right_eq box30308_9_gram2_checked box30308_9_gram15_checked

private def box30308_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_9_gram0_right.bind (run row30308Orientation.signs 1 0xb397))).map Grid.toRows)
private def box30308_9_gram30_run0 : Option (Grid 12) := box30308_9_gram30_run0Rows.map Grid.ofRows
private theorem box30308_9_gram30_run0_eq : (box30308_9_gram0_right.bind (run row30308Orientation.signs 1 0xb397)) = box30308_9_gram30_run0 := by decide +kernel

private theorem box30308_9_gram30_run : box30308_9_gram0_right.bind (run row30308Orientation.signs 1 0xb397) = box30308_9_gram30_run0 :=
  box30308_9_gram30_run0_eq

def box30308_9_gram30 : Tree 12 := .close 1 0xb397
private theorem box30308_9_gram30_checked : box30308_9_gram30.checkToFrom row30308Orientation.signs (fun _ => false) box30308_9_gram0_right = true :=
  Tree.checkToFrom_close_eq box30308_9_gram30_run (by decide +kernel)

def box30308_9_gram0 : Tree 12 := .split 4 0xba76a27691a46572 7 11 (113236925640754) box30308_9_gram1 box30308_9_gram30
private theorem box30308_9_gram0_checked : box30308_9_gram0.checkToFrom row30308Orientation.signs (fun _ => false) box30308_9_start = true :=
  Tree.checkToFrom_split_eq box30308_9_gram0_run box30308_9_gram0_left_eq box30308_9_gram0_right_eq box30308_9_gram1_checked box30308_9_gram30_checked

def box30308_9 : CoherenceTree 12 := .box box30308_9_gram0

theorem box30308_9_checked : box30308_9.withAngles row30308Pattern row30308Orientation.signs row30308Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30308Pattern) (s := row30308Orientation.signs) (cuts := row30308Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box30308_9_gram0)
    box30308_9_start_eq box30308_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
