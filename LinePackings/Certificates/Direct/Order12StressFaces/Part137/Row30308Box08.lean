module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30308Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30308Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30308 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30308_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30308Pattern row30308Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box30308_8_start : Option (Grid 12) := box30308_8_startRows.map Grid.ofRows
private theorem box30308_8_start_eq : (some (angleStart row30308Pattern row30308Cuts (206743370393976, 207112806300908))) = box30308_8_start := by decide +kernel

private def box30308_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_8_start.bind (run row30308Orientation.signs 3 0xa27691a46572))).map Grid.toRows)
private def box30308_8_gram0_run0 : Option (Grid 12) := box30308_8_gram0_run0Rows.map Grid.ofRows
private theorem box30308_8_gram0_run0_eq : (box30308_8_start.bind (run row30308Orientation.signs 3 0xa27691a46572)) = box30308_8_gram0_run0 := by decide +kernel

private theorem box30308_8_gram0_run : box30308_8_start.bind (run row30308Orientation.signs 3 0xa27691a46572) = box30308_8_gram0_run0 :=
  box30308_8_gram0_run0_eq

private def box30308_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_8_gram0_run0 0 0 7 11 (112896127136645) false).map Grid.toRows)
private def box30308_8_gram0_left : Option (Grid 12) := box30308_8_gram0_leftRows.map Grid.ofRows
private theorem box30308_8_gram0_left_eq : splitChild? row30308Orientation.signs box30308_8_gram0_run0 0 0 7 11 (112896127136645) false = box30308_8_gram0_left := by decide +kernel

private def box30308_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_8_gram0_run0 0 0 7 11 (112896127136645) true).map Grid.toRows)
private def box30308_8_gram0_right : Option (Grid 12) := box30308_8_gram0_rightRows.map Grid.ofRows
private theorem box30308_8_gram0_right_eq : splitChild? row30308Orientation.signs box30308_8_gram0_run0 0 0 7 11 (112896127136645) true = box30308_8_gram0_right := by decide +kernel

private def box30308_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_8_gram0_left.bind (run row30308Orientation.signs 1 0xb276))).map Grid.toRows)
private def box30308_8_gram1_run0 : Option (Grid 12) := box30308_8_gram1_run0Rows.map Grid.ofRows
private theorem box30308_8_gram1_run0_eq : (box30308_8_gram0_left.bind (run row30308Orientation.signs 1 0xb276)) = box30308_8_gram1_run0 := by decide +kernel

private theorem box30308_8_gram1_run : box30308_8_gram0_left.bind (run row30308Orientation.signs 1 0xb276) = box30308_8_gram1_run0 :=
  box30308_8_gram1_run0_eq

private def box30308_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_8_gram1_run0 0 0 10 11 (116833522949415) false).map Grid.toRows)
private def box30308_8_gram1_left : Option (Grid 12) := box30308_8_gram1_leftRows.map Grid.ofRows
private theorem box30308_8_gram1_left_eq : splitChild? row30308Orientation.signs box30308_8_gram1_run0 0 0 10 11 (116833522949415) false = box30308_8_gram1_left := by decide +kernel

private def box30308_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_8_gram1_run0 0 0 10 11 (116833522949415) true).map Grid.toRows)
private def box30308_8_gram1_right : Option (Grid 12) := box30308_8_gram1_rightRows.map Grid.ofRows
private theorem box30308_8_gram1_right_eq : splitChild? row30308Orientation.signs box30308_8_gram1_run0 0 0 10 11 (116833522949415) true = box30308_8_gram1_right := by decide +kernel

private def box30308_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_8_gram1_left.bind (run row30308Orientation.signs 3 0xb194b4a8b1a8))).map Grid.toRows)
private def box30308_8_gram2_run0 : Option (Grid 12) := box30308_8_gram2_run0Rows.map Grid.ofRows
private theorem box30308_8_gram2_run0_eq : (box30308_8_gram1_left.bind (run row30308Orientation.signs 3 0xb194b4a8b1a8)) = box30308_8_gram2_run0 := by decide +kernel

private theorem box30308_8_gram2_run : box30308_8_gram1_left.bind (run row30308Orientation.signs 3 0xb194b4a8b1a8) = box30308_8_gram2_run0 :=
  box30308_8_gram2_run0_eq

private def box30308_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_8_gram2_run0 0 0 7 11 (67563580767368) false).map Grid.toRows)
private def box30308_8_gram2_left : Option (Grid 12) := box30308_8_gram2_leftRows.map Grid.ofRows
private theorem box30308_8_gram2_left_eq : splitChild? row30308Orientation.signs box30308_8_gram2_run0 0 0 7 11 (67563580767368) false = box30308_8_gram2_left := by decide +kernel

private def box30308_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_8_gram2_run0 0 0 7 11 (67563580767368) true).map Grid.toRows)
private def box30308_8_gram2_right : Option (Grid 12) := box30308_8_gram2_rightRows.map Grid.ofRows
private theorem box30308_8_gram2_right_eq : splitChild? row30308Orientation.signs box30308_8_gram2_run0 0 0 7 11 (67563580767368) true = box30308_8_gram2_right := by decide +kernel

private def box30308_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_8_gram2_left.bind (run row30308Orientation.signs 1 0xb276))).map Grid.toRows)
private def box30308_8_gram3_run0 : Option (Grid 12) := box30308_8_gram3_run0Rows.map Grid.ofRows
private theorem box30308_8_gram3_run0_eq : (box30308_8_gram2_left.bind (run row30308Orientation.signs 1 0xb276)) = box30308_8_gram3_run0 := by decide +kernel

private theorem box30308_8_gram3_run : box30308_8_gram2_left.bind (run row30308Orientation.signs 1 0xb276) = box30308_8_gram3_run0 :=
  box30308_8_gram3_run0_eq

private def box30308_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_8_gram3_run0 0 0 10 11 (71693881273668) false).map Grid.toRows)
private def box30308_8_gram3_left : Option (Grid 12) := box30308_8_gram3_leftRows.map Grid.ofRows
private theorem box30308_8_gram3_left_eq : splitChild? row30308Orientation.signs box30308_8_gram3_run0 0 0 10 11 (71693881273668) false = box30308_8_gram3_left := by decide +kernel

private def box30308_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_8_gram3_run0 0 0 10 11 (71693881273668) true).map Grid.toRows)
private def box30308_8_gram3_right : Option (Grid 12) := box30308_8_gram3_rightRows.map Grid.ofRows
private theorem box30308_8_gram3_right_eq : splitChild? row30308Orientation.signs box30308_8_gram3_run0 0 0 10 11 (71693881273668) true = box30308_8_gram3_right := by decide +kernel

private def box30308_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_8_gram3_left.bind (run row30308Orientation.signs 4 0x43ba43b9b4a9a3b7))).map Grid.toRows)
private def box30308_8_gram4_run0 : Option (Grid 12) := box30308_8_gram4_run0Rows.map Grid.ofRows
private theorem box30308_8_gram4_run0_eq : (box30308_8_gram3_left.bind (run row30308Orientation.signs 4 0x43ba43b9b4a9a3b7)) = box30308_8_gram4_run0 := by decide +kernel

private theorem box30308_8_gram4_run : box30308_8_gram3_left.bind (run row30308Orientation.signs 4 0x43ba43b9b4a9a3b7) = box30308_8_gram4_run0 :=
  box30308_8_gram4_run0_eq

def box30308_8_gram4 : Tree 12 := .close 4 0x43ba43b9b4a9a3b7
private theorem box30308_8_gram4_checked : box30308_8_gram4.checkToFrom row30308Orientation.signs (fun _ => false) box30308_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box30308_8_gram4_run (by decide +kernel)

private theorem box30308_8_gram5_run : box30308_8_gram3_right.bind (run row30308Orientation.signs 0 0x0) = box30308_8_gram3_right :=
  run_from_zero row30308Orientation.signs 0 box30308_8_gram3_right

private def box30308_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_8_gram3_right 0 0 7 11 (44897307582730) false).map Grid.toRows)
private def box30308_8_gram5_left : Option (Grid 12) := box30308_8_gram5_leftRows.map Grid.ofRows
private theorem box30308_8_gram5_left_eq : splitChild? row30308Orientation.signs box30308_8_gram3_right 0 0 7 11 (44897307582730) false = box30308_8_gram5_left := by decide +kernel

private def box30308_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_8_gram3_right 0 0 7 11 (44897307582730) true).map Grid.toRows)
private def box30308_8_gram5_right : Option (Grid 12) := box30308_8_gram5_rightRows.map Grid.ofRows
private theorem box30308_8_gram5_right_eq : splitChild? row30308Orientation.signs box30308_8_gram3_right 0 0 7 11 (44897307582730) true = box30308_8_gram5_right := by decide +kernel

private def box30308_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_8_gram5_left.bind (run row30308Orientation.signs 8 0xb32121303120321031ba21baa3b732b7))).map Grid.toRows)
private def box30308_8_gram6_run0 : Option (Grid 12) := box30308_8_gram6_run0Rows.map Grid.ofRows
private theorem box30308_8_gram6_run0_eq : (box30308_8_gram5_left.bind (run row30308Orientation.signs 8 0xb32121303120321031ba21baa3b732b7)) = box30308_8_gram6_run0 := by decide +kernel

private theorem box30308_8_gram6_run : box30308_8_gram5_left.bind (run row30308Orientation.signs 8 0xb32121303120321031ba21baa3b732b7) = box30308_8_gram6_run0 :=
  box30308_8_gram6_run0_eq

def box30308_8_gram6 : Tree 12 := .close 8 0xb32121303120321031ba21baa3b732b7
private theorem box30308_8_gram6_checked : box30308_8_gram6.checkToFrom row30308Orientation.signs (fun _ => false) box30308_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box30308_8_gram6_run (by decide +kernel)

private def box30308_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_8_gram5_right.bind (run row30308Orientation.signs 19 0x9175957371626152213061a931a953a7a397619771b371b2213021ba31a996b7a3b793b732b7))).map Grid.toRows)
private def box30308_8_gram7_run0 : Option (Grid 12) := box30308_8_gram7_run0Rows.map Grid.ofRows
private theorem box30308_8_gram7_run0_eq : (box30308_8_gram5_right.bind (run row30308Orientation.signs 19 0x9175957371626152213061a931a953a7a397619771b371b2213021ba31a996b7a3b793b732b7)) = box30308_8_gram7_run0 := by decide +kernel

private theorem box30308_8_gram7_run : box30308_8_gram5_right.bind (run row30308Orientation.signs 19 0x9175957371626152213061a931a953a7a397619771b371b2213021ba31a996b7a3b793b732b7) = box30308_8_gram7_run0 :=
  box30308_8_gram7_run0_eq

def box30308_8_gram7 : Tree 12 := .close 19 0x9175957371626152213061a931a953a7a397619771b371b2213021ba31a996b7a3b793b732b7
private theorem box30308_8_gram7_checked : box30308_8_gram7.checkToFrom row30308Orientation.signs (fun _ => false) box30308_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box30308_8_gram7_run (by decide +kernel)

def box30308_8_gram5 : Tree 12 := .split 0 0x0 7 11 (44897307582730) box30308_8_gram6 box30308_8_gram7
private theorem box30308_8_gram5_checked : box30308_8_gram5.checkToFrom row30308Orientation.signs (fun _ => false) box30308_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box30308_8_gram5_run box30308_8_gram5_left_eq box30308_8_gram5_right_eq box30308_8_gram6_checked box30308_8_gram7_checked

def box30308_8_gram3 : Tree 12 := .split 1 0xb276 10 11 (71693881273668) box30308_8_gram4 box30308_8_gram5
private theorem box30308_8_gram3_checked : box30308_8_gram3.checkToFrom row30308Orientation.signs (fun _ => false) box30308_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box30308_8_gram3_run box30308_8_gram3_left_eq box30308_8_gram3_right_eq box30308_8_gram4_checked box30308_8_gram5_checked

private def box30308_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_8_gram2_right.bind (run row30308Orientation.signs 4 0xb597957393b7b573))).map Grid.toRows)
private def box30308_8_gram8_run0 : Option (Grid 12) := box30308_8_gram8_run0Rows.map Grid.ofRows
private theorem box30308_8_gram8_run0_eq : (box30308_8_gram2_right.bind (run row30308Orientation.signs 4 0xb597957393b7b573)) = box30308_8_gram8_run0 := by decide +kernel

private theorem box30308_8_gram8_run : box30308_8_gram2_right.bind (run row30308Orientation.signs 4 0xb597957393b7b573) = box30308_8_gram8_run0 :=
  box30308_8_gram8_run0_eq

private def box30308_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_8_gram8_run0 0 0 10 11 (71693881273668) false).map Grid.toRows)
private def box30308_8_gram8_left : Option (Grid 12) := box30308_8_gram8_leftRows.map Grid.ofRows
private theorem box30308_8_gram8_left_eq : splitChild? row30308Orientation.signs box30308_8_gram8_run0 0 0 10 11 (71693881273668) false = box30308_8_gram8_left := by decide +kernel

private def box30308_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_8_gram8_run0 0 0 10 11 (71693881273668) true).map Grid.toRows)
private def box30308_8_gram8_right : Option (Grid 12) := box30308_8_gram8_rightRows.map Grid.ofRows
private theorem box30308_8_gram8_right_eq : splitChild? row30308Orientation.signs box30308_8_gram8_run0 0 0 10 11 (71693881273668) true = box30308_8_gram8_right := by decide +kernel

private def box30308_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_8_gram8_left.bind (run row30308Orientation.signs 7 0x43baa4b943b9b4a9b3a9b4a8a3b5))).map Grid.toRows)
private def box30308_8_gram9_run0 : Option (Grid 12) := box30308_8_gram9_run0Rows.map Grid.ofRows
private theorem box30308_8_gram9_run0_eq : (box30308_8_gram8_left.bind (run row30308Orientation.signs 7 0x43baa4b943b9b4a9b3a9b4a8a3b5)) = box30308_8_gram9_run0 := by decide +kernel

private theorem box30308_8_gram9_run : box30308_8_gram8_left.bind (run row30308Orientation.signs 7 0x43baa4b943b9b4a9b3a9b4a8a3b5) = box30308_8_gram9_run0 :=
  box30308_8_gram9_run0_eq

def box30308_8_gram9 : Tree 12 := .close 7 0x43baa4b943b9b4a9b3a9b4a8a3b5
private theorem box30308_8_gram9_checked : box30308_8_gram9.checkToFrom row30308Orientation.signs (fun _ => false) box30308_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box30308_8_gram9_run (by decide +kernel)

private theorem box30308_8_gram10_run : box30308_8_gram8_right.bind (run row30308Orientation.signs 0 0x0) = box30308_8_gram8_right :=
  run_from_zero row30308Orientation.signs 0 box30308_8_gram8_right

private def box30308_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_8_gram8_right 0 0 7 11 (90229853952006) false).map Grid.toRows)
private def box30308_8_gram10_left : Option (Grid 12) := box30308_8_gram10_leftRows.map Grid.ofRows
private theorem box30308_8_gram10_left_eq : splitChild? row30308Orientation.signs box30308_8_gram8_right 0 0 7 11 (90229853952006) false = box30308_8_gram10_left := by decide +kernel

private def box30308_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_8_gram8_right 0 0 7 11 (90229853952006) true).map Grid.toRows)
private def box30308_8_gram10_right : Option (Grid 12) := box30308_8_gram10_rightRows.map Grid.ofRows
private theorem box30308_8_gram10_right_eq : splitChild? row30308Orientation.signs box30308_8_gram8_right 0 0 7 11 (90229853952006) true = box30308_8_gram10_right := by decide +kernel

private def box30308_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_8_gram10_left.bind (run row30308Orientation.signs 21 0x9175716261a9619361522130312063a9619732b565b371b331a9b597a397957321ba96b793b763b7b276))).map Grid.toRows)
private def box30308_8_gram11_run0 : Option (Grid 12) := box30308_8_gram11_run0Rows.map Grid.ofRows
private theorem box30308_8_gram11_run0_eq : (box30308_8_gram10_left.bind (run row30308Orientation.signs 21 0x9175716261a9619361522130312063a9619732b565b371b331a9b597a397957321ba96b793b763b7b276)) = box30308_8_gram11_run0 := by decide +kernel

private theorem box30308_8_gram11_run : box30308_8_gram10_left.bind (run row30308Orientation.signs 21 0x9175716261a9619361522130312063a9619732b565b371b331a9b597a397957321ba96b793b763b7b276) = box30308_8_gram11_run0 :=
  box30308_8_gram11_run0_eq

def box30308_8_gram11 : Tree 12 := .close 21 0x9175716261a9619361522130312063a9619732b565b371b331a9b597a397957321ba96b793b763b7b276
private theorem box30308_8_gram11_checked : box30308_8_gram11.checkToFrom row30308Orientation.signs (fun _ => false) box30308_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box30308_8_gram11_run (by decide +kernel)

private def box30308_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_8_gram10_right.bind (run row30308Orientation.signs 19 0xb13232b1b23121303120321031ba21b7b19732b5b1a571959175b57395b7b597b39795b3b573))).map Grid.toRows)
private def box30308_8_gram12_run0 : Option (Grid 12) := box30308_8_gram12_run0Rows.map Grid.ofRows
private theorem box30308_8_gram12_run0_eq : (box30308_8_gram10_right.bind (run row30308Orientation.signs 19 0xb13232b1b23121303120321031ba21b7b19732b5b1a571959175b57395b7b597b39795b3b573)) = box30308_8_gram12_run0 := by decide +kernel

private theorem box30308_8_gram12_run : box30308_8_gram10_right.bind (run row30308Orientation.signs 19 0xb13232b1b23121303120321031ba21b7b19732b5b1a571959175b57395b7b597b39795b3b573) = box30308_8_gram12_run0 :=
  box30308_8_gram12_run0_eq

def box30308_8_gram12 : Tree 12 := .close 19 0xb13232b1b23121303120321031ba21b7b19732b5b1a571959175b57395b7b597b39795b3b573
private theorem box30308_8_gram12_checked : box30308_8_gram12.checkToFrom row30308Orientation.signs (fun _ => false) box30308_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box30308_8_gram12_run (by decide +kernel)

def box30308_8_gram10 : Tree 12 := .split 0 0x0 7 11 (90229853952006) box30308_8_gram11 box30308_8_gram12
private theorem box30308_8_gram10_checked : box30308_8_gram10.checkToFrom row30308Orientation.signs (fun _ => false) box30308_8_gram8_right = true :=
  Tree.checkToFrom_split_eq box30308_8_gram10_run box30308_8_gram10_left_eq box30308_8_gram10_right_eq box30308_8_gram11_checked box30308_8_gram12_checked

def box30308_8_gram8 : Tree 12 := .split 4 0xb597957393b7b573 10 11 (71693881273668) box30308_8_gram9 box30308_8_gram10
private theorem box30308_8_gram8_checked : box30308_8_gram8.checkToFrom row30308Orientation.signs (fun _ => false) box30308_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box30308_8_gram8_run box30308_8_gram8_left_eq box30308_8_gram8_right_eq box30308_8_gram9_checked box30308_8_gram10_checked

def box30308_8_gram2 : Tree 12 := .split 3 0xb194b4a8b1a8 7 11 (67563580767368) box30308_8_gram3 box30308_8_gram8
private theorem box30308_8_gram2_checked : box30308_8_gram2.checkToFrom row30308Orientation.signs (fun _ => false) box30308_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box30308_8_gram2_run box30308_8_gram2_left_eq box30308_8_gram2_right_eq box30308_8_gram3_checked box30308_8_gram8_checked

private def box30308_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_8_gram1_right.bind (run row30308Orientation.signs 3 0xb194b4a9a2b6))).map Grid.toRows)
private def box30308_8_gram13_run0 : Option (Grid 12) := box30308_8_gram13_run0Rows.map Grid.ofRows
private theorem box30308_8_gram13_run0_eq : (box30308_8_gram1_right.bind (run row30308Orientation.signs 3 0xb194b4a9a2b6)) = box30308_8_gram13_run0 := by decide +kernel

private theorem box30308_8_gram13_run : box30308_8_gram1_right.bind (run row30308Orientation.signs 3 0xb194b4a9a2b6) = box30308_8_gram13_run0 :=
  box30308_8_gram13_run0_eq

private def box30308_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_8_gram13_run0 0 0 7 11 (67563580767368) false).map Grid.toRows)
private def box30308_8_gram13_left : Option (Grid 12) := box30308_8_gram13_leftRows.map Grid.ofRows
private theorem box30308_8_gram13_left_eq : splitChild? row30308Orientation.signs box30308_8_gram13_run0 0 0 7 11 (67563580767368) false = box30308_8_gram13_left := by decide +kernel

private def box30308_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_8_gram13_run0 0 0 7 11 (67563580767368) true).map Grid.toRows)
private def box30308_8_gram13_right : Option (Grid 12) := box30308_8_gram13_rightRows.map Grid.ofRows
private theorem box30308_8_gram13_right_eq : splitChild? row30308Orientation.signs box30308_8_gram13_run0 0 0 7 11 (67563580767368) true = box30308_8_gram13_right := by decide +kernel

private def box30308_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_8_gram13_left.bind (run row30308Orientation.signs 2 0x3270b276))).map Grid.toRows)
private def box30308_8_gram14_run0 : Option (Grid 12) := box30308_8_gram14_run0Rows.map Grid.ofRows
private theorem box30308_8_gram14_run0_eq : (box30308_8_gram13_left.bind (run row30308Orientation.signs 2 0x3270b276)) = box30308_8_gram14_run0 := by decide +kernel

private theorem box30308_8_gram14_run : box30308_8_gram13_left.bind (run row30308Orientation.signs 2 0x3270b276) = box30308_8_gram14_run0 :=
  box30308_8_gram14_run0_eq

private def box30308_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_8_gram14_run0 0 0 10 11 (161973164625161) false).map Grid.toRows)
private def box30308_8_gram14_left : Option (Grid 12) := box30308_8_gram14_leftRows.map Grid.ofRows
private theorem box30308_8_gram14_left_eq : splitChild? row30308Orientation.signs box30308_8_gram14_run0 0 0 10 11 (161973164625161) false = box30308_8_gram14_left := by decide +kernel

private def box30308_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_8_gram14_run0 0 0 10 11 (161973164625161) true).map Grid.toRows)
private def box30308_8_gram14_right : Option (Grid 12) := box30308_8_gram14_rightRows.map Grid.ofRows
private theorem box30308_8_gram14_right_eq : splitChild? row30308Orientation.signs box30308_8_gram14_run0 0 0 10 11 (161973164625161) true = box30308_8_gram14_right := by decide +kernel

private def box30308_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_8_gram14_left.bind (run row30308Orientation.signs 1 0xb5a6))).map Grid.toRows)
private def box30308_8_gram15_run0 : Option (Grid 12) := box30308_8_gram15_run0Rows.map Grid.ofRows
private theorem box30308_8_gram15_run0_eq : (box30308_8_gram14_left.bind (run row30308Orientation.signs 1 0xb5a6)) = box30308_8_gram15_run0 := by decide +kernel

private theorem box30308_8_gram15_run : box30308_8_gram14_left.bind (run row30308Orientation.signs 1 0xb5a6) = box30308_8_gram15_run0 :=
  box30308_8_gram15_run0_eq

private def box30308_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_8_gram15_run0 0 0 7 11 (44897307582730) false).map Grid.toRows)
private def box30308_8_gram15_left : Option (Grid 12) := box30308_8_gram15_leftRows.map Grid.ofRows
private theorem box30308_8_gram15_left_eq : splitChild? row30308Orientation.signs box30308_8_gram15_run0 0 0 7 11 (44897307582730) false = box30308_8_gram15_left := by decide +kernel

private def box30308_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_8_gram15_run0 0 0 7 11 (44897307582730) true).map Grid.toRows)
private def box30308_8_gram15_right : Option (Grid 12) := box30308_8_gram15_rightRows.map Grid.ofRows
private theorem box30308_8_gram15_right_eq : splitChild? row30308Orientation.signs box30308_8_gram15_run0 0 0 7 11 (44897307582730) true = box30308_8_gram15_right := by decide +kernel

private def box30308_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_8_gram15_left.bind (run row30308Orientation.signs 3 0x703232b7b276))).map Grid.toRows)
private def box30308_8_gram16_run0 : Option (Grid 12) := box30308_8_gram16_run0Rows.map Grid.ofRows
private theorem box30308_8_gram16_run0_eq : (box30308_8_gram15_left.bind (run row30308Orientation.signs 3 0x703232b7b276)) = box30308_8_gram16_run0 := by decide +kernel

private theorem box30308_8_gram16_run : box30308_8_gram15_left.bind (run row30308Orientation.signs 3 0x703232b7b276) = box30308_8_gram16_run0 :=
  box30308_8_gram16_run0_eq

private def box30308_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_8_gram16_run0 0 0 10 11 (139403343787288) false).map Grid.toRows)
private def box30308_8_gram16_left : Option (Grid 12) := box30308_8_gram16_leftRows.map Grid.ofRows
private theorem box30308_8_gram16_left_eq : splitChild? row30308Orientation.signs box30308_8_gram16_run0 0 0 10 11 (139403343787288) false = box30308_8_gram16_left := by decide +kernel

private def box30308_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_8_gram16_run0 0 0 10 11 (139403343787288) true).map Grid.toRows)
private def box30308_8_gram16_right : Option (Grid 12) := box30308_8_gram16_rightRows.map Grid.ofRows
private theorem box30308_8_gram16_right_eq : splitChild? row30308Orientation.signs box30308_8_gram16_run0 0 0 10 11 (139403343787288) true = box30308_8_gram16_right := by decide +kernel

private def box30308_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_8_gram16_left.bind (run row30308Orientation.signs 10 0xb175b17371b231b2213031ba21bab1a8a3b7b5a7))).map Grid.toRows)
private def box30308_8_gram17_run0 : Option (Grid 12) := box30308_8_gram17_run0Rows.map Grid.ofRows
private theorem box30308_8_gram17_run0_eq : (box30308_8_gram16_left.bind (run row30308Orientation.signs 10 0xb175b17371b231b2213031ba21bab1a8a3b7b5a7)) = box30308_8_gram17_run0 := by decide +kernel

private theorem box30308_8_gram17_run : box30308_8_gram16_left.bind (run row30308Orientation.signs 10 0xb175b17371b231b2213031ba21bab1a8a3b7b5a7) = box30308_8_gram17_run0 :=
  box30308_8_gram17_run0_eq

def box30308_8_gram17 : Tree 12 := .close 10 0xb175b17371b231b2213031ba21bab1a8a3b7b5a7
private theorem box30308_8_gram17_checked : box30308_8_gram17.checkToFrom row30308Orientation.signs (fun _ => false) box30308_8_gram16_left = true :=
  Tree.checkToFrom_close_eq box30308_8_gram17_run (by decide +kernel)

private def box30308_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_8_gram16_right.bind (run row30308Orientation.signs 22 0xa19491b3b153b132a931b1203120a4b893b732b791a421b3b073312021bab4a9a4b8b3a8a3b7b5a7a2b6b1a5))).map Grid.toRows)
private def box30308_8_gram18_run0 : Option (Grid 12) := box30308_8_gram18_run0Rows.map Grid.ofRows
private theorem box30308_8_gram18_run0_eq : (box30308_8_gram16_right.bind (run row30308Orientation.signs 22 0xa19491b3b153b132a931b1203120a4b893b732b791a421b3b073312021bab4a9a4b8b3a8a3b7b5a7a2b6b1a5)) = box30308_8_gram18_run0 := by decide +kernel

private theorem box30308_8_gram18_run : box30308_8_gram16_right.bind (run row30308Orientation.signs 22 0xa19491b3b153b132a931b1203120a4b893b732b791a421b3b073312021bab4a9a4b8b3a8a3b7b5a7a2b6b1a5) = box30308_8_gram18_run0 :=
  box30308_8_gram18_run0_eq

def box30308_8_gram18 : Tree 12 := .close 22 0xa19491b3b153b132a931b1203120a4b893b732b791a421b3b073312021bab4a9a4b8b3a8a3b7b5a7a2b6b1a5
private theorem box30308_8_gram18_checked : box30308_8_gram18.checkToFrom row30308Orientation.signs (fun _ => false) box30308_8_gram16_right = true :=
  Tree.checkToFrom_close_eq box30308_8_gram18_run (by decide +kernel)

def box30308_8_gram16 : Tree 12 := .split 3 0x703232b7b276 10 11 (139403343787288) box30308_8_gram17 box30308_8_gram18
private theorem box30308_8_gram16_checked : box30308_8_gram16.checkToFrom row30308Orientation.signs (fun _ => false) box30308_8_gram15_left = true :=
  Tree.checkToFrom_split_eq box30308_8_gram16_run box30308_8_gram16_left_eq box30308_8_gram16_right_eq box30308_8_gram17_checked box30308_8_gram18_checked

private def box30308_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_8_gram15_right.bind (run row30308Orientation.signs 22 0x321031b9b1a621a6b194619391636152a2912130312031a921a993b763b732b761979276b3a896b7a3b792b7))).map Grid.toRows)
private def box30308_8_gram19_run0 : Option (Grid 12) := box30308_8_gram19_run0Rows.map Grid.ofRows
private theorem box30308_8_gram19_run0_eq : (box30308_8_gram15_right.bind (run row30308Orientation.signs 22 0x321031b9b1a621a6b194619391636152a2912130312031a921a993b763b732b761979276b3a896b7a3b792b7)) = box30308_8_gram19_run0 := by decide +kernel

private theorem box30308_8_gram19_run : box30308_8_gram15_right.bind (run row30308Orientation.signs 22 0x321031b9b1a621a6b194619391636152a2912130312031a921a993b763b732b761979276b3a896b7a3b792b7) = box30308_8_gram19_run0 :=
  box30308_8_gram19_run0_eq

def box30308_8_gram19 : Tree 12 := .close 22 0x321031b9b1a621a6b194619391636152a2912130312031a921a993b763b732b761979276b3a896b7a3b792b7
private theorem box30308_8_gram19_checked : box30308_8_gram19.checkToFrom row30308Orientation.signs (fun _ => false) box30308_8_gram15_right = true :=
  Tree.checkToFrom_close_eq box30308_8_gram19_run (by decide +kernel)

def box30308_8_gram15 : Tree 12 := .split 1 0xb5a6 7 11 (44897307582730) box30308_8_gram16 box30308_8_gram19
private theorem box30308_8_gram15_checked : box30308_8_gram15.checkToFrom row30308Orientation.signs (fun _ => false) box30308_8_gram14_left = true :=
  Tree.checkToFrom_split_eq box30308_8_gram15_run box30308_8_gram15_left_eq box30308_8_gram15_right_eq box30308_8_gram16_checked box30308_8_gram19_checked

private theorem box30308_8_gram20_run : box30308_8_gram14_right.bind (run row30308Orientation.signs 0 0x0) = box30308_8_gram14_right :=
  run_from_zero row30308Orientation.signs 0 box30308_8_gram14_right

private def box30308_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_8_gram14_right 0 0 7 11 (44897307582730) false).map Grid.toRows)
private def box30308_8_gram20_left : Option (Grid 12) := box30308_8_gram20_leftRows.map Grid.ofRows
private theorem box30308_8_gram20_left_eq : splitChild? row30308Orientation.signs box30308_8_gram14_right 0 0 7 11 (44897307582730) false = box30308_8_gram20_left := by decide +kernel

private def box30308_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_8_gram14_right 0 0 7 11 (44897307582730) true).map Grid.toRows)
private def box30308_8_gram20_right : Option (Grid 12) := box30308_8_gram20_rightRows.map Grid.ofRows
private theorem box30308_8_gram20_right_eq : splitChild? row30308Orientation.signs box30308_8_gram14_right 0 0 7 11 (44897307582730) true = box30308_8_gram20_right := by decide +kernel

private def box30308_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_8_gram20_left.bind (run row30308Orientation.signs 28 0xb1a6b1946193916331b26152b19421b3916361523270312091a421b365a270323120b4a9b1a921a9a9b796b793b763b792b732b7a2b6b276))).map Grid.toRows)
private def box30308_8_gram21_run0 : Option (Grid 12) := box30308_8_gram21_run0Rows.map Grid.ofRows
private theorem box30308_8_gram21_run0_eq : (box30308_8_gram20_left.bind (run row30308Orientation.signs 28 0xb1a6b1946193916331b26152b19421b3916361523270312091a421b365a270323120b4a9b1a921a9a9b796b793b763b792b732b7a2b6b276)) = box30308_8_gram21_run0 := by decide +kernel

private theorem box30308_8_gram21_run : box30308_8_gram20_left.bind (run row30308Orientation.signs 28 0xb1a6b1946193916331b26152b19421b3916361523270312091a421b365a270323120b4a9b1a921a9a9b796b793b763b792b732b7a2b6b276) = box30308_8_gram21_run0 :=
  box30308_8_gram21_run0_eq

def box30308_8_gram21 : Tree 12 := .close 28 0xb1a6b1946193916331b26152b19421b3916361523270312091a421b365a270323120b4a9b1a921a9a9b796b793b763b792b732b7a2b6b276
private theorem box30308_8_gram21_checked : box30308_8_gram21.checkToFrom row30308Orientation.signs (fun _ => false) box30308_8_gram20_left = true :=
  Tree.checkToFrom_close_eq box30308_8_gram21_run (by decide +kernel)

private def box30308_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_8_gram20_right.bind (run row30308Orientation.signs 1 0xb0a7))).map Grid.toRows)
private def box30308_8_gram22_run0 : Option (Grid 12) := box30308_8_gram22_run0Rows.map Grid.ofRows
private theorem box30308_8_gram22_run0_eq : (box30308_8_gram20_right.bind (run row30308Orientation.signs 1 0xb0a7)) = box30308_8_gram22_run0 := by decide +kernel

private theorem box30308_8_gram22_run : box30308_8_gram20_right.bind (run row30308Orientation.signs 1 0xb0a7) = box30308_8_gram22_run0 :=
  box30308_8_gram22_run0_eq

def box30308_8_gram22 : Tree 12 := .close 1 0xb0a7
private theorem box30308_8_gram22_checked : box30308_8_gram22.checkToFrom row30308Orientation.signs (fun _ => false) box30308_8_gram20_right = true :=
  Tree.checkToFrom_close_eq box30308_8_gram22_run (by decide +kernel)

def box30308_8_gram20 : Tree 12 := .split 0 0x0 7 11 (44897307582730) box30308_8_gram21 box30308_8_gram22
private theorem box30308_8_gram20_checked : box30308_8_gram20.checkToFrom row30308Orientation.signs (fun _ => false) box30308_8_gram14_right = true :=
  Tree.checkToFrom_split_eq box30308_8_gram20_run box30308_8_gram20_left_eq box30308_8_gram20_right_eq box30308_8_gram21_checked box30308_8_gram22_checked

def box30308_8_gram14 : Tree 12 := .split 2 0x3270b276 10 11 (161973164625161) box30308_8_gram15 box30308_8_gram20
private theorem box30308_8_gram14_checked : box30308_8_gram14.checkToFrom row30308Orientation.signs (fun _ => false) box30308_8_gram13_left = true :=
  Tree.checkToFrom_split_eq box30308_8_gram14_run box30308_8_gram14_left_eq box30308_8_gram14_right_eq box30308_8_gram15_checked box30308_8_gram20_checked

private def box30308_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_8_gram13_right.bind (run row30308Orientation.signs 14 0x86ba86b7b59795b393b7b597b5739573b3a8a3b793b763b7b2a6ba76))).map Grid.toRows)
private def box30308_8_gram23_run0 : Option (Grid 12) := box30308_8_gram23_run0Rows.map Grid.ofRows
private theorem box30308_8_gram23_run0_eq : (box30308_8_gram13_right.bind (run row30308Orientation.signs 14 0x86ba86b7b59795b393b7b597b5739573b3a8a3b793b763b7b2a6ba76)) = box30308_8_gram23_run0 := by decide +kernel

private theorem box30308_8_gram23_run : box30308_8_gram13_right.bind (run row30308Orientation.signs 14 0x86ba86b7b59795b393b7b597b5739573b3a8a3b793b763b7b2a6ba76) = box30308_8_gram23_run0 :=
  box30308_8_gram23_run0_eq

private def box30308_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_8_gram23_run0 0 0 10 11 (144871488810465) false).map Grid.toRows)
private def box30308_8_gram23_left : Option (Grid 12) := box30308_8_gram23_leftRows.map Grid.ofRows
private theorem box30308_8_gram23_left_eq : splitChild? row30308Orientation.signs box30308_8_gram23_run0 0 0 10 11 (144871488810465) false = box30308_8_gram23_left := by decide +kernel

private def box30308_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_8_gram23_run0 0 0 10 11 (144871488810465) true).map Grid.toRows)
private def box30308_8_gram23_right : Option (Grid 12) := box30308_8_gram23_rightRows.map Grid.ofRows
private theorem box30308_8_gram23_right_eq : splitChild? row30308Orientation.signs box30308_8_gram23_run0 0 0 10 11 (144871488810465) true = box30308_8_gram23_right := by decide +kernel

private def box30308_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_8_gram23_left.bind (run row30308Orientation.signs 30 0x703171b931b9b1a69175716261a9619791a671b3b194619791a6619771b33196b1a596b3615221a963a893b792b7927696b365b386ba63bab3a863a8))).map Grid.toRows)
private def box30308_8_gram24_run0 : Option (Grid 12) := box30308_8_gram24_run0Rows.map Grid.ofRows
private theorem box30308_8_gram24_run0_eq : (box30308_8_gram23_left.bind (run row30308Orientation.signs 30 0x703171b931b9b1a69175716261a9619791a671b3b194619791a6619771b33196b1a596b3615221a963a893b792b7927696b365b386ba63bab3a863a8)) = box30308_8_gram24_run0 := by decide +kernel

private theorem box30308_8_gram24_run : box30308_8_gram23_left.bind (run row30308Orientation.signs 30 0x703171b931b9b1a69175716261a9619791a671b3b194619791a6619771b33196b1a596b3615221a963a893b792b7927696b365b386ba63bab3a863a8) = box30308_8_gram24_run0 :=
  box30308_8_gram24_run0_eq

def box30308_8_gram24 : Tree 12 := .close 30 0x703171b931b9b1a69175716261a9619791a671b3b194619791a6619771b33196b1a596b3615221a963a893b792b7927696b365b386ba63bab3a863a8
private theorem box30308_8_gram24_checked : box30308_8_gram24.checkToFrom row30308Orientation.signs (fun _ => false) box30308_8_gram23_left = true :=
  Tree.checkToFrom_close_eq box30308_8_gram24_run (by decide +kernel)

private def box30308_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_8_gram23_right.bind (run row30308Orientation.signs 1 0xb0a7))).map Grid.toRows)
private def box30308_8_gram25_run0 : Option (Grid 12) := box30308_8_gram25_run0Rows.map Grid.ofRows
private theorem box30308_8_gram25_run0_eq : (box30308_8_gram23_right.bind (run row30308Orientation.signs 1 0xb0a7)) = box30308_8_gram25_run0 := by decide +kernel

private theorem box30308_8_gram25_run : box30308_8_gram23_right.bind (run row30308Orientation.signs 1 0xb0a7) = box30308_8_gram25_run0 :=
  box30308_8_gram25_run0_eq

def box30308_8_gram25 : Tree 12 := .close 1 0xb0a7
private theorem box30308_8_gram25_checked : box30308_8_gram25.checkToFrom row30308Orientation.signs (fun _ => false) box30308_8_gram23_right = true :=
  Tree.checkToFrom_close_eq box30308_8_gram25_run (by decide +kernel)

def box30308_8_gram23 : Tree 12 := .split 14 0x86ba86b7b59795b393b7b597b5739573b3a8a3b793b763b7b2a6ba76 10 11 (144871488810465) box30308_8_gram24 box30308_8_gram25
private theorem box30308_8_gram23_checked : box30308_8_gram23.checkToFrom row30308Orientation.signs (fun _ => false) box30308_8_gram13_right = true :=
  Tree.checkToFrom_split_eq box30308_8_gram23_run box30308_8_gram23_left_eq box30308_8_gram23_right_eq box30308_8_gram24_checked box30308_8_gram25_checked

def box30308_8_gram13 : Tree 12 := .split 3 0xb194b4a9a2b6 7 11 (67563580767368) box30308_8_gram14 box30308_8_gram23
private theorem box30308_8_gram13_checked : box30308_8_gram13.checkToFrom row30308Orientation.signs (fun _ => false) box30308_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box30308_8_gram13_run box30308_8_gram13_left_eq box30308_8_gram13_right_eq box30308_8_gram14_checked box30308_8_gram23_checked

def box30308_8_gram1 : Tree 12 := .split 1 0xb276 10 11 (116833522949415) box30308_8_gram2 box30308_8_gram13
private theorem box30308_8_gram1_checked : box30308_8_gram1.checkToFrom row30308Orientation.signs (fun _ => false) box30308_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box30308_8_gram1_run box30308_8_gram1_left_eq box30308_8_gram1_right_eq box30308_8_gram2_checked box30308_8_gram13_checked

private def box30308_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_8_gram0_right.bind (run row30308Orientation.signs 1 0xb397))).map Grid.toRows)
private def box30308_8_gram26_run0 : Option (Grid 12) := box30308_8_gram26_run0Rows.map Grid.ofRows
private theorem box30308_8_gram26_run0_eq : (box30308_8_gram0_right.bind (run row30308Orientation.signs 1 0xb397)) = box30308_8_gram26_run0 := by decide +kernel

private theorem box30308_8_gram26_run : box30308_8_gram0_right.bind (run row30308Orientation.signs 1 0xb397) = box30308_8_gram26_run0 :=
  box30308_8_gram26_run0_eq

def box30308_8_gram26 : Tree 12 := .close 1 0xb397
private theorem box30308_8_gram26_checked : box30308_8_gram26.checkToFrom row30308Orientation.signs (fun _ => false) box30308_8_gram0_right = true :=
  Tree.checkToFrom_close_eq box30308_8_gram26_run (by decide +kernel)

def box30308_8_gram0 : Tree 12 := .split 3 0xa27691a46572 7 11 (112896127136645) box30308_8_gram1 box30308_8_gram26
private theorem box30308_8_gram0_checked : box30308_8_gram0.checkToFrom row30308Orientation.signs (fun _ => false) box30308_8_start = true :=
  Tree.checkToFrom_split_eq box30308_8_gram0_run box30308_8_gram0_left_eq box30308_8_gram0_right_eq box30308_8_gram1_checked box30308_8_gram26_checked

def box30308_8 : CoherenceTree 12 := .box box30308_8_gram0

theorem box30308_8_checked : box30308_8.withAngles row30308Pattern row30308Orientation.signs row30308Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30308Pattern) (s := row30308Orientation.signs) (cuts := row30308Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box30308_8_gram0)
    box30308_8_start_eq box30308_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
