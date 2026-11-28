module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27141 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27141_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27141Pattern row27141Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box27141_2_start : Option (Grid 12) := box27141_2_startRows.map Grid.ofRows
private theorem box27141_2_start_eq : (some (angleStart row27141Pattern row27141Cuts (204526754952379, 204896190859312))) = box27141_2_start := by decide +kernel

private def box27141_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_2_start.bind (run row27141Orientation.signs 9 0x86722130321054a3a04376a298b1b0412130))).map Grid.toRows)
private def box27141_2_gram0_run0 : Option (Grid 12) := box27141_2_gram0_run0Rows.map Grid.ofRows
private theorem box27141_2_gram0_run0_eq : (box27141_2_start.bind (run row27141Orientation.signs 9 0x86722130321054a3a04376a298b1b0412130)) = box27141_2_gram0_run0 := by decide +kernel

private theorem box27141_2_gram0_run : box27141_2_start.bind (run row27141Orientation.signs 9 0x86722130321054a3a04376a298b1b0412130) = box27141_2_gram0_run0 :=
  box27141_2_gram0_run0_eq

private def box27141_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_2_gram0_run0 0 0 1 6 (112690954108126) false).map Grid.toRows)
private def box27141_2_gram0_left : Option (Grid 12) := box27141_2_gram0_leftRows.map Grid.ofRows
private theorem box27141_2_gram0_left_eq : splitChild? row27141Orientation.signs box27141_2_gram0_run0 0 0 1 6 (112690954108126) false = box27141_2_gram0_left := by decide +kernel

private def box27141_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_2_gram0_run0 0 0 1 6 (112690954108126) true).map Grid.toRows)
private def box27141_2_gram0_right : Option (Grid 12) := box27141_2_gram0_rightRows.map Grid.ofRows
private theorem box27141_2_gram0_right_eq : splitChild? row27141Orientation.signs box27141_2_gram0_run0 0 0 1 6 (112690954108126) true = box27141_2_gram0_right := by decide +kernel

private def box27141_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_2_gram0_left.bind (run row27141Orientation.signs 8 0x869186b1b65186b961b5a165b6916351))).map Grid.toRows)
private def box27141_2_gram1_run0 : Option (Grid 12) := box27141_2_gram1_run0Rows.map Grid.ofRows
private theorem box27141_2_gram1_run0_eq : (box27141_2_gram0_left.bind (run row27141Orientation.signs 8 0x869186b1b65186b961b5a165b6916351)) = box27141_2_gram1_run0 := by decide +kernel

private theorem box27141_2_gram1_run : box27141_2_gram0_left.bind (run row27141Orientation.signs 8 0x869186b1b65186b961b5a165b6916351) = box27141_2_gram1_run0 :=
  box27141_2_gram1_run0_eq

private def box27141_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_2_gram1_run0 0 0 4 6 (-76800161796253) false).map Grid.toRows)
private def box27141_2_gram1_left : Option (Grid 12) := box27141_2_gram1_leftRows.map Grid.ofRows
private theorem box27141_2_gram1_left_eq : splitChild? row27141Orientation.signs box27141_2_gram1_run0 0 0 4 6 (-76800161796253) false = box27141_2_gram1_left := by decide +kernel

private def box27141_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_2_gram1_run0 0 0 4 6 (-76800161796253) true).map Grid.toRows)
private def box27141_2_gram1_right : Option (Grid 12) := box27141_2_gram1_rightRows.map Grid.ofRows
private theorem box27141_2_gram1_right_eq : splitChild? row27141Orientation.signs box27141_2_gram1_run0 0 0 4 6 (-76800161796253) true = box27141_2_gram1_right := by decide +kernel

private def box27141_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_2_gram1_left.bind (run row27141Orientation.signs 25 0x8653854184a6a861a1638653854184a663945463a86193a66394a96464a993a66394a96464a9a96464a993a463a4a694a964))).map Grid.toRows)
private def box27141_2_gram2_run0 : Option (Grid 12) := box27141_2_gram2_run0Rows.map Grid.ofRows
private theorem box27141_2_gram2_run0_eq : (box27141_2_gram1_left.bind (run row27141Orientation.signs 25 0x8653854184a6a861a1638653854184a663945463a86193a66394a96464a993a66394a96464a9a96464a993a463a4a694a964)) = box27141_2_gram2_run0 := by decide +kernel

private theorem box27141_2_gram2_run : box27141_2_gram1_left.bind (run row27141Orientation.signs 25 0x8653854184a6a861a1638653854184a663945463a86193a66394a96464a993a66394a96464a9a96464a993a463a4a694a964) = box27141_2_gram2_run0 :=
  box27141_2_gram2_run0_eq

private def box27141_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_2_gram2_run0 0 0 1 6 (74683431918551) false).map Grid.toRows)
private def box27141_2_gram2_left : Option (Grid 12) := box27141_2_gram2_leftRows.map Grid.ofRows
private theorem box27141_2_gram2_left_eq : splitChild? row27141Orientation.signs box27141_2_gram2_run0 0 0 1 6 (74683431918551) false = box27141_2_gram2_left := by decide +kernel

private def box27141_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_2_gram2_run0 0 0 1 6 (74683431918551) true).map Grid.toRows)
private def box27141_2_gram2_right : Option (Grid 12) := box27141_2_gram2_rightRows.map Grid.ofRows
private theorem box27141_2_gram2_right_eq : splitChild? row27141Orientation.signs box27141_2_gram2_run0 0 0 1 6 (74683431918551) true = box27141_2_gram2_right := by decide +kernel

private def box27141_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_2_gram2_left.bind (run row27141Orientation.signs 2 0xa694a961))).map Grid.toRows)
private def box27141_2_gram3_run0 : Option (Grid 12) := box27141_2_gram3_run0Rows.map Grid.ofRows
private theorem box27141_2_gram3_run0_eq : (box27141_2_gram2_left.bind (run row27141Orientation.signs 2 0xa694a961)) = box27141_2_gram3_run0 := by decide +kernel

private theorem box27141_2_gram3_run : box27141_2_gram2_left.bind (run row27141Orientation.signs 2 0xa694a961) = box27141_2_gram3_run0 :=
  box27141_2_gram3_run0_eq

def box27141_2_gram3 : Tree 12 := .close 2 0xa694a961
private theorem box27141_2_gram3_checked : box27141_2_gram3.checkToFrom row27141Orientation.signs (fun _ => false) box27141_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box27141_2_gram3_run (by decide +kernel)

private def box27141_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_2_gram2_right.bind (run row27141Orientation.signs 7 0xa06360a2a062a287a86182616031))).map Grid.toRows)
private def box27141_2_gram4_run0 : Option (Grid 12) := box27141_2_gram4_run0Rows.map Grid.ofRows
private theorem box27141_2_gram4_run0_eq : (box27141_2_gram2_right.bind (run row27141Orientation.signs 7 0xa06360a2a062a287a86182616031)) = box27141_2_gram4_run0 := by decide +kernel

private theorem box27141_2_gram4_run : box27141_2_gram2_right.bind (run row27141Orientation.signs 7 0xa06360a2a062a287a86182616031) = box27141_2_gram4_run0 :=
  box27141_2_gram4_run0_eq

def box27141_2_gram4 : Tree 12 := .close 7 0xa06360a2a062a287a86182616031
private theorem box27141_2_gram4_checked : box27141_2_gram4.checkToFrom row27141Orientation.signs (fun _ => false) box27141_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box27141_2_gram4_run (by decide +kernel)

def box27141_2_gram2 : Tree 12 := .split 25 0x8653854184a6a861a1638653854184a663945463a86193a66394a96464a993a66394a96464a9a96464a993a463a4a694a964 1 6 (74683431918551) box27141_2_gram3 box27141_2_gram4
private theorem box27141_2_gram2_checked : box27141_2_gram2.checkToFrom row27141Orientation.signs (fun _ => false) box27141_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box27141_2_gram2_run box27141_2_gram2_left_eq box27141_2_gram2_right_eq box27141_2_gram3_checked box27141_2_gram4_checked

private theorem box27141_2_gram5_run : box27141_2_gram1_right.bind (run row27141Orientation.signs 0 0x0) = box27141_2_gram1_right :=
  run_from_zero row27141Orientation.signs 0 box27141_2_gram1_right

private def box27141_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_2_gram1_right 0 0 1 6 (74683431918551) false).map Grid.toRows)
private def box27141_2_gram5_left : Option (Grid 12) := box27141_2_gram5_leftRows.map Grid.ofRows
private theorem box27141_2_gram5_left_eq : splitChild? row27141Orientation.signs box27141_2_gram1_right 0 0 1 6 (74683431918551) false = box27141_2_gram5_left := by decide +kernel

private def box27141_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_2_gram1_right 0 0 1 6 (74683431918551) true).map Grid.toRows)
private def box27141_2_gram5_right : Option (Grid 12) := box27141_2_gram5_rightRows.map Grid.ofRows
private theorem box27141_2_gram5_right_eq : splitChild? row27141Orientation.signs box27141_2_gram1_right 0 0 1 6 (74683431918551) true = box27141_2_gram5_right := by decide +kernel

private def box27141_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_2_gram5_left.bind (run row27141Orientation.signs 5 0xb1a4a164ba61b461b651))).map Grid.toRows)
private def box27141_2_gram6_run0 : Option (Grid 12) := box27141_2_gram6_run0Rows.map Grid.ofRows
private theorem box27141_2_gram6_run0_eq : (box27141_2_gram5_left.bind (run row27141Orientation.signs 5 0xb1a4a164ba61b461b651)) = box27141_2_gram6_run0 := by decide +kernel

private theorem box27141_2_gram6_run : box27141_2_gram5_left.bind (run row27141Orientation.signs 5 0xb1a4a164ba61b461b651) = box27141_2_gram6_run0 :=
  box27141_2_gram6_run0_eq

def box27141_2_gram6 : Tree 12 := .close 5 0xb1a4a164ba61b461b651
private theorem box27141_2_gram6_checked : box27141_2_gram6.checkToFrom row27141Orientation.signs (fun _ => false) box27141_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box27141_2_gram6_run (by decide +kernel)

private def box27141_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_2_gram5_right.bind (run row27141Orientation.signs 1 0x6381))).map Grid.toRows)
private def box27141_2_gram7_run0 : Option (Grid 12) := box27141_2_gram7_run0Rows.map Grid.ofRows
private theorem box27141_2_gram7_run0_eq : (box27141_2_gram5_right.bind (run row27141Orientation.signs 1 0x6381)) = box27141_2_gram7_run0 := by decide +kernel

private theorem box27141_2_gram7_run : box27141_2_gram5_right.bind (run row27141Orientation.signs 1 0x6381) = box27141_2_gram7_run0 :=
  box27141_2_gram7_run0_eq

private def box27141_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_2_gram7_run0 0 0 4 6 (-46276845860070) false).map Grid.toRows)
private def box27141_2_gram7_left : Option (Grid 12) := box27141_2_gram7_leftRows.map Grid.ofRows
private theorem box27141_2_gram7_left_eq : splitChild? row27141Orientation.signs box27141_2_gram7_run0 0 0 4 6 (-46276845860070) false = box27141_2_gram7_left := by decide +kernel

private def box27141_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_2_gram7_run0 0 0 4 6 (-46276845860070) true).map Grid.toRows)
private def box27141_2_gram7_right : Option (Grid 12) := box27141_2_gram7_rightRows.map Grid.ofRows
private theorem box27141_2_gram7_right_eq : splitChild? row27141Orientation.signs box27141_2_gram7_run0 0 0 4 6 (-46276845860070) true = box27141_2_gram7_right := by decide +kernel

private def box27141_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_2_gram7_left.bind (run row27141Orientation.signs 8 0x43616341639463a1a19693a4a964a164))).map Grid.toRows)
private def box27141_2_gram8_run0 : Option (Grid 12) := box27141_2_gram8_run0Rows.map Grid.ofRows
private theorem box27141_2_gram8_run0_eq : (box27141_2_gram7_left.bind (run row27141Orientation.signs 8 0x43616341639463a1a19693a4a964a164)) = box27141_2_gram8_run0 := by decide +kernel

private theorem box27141_2_gram8_run : box27141_2_gram7_left.bind (run row27141Orientation.signs 8 0x43616341639463a1a19693a4a964a164) = box27141_2_gram8_run0 :=
  box27141_2_gram8_run0_eq

def box27141_2_gram8 : Tree 12 := .close 8 0x43616341639463a1a19693a4a964a164
private theorem box27141_2_gram8_checked : box27141_2_gram8.checkToFrom row27141Orientation.signs (fun _ => false) box27141_2_gram7_left = true :=
  Tree.checkToFrom_close_eq box27141_2_gram8_run (by decide +kernel)

private def box27141_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_2_gram7_right.bind (run row27141Orientation.signs 2 0x43616341))).map Grid.toRows)
private def box27141_2_gram9_run0 : Option (Grid 12) := box27141_2_gram9_run0Rows.map Grid.ofRows
private theorem box27141_2_gram9_run0_eq : (box27141_2_gram7_right.bind (run row27141Orientation.signs 2 0x43616341)) = box27141_2_gram9_run0 := by decide +kernel

private theorem box27141_2_gram9_run : box27141_2_gram7_right.bind (run row27141Orientation.signs 2 0x43616341) = box27141_2_gram9_run0 :=
  box27141_2_gram9_run0_eq

def box27141_2_gram9 : Tree 12 := .close 2 0x43616341
private theorem box27141_2_gram9_checked : box27141_2_gram9.checkToFrom row27141Orientation.signs (fun _ => false) box27141_2_gram7_right = true :=
  Tree.checkToFrom_close_eq box27141_2_gram9_run (by decide +kernel)

def box27141_2_gram7 : Tree 12 := .split 1 0x6381 4 6 (-46276845860070) box27141_2_gram8 box27141_2_gram9
private theorem box27141_2_gram7_checked : box27141_2_gram7.checkToFrom row27141Orientation.signs (fun _ => false) box27141_2_gram5_right = true :=
  Tree.checkToFrom_split_eq box27141_2_gram7_run box27141_2_gram7_left_eq box27141_2_gram7_right_eq box27141_2_gram8_checked box27141_2_gram9_checked

def box27141_2_gram5 : Tree 12 := .split 0 0x0 1 6 (74683431918551) box27141_2_gram6 box27141_2_gram7
private theorem box27141_2_gram5_checked : box27141_2_gram5.checkToFrom row27141Orientation.signs (fun _ => false) box27141_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box27141_2_gram5_run box27141_2_gram5_left_eq box27141_2_gram5_right_eq box27141_2_gram6_checked box27141_2_gram7_checked

def box27141_2_gram1 : Tree 12 := .split 8 0x869186b1b65186b961b5a165b6916351 4 6 (-76800161796253) box27141_2_gram2 box27141_2_gram5
private theorem box27141_2_gram1_checked : box27141_2_gram1.checkToFrom row27141Orientation.signs (fun _ => false) box27141_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27141_2_gram1_run box27141_2_gram1_left_eq box27141_2_gram1_right_eq box27141_2_gram2_checked box27141_2_gram5_checked

private def box27141_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_2_gram0_right.bind (run row27141Orientation.signs 2 0x86b9b691))).map Grid.toRows)
private def box27141_2_gram10_run0 : Option (Grid 12) := box27141_2_gram10_run0Rows.map Grid.ofRows
private theorem box27141_2_gram10_run0_eq : (box27141_2_gram0_right.bind (run row27141Orientation.signs 2 0x86b9b691)) = box27141_2_gram10_run0 := by decide +kernel

private theorem box27141_2_gram10_run : box27141_2_gram0_right.bind (run row27141Orientation.signs 2 0x86b9b691) = box27141_2_gram10_run0 :=
  box27141_2_gram10_run0_eq

private def box27141_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_2_gram10_run0 0 0 4 6 (-76800161796253) false).map Grid.toRows)
private def box27141_2_gram10_left : Option (Grid 12) := box27141_2_gram10_leftRows.map Grid.ofRows
private theorem box27141_2_gram10_left_eq : splitChild? row27141Orientation.signs box27141_2_gram10_run0 0 0 4 6 (-76800161796253) false = box27141_2_gram10_left := by decide +kernel

private def box27141_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_2_gram10_run0 0 0 4 6 (-76800161796253) true).map Grid.toRows)
private def box27141_2_gram10_right : Option (Grid 12) := box27141_2_gram10_rightRows.map Grid.ofRows
private theorem box27141_2_gram10_right_eq : splitChild? row27141Orientation.signs box27141_2_gram10_run0 0 0 4 6 (-76800161796253) true = box27141_2_gram10_right := by decide +kernel

private def box27141_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_2_gram10_left.bind (run row27141Orientation.signs 1 0x63a4))).map Grid.toRows)
private def box27141_2_gram11_run0 : Option (Grid 12) := box27141_2_gram11_run0Rows.map Grid.ofRows
private theorem box27141_2_gram11_run0_eq : (box27141_2_gram10_left.bind (run row27141Orientation.signs 1 0x63a4)) = box27141_2_gram11_run0 := by decide +kernel

private theorem box27141_2_gram11_run : box27141_2_gram10_left.bind (run row27141Orientation.signs 1 0x63a4) = box27141_2_gram11_run0 :=
  box27141_2_gram11_run0_eq

private def box27141_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_2_gram11_run0 0 0 1 6 (143169054707711) false).map Grid.toRows)
private def box27141_2_gram11_left : Option (Grid 12) := box27141_2_gram11_leftRows.map Grid.ofRows
private theorem box27141_2_gram11_left_eq : splitChild? row27141Orientation.signs box27141_2_gram11_run0 0 0 1 6 (143169054707711) false = box27141_2_gram11_left := by decide +kernel

private def box27141_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_2_gram11_run0 0 0 1 6 (143169054707711) true).map Grid.toRows)
private def box27141_2_gram11_right : Option (Grid 12) := box27141_2_gram11_rightRows.map Grid.ofRows
private theorem box27141_2_gram11_right_eq : splitChild? row27141Orientation.signs box27141_2_gram11_run0 0 0 1 6 (143169054707711) true = box27141_2_gram11_right := by decide +kernel

private def box27141_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_2_gram11_left.bind (run row27141Orientation.signs 1 0x8631))).map Grid.toRows)
private def box27141_2_gram12_run0 : Option (Grid 12) := box27141_2_gram12_run0Rows.map Grid.ofRows
private theorem box27141_2_gram12_run0_eq : (box27141_2_gram11_left.bind (run row27141Orientation.signs 1 0x8631)) = box27141_2_gram12_run0 := by decide +kernel

private theorem box27141_2_gram12_run : box27141_2_gram11_left.bind (run row27141Orientation.signs 1 0x8631) = box27141_2_gram12_run0 :=
  box27141_2_gram12_run0_eq

private def box27141_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_2_gram12_run0 0 0 4 6 (-105945688185197) false).map Grid.toRows)
private def box27141_2_gram12_left : Option (Grid 12) := box27141_2_gram12_leftRows.map Grid.ofRows
private theorem box27141_2_gram12_left_eq : splitChild? row27141Orientation.signs box27141_2_gram12_run0 0 0 4 6 (-105945688185197) false = box27141_2_gram12_left := by decide +kernel

private def box27141_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_2_gram12_run0 0 0 4 6 (-105945688185197) true).map Grid.toRows)
private def box27141_2_gram12_right : Option (Grid 12) := box27141_2_gram12_rightRows.map Grid.ofRows
private theorem box27141_2_gram12_right_eq : splitChild? row27141Orientation.signs box27141_2_gram12_run0 0 0 4 6 (-105945688185197) true = box27141_2_gram12_right := by decide +kernel

private def box27141_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_2_gram12_left.bind (run row27141Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27141_2_gram13_run0 : Option (Grid 12) := box27141_2_gram13_run0Rows.map Grid.ofRows
private theorem box27141_2_gram13_run0_eq : (box27141_2_gram12_left.bind (run row27141Orientation.signs 1 0x6041)) = box27141_2_gram13_run0 := by decide +kernel

private theorem box27141_2_gram13_run : box27141_2_gram12_left.bind (run row27141Orientation.signs 1 0x6041) = box27141_2_gram13_run0 :=
  box27141_2_gram13_run0_eq

def box27141_2_gram13 : Tree 12 := .close 1 0x6041
private theorem box27141_2_gram13_checked : box27141_2_gram13.checkToFrom row27141Orientation.signs (fun _ => false) box27141_2_gram12_left = true :=
  Tree.checkToFrom_close_eq box27141_2_gram13_run (by decide +kernel)

private def box27141_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_2_gram12_right.bind (run row27141Orientation.signs 18 0x3120219882a792a632a6a263a65332a0a287a8918261869463948493a04193a4a964a164))).map Grid.toRows)
private def box27141_2_gram14_run0 : Option (Grid 12) := box27141_2_gram14_run0Rows.map Grid.ofRows
private theorem box27141_2_gram14_run0_eq : (box27141_2_gram12_right.bind (run row27141Orientation.signs 18 0x3120219882a792a632a6a263a65332a0a287a8918261869463948493a04193a4a964a164)) = box27141_2_gram14_run0 := by decide +kernel

private theorem box27141_2_gram14_run : box27141_2_gram12_right.bind (run row27141Orientation.signs 18 0x3120219882a792a632a6a263a65332a0a287a8918261869463948493a04193a4a964a164) = box27141_2_gram14_run0 :=
  box27141_2_gram14_run0_eq

def box27141_2_gram14 : Tree 12 := .close 18 0x3120219882a792a632a6a263a65332a0a287a8918261869463948493a04193a4a964a164
private theorem box27141_2_gram14_checked : box27141_2_gram14.checkToFrom row27141Orientation.signs (fun _ => false) box27141_2_gram12_right = true :=
  Tree.checkToFrom_close_eq box27141_2_gram14_run (by decide +kernel)

def box27141_2_gram12 : Tree 12 := .split 1 0x8631 4 6 (-105945688185197) box27141_2_gram13 box27141_2_gram14
private theorem box27141_2_gram12_checked : box27141_2_gram12.checkToFrom row27141Orientation.signs (fun _ => false) box27141_2_gram11_left = true :=
  Tree.checkToFrom_split_eq box27141_2_gram12_run box27141_2_gram12_left_eq box27141_2_gram12_right_eq box27141_2_gram13_checked box27141_2_gram14_checked

private def box27141_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_2_gram11_right.bind (run row27141Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27141_2_gram15_run0 : Option (Grid 12) := box27141_2_gram15_run0Rows.map Grid.ofRows
private theorem box27141_2_gram15_run0_eq : (box27141_2_gram11_right.bind (run row27141Orientation.signs 1 0x6041)) = box27141_2_gram15_run0 := by decide +kernel

private theorem box27141_2_gram15_run : box27141_2_gram11_right.bind (run row27141Orientation.signs 1 0x6041) = box27141_2_gram15_run0 :=
  box27141_2_gram15_run0_eq

def box27141_2_gram15 : Tree 12 := .close 1 0x6041
private theorem box27141_2_gram15_checked : box27141_2_gram15.checkToFrom row27141Orientation.signs (fun _ => false) box27141_2_gram11_right = true :=
  Tree.checkToFrom_close_eq box27141_2_gram15_run (by decide +kernel)

def box27141_2_gram11 : Tree 12 := .split 1 0x63a4 1 6 (143169054707711) box27141_2_gram12 box27141_2_gram15
private theorem box27141_2_gram11_checked : box27141_2_gram11.checkToFrom row27141Orientation.signs (fun _ => false) box27141_2_gram10_left = true :=
  Tree.checkToFrom_split_eq box27141_2_gram11_run box27141_2_gram11_left_eq box27141_2_gram11_right_eq box27141_2_gram12_checked box27141_2_gram15_checked

private theorem box27141_2_gram16_run : box27141_2_gram10_right.bind (run row27141Orientation.signs 0 0x0) = box27141_2_gram10_right :=
  run_from_zero row27141Orientation.signs 0 box27141_2_gram10_right

private def box27141_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_2_gram10_right 0 0 1 6 (158793572483719) false).map Grid.toRows)
private def box27141_2_gram16_left : Option (Grid 12) := box27141_2_gram16_leftRows.map Grid.ofRows
private theorem box27141_2_gram16_left_eq : splitChild? row27141Orientation.signs box27141_2_gram10_right 0 0 1 6 (158793572483719) false = box27141_2_gram16_left := by decide +kernel

private def box27141_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_2_gram10_right 0 0 1 6 (158793572483719) true).map Grid.toRows)
private def box27141_2_gram16_right : Option (Grid 12) := box27141_2_gram16_rightRows.map Grid.ofRows
private theorem box27141_2_gram16_right_eq : splitChild? row27141Orientation.signs box27141_2_gram10_right 0 0 1 6 (158793572483719) true = box27141_2_gram16_right := by decide +kernel

private theorem box27141_2_gram17_run : box27141_2_gram16_left.bind (run row27141Orientation.signs 0 0x0) = box27141_2_gram16_left :=
  run_from_zero row27141Orientation.signs 0 box27141_2_gram16_left

private def box27141_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_2_gram16_left 0 0 4 6 (-46276845860070) false).map Grid.toRows)
private def box27141_2_gram17_left : Option (Grid 12) := box27141_2_gram17_leftRows.map Grid.ofRows
private theorem box27141_2_gram17_left_eq : splitChild? row27141Orientation.signs box27141_2_gram16_left 0 0 4 6 (-46276845860070) false = box27141_2_gram17_left := by decide +kernel

private def box27141_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_2_gram16_left 0 0 4 6 (-46276845860070) true).map Grid.toRows)
private def box27141_2_gram17_right : Option (Grid 12) := box27141_2_gram17_rightRows.map Grid.ofRows
private theorem box27141_2_gram17_right_eq : splitChild? row27141Orientation.signs box27141_2_gram16_left 0 0 4 6 (-46276845860070) true = box27141_2_gram17_right := by decide +kernel

private def box27141_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_2_gram17_left.bind (run row27141Orientation.signs 5 0x6394a89193a463a4a964))).map Grid.toRows)
private def box27141_2_gram18_run0 : Option (Grid 12) := box27141_2_gram18_run0Rows.map Grid.ofRows
private theorem box27141_2_gram18_run0_eq : (box27141_2_gram17_left.bind (run row27141Orientation.signs 5 0x6394a89193a463a4a964)) = box27141_2_gram18_run0 := by decide +kernel

private theorem box27141_2_gram18_run : box27141_2_gram17_left.bind (run row27141Orientation.signs 5 0x6394a89193a463a4a964) = box27141_2_gram18_run0 :=
  box27141_2_gram18_run0_eq

private def box27141_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_2_gram18_run0 0 0 1 6 (135742263295922) false).map Grid.toRows)
private def box27141_2_gram18_left : Option (Grid 12) := box27141_2_gram18_leftRows.map Grid.ofRows
private theorem box27141_2_gram18_left_eq : splitChild? row27141Orientation.signs box27141_2_gram18_run0 0 0 1 6 (135742263295922) false = box27141_2_gram18_left := by decide +kernel

private def box27141_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_2_gram18_run0 0 0 1 6 (135742263295922) true).map Grid.toRows)
private def box27141_2_gram18_right : Option (Grid 12) := box27141_2_gram18_rightRows.map Grid.ofRows
private theorem box27141_2_gram18_right_eq : splitChild? row27141Orientation.signs box27141_2_gram18_run0 0 0 1 6 (135742263295922) true = box27141_2_gram18_right := by decide +kernel

private theorem box27141_2_gram19_run : box27141_2_gram18_left.bind (run row27141Orientation.signs 0 0x0) = box27141_2_gram18_left :=
  run_from_zero row27141Orientation.signs 0 box27141_2_gram18_left

private def box27141_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_2_gram18_left 0 0 4 6 (-61538503828162) false).map Grid.toRows)
private def box27141_2_gram19_left : Option (Grid 12) := box27141_2_gram19_leftRows.map Grid.ofRows
private theorem box27141_2_gram19_left_eq : splitChild? row27141Orientation.signs box27141_2_gram18_left 0 0 4 6 (-61538503828162) false = box27141_2_gram19_left := by decide +kernel

private def box27141_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_2_gram18_left 0 0 4 6 (-61538503828162) true).map Grid.toRows)
private def box27141_2_gram19_right : Option (Grid 12) := box27141_2_gram19_rightRows.map Grid.ofRows
private theorem box27141_2_gram19_right_eq : splitChild? row27141Orientation.signs box27141_2_gram18_left 0 0 4 6 (-61538503828162) true = box27141_2_gram19_right := by decide +kernel

private def box27141_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_2_gram19_left.bind (run row27141Orientation.signs 23 0x60a2a062a2876094908490648463a6539043a8918261863163408694a194a9649364a653603184a963a46394a964))).map Grid.toRows)
private def box27141_2_gram20_run0 : Option (Grid 12) := box27141_2_gram20_run0Rows.map Grid.ofRows
private theorem box27141_2_gram20_run0_eq : (box27141_2_gram19_left.bind (run row27141Orientation.signs 23 0x60a2a062a2876094908490648463a6539043a8918261863163408694a194a9649364a653603184a963a46394a964)) = box27141_2_gram20_run0 := by decide +kernel

private theorem box27141_2_gram20_run : box27141_2_gram19_left.bind (run row27141Orientation.signs 23 0x60a2a062a2876094908490648463a6539043a8918261863163408694a194a9649364a653603184a963a46394a964) = box27141_2_gram20_run0 :=
  box27141_2_gram20_run0_eq

def box27141_2_gram20 : Tree 12 := .close 23 0x60a2a062a2876094908490648463a6539043a8918261863163408694a194a9649364a653603184a963a46394a964
private theorem box27141_2_gram20_checked : box27141_2_gram20.checkToFrom row27141Orientation.signs (fun _ => false) box27141_2_gram19_left = true :=
  Tree.checkToFrom_close_eq box27141_2_gram20_run (by decide +kernel)

private def box27141_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_2_gram19_right.bind (run row27141Orientation.signs 22 0xa06360a2a062a041a287a194a364a164a653604382616341863163406310869484a3a89160316394a964a164))).map Grid.toRows)
private def box27141_2_gram21_run0 : Option (Grid 12) := box27141_2_gram21_run0Rows.map Grid.ofRows
private theorem box27141_2_gram21_run0_eq : (box27141_2_gram19_right.bind (run row27141Orientation.signs 22 0xa06360a2a062a041a287a194a364a164a653604382616341863163406310869484a3a89160316394a964a164)) = box27141_2_gram21_run0 := by decide +kernel

private theorem box27141_2_gram21_run : box27141_2_gram19_right.bind (run row27141Orientation.signs 22 0xa06360a2a062a041a287a194a364a164a653604382616341863163406310869484a3a89160316394a964a164) = box27141_2_gram21_run0 :=
  box27141_2_gram21_run0_eq

def box27141_2_gram21 : Tree 12 := .close 22 0xa06360a2a062a041a287a194a364a164a653604382616341863163406310869484a3a89160316394a964a164
private theorem box27141_2_gram21_checked : box27141_2_gram21.checkToFrom row27141Orientation.signs (fun _ => false) box27141_2_gram19_right = true :=
  Tree.checkToFrom_close_eq box27141_2_gram21_run (by decide +kernel)

def box27141_2_gram19 : Tree 12 := .split 0 0x0 4 6 (-61538503828162) box27141_2_gram20 box27141_2_gram21
private theorem box27141_2_gram19_checked : box27141_2_gram19.checkToFrom row27141Orientation.signs (fun _ => false) box27141_2_gram18_left = true :=
  Tree.checkToFrom_split_eq box27141_2_gram19_run box27141_2_gram19_left_eq box27141_2_gram19_right_eq box27141_2_gram20_checked box27141_2_gram21_checked

private def box27141_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_2_gram18_right.bind (run row27141Orientation.signs 32 0xa273a263a65363a253a27382a35263818261526186212130321082a7a2872165869452a38463a26363a286728261213082a7a2878694a25376a286728261325082a784a68694a25386725261213082a784a68694a263325084a68694a8915261213084a68694849398b1a891504132506310b165a164b6915461526150616041))).map Grid.toRows)
private def box27141_2_gram22_run0 : Option (Grid 12) := box27141_2_gram22_run0Rows.map Grid.ofRows
private theorem box27141_2_gram22_run0_eq : (box27141_2_gram18_right.bind (run row27141Orientation.signs 32 0xa273a263a65363a253a27382a35263818261526186212130321082a7a2872165869452a38463a26363a286728261213082a7a2878694a25376a286728261325082a784a68694a25386725261213082a784a68694a263325084a68694a8915261213084a68694849398b1a891504132506310b165a164b6915461526150616041)) = box27141_2_gram22_run0 := by decide +kernel

private def box27141_2_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_2_gram22_run0.bind (run row27141Orientation.signs 32 0xa273a263a65363a253a27382a35263818261526186212130321082a7a2872165869452a38463a26363a286728261213082a7a2878694a25376a2867282613250))).map Grid.toRows)
private def box27141_2_gram22_run32 : Option (Grid 12) := box27141_2_gram22_run32Rows.map Grid.ofRows
private theorem box27141_2_gram22_run32_eq : (box27141_2_gram22_run0.bind (run row27141Orientation.signs 32 0xa273a263a65363a253a27382a35263818261526186212130321082a7a2872165869452a38463a26363a286728261213082a7a2878694a25376a2867282613250)) = box27141_2_gram22_run32 := by decide +kernel

private theorem box27141_2_gram22_run : box27141_2_gram18_right.bind (run row27141Orientation.signs 64 0xa273a263a65363a253a27382a35263818261526186212130321082a7a2872165869452a38463a26363a286728261213082a7a2878694a25376a286728261325082a784a68694a25386725261213082a784a68694a263325084a68694a8915261213084a68694849398b1a891504132506310b165a164b6915461526150616041) = box27141_2_gram22_run32 :=
  run_from_eq row27141Orientation.signs 32 32 0xa273a263a65363a253a27382a35263818261526186212130321082a7a2872165869452a38463a26363a286728261213082a7a2878694a25376a286728261325082a784a68694a25386725261213082a784a68694a263325084a68694a8915261213084a68694849398b1a891504132506310b165a164b6915461526150616041 box27141_2_gram22_run0_eq (box27141_2_gram22_run32_eq)

def box27141_2_gram22 : Tree 12 := .close 64 0xa273a263a65363a253a27382a35263818261526186212130321082a7a2872165869452a38463a26363a286728261213082a7a2878694a25376a286728261325082a784a68694a25386725261213082a784a68694a263325084a68694a8915261213084a68694849398b1a891504132506310b165a164b6915461526150616041
private theorem box27141_2_gram22_checked : box27141_2_gram22.checkToFrom row27141Orientation.signs (fun _ => false) box27141_2_gram18_right = true :=
  Tree.checkToFrom_close_eq box27141_2_gram22_run (by decide +kernel)

def box27141_2_gram18 : Tree 12 := .split 5 0x6394a89193a463a4a964 1 6 (135742263295922) box27141_2_gram19 box27141_2_gram22
private theorem box27141_2_gram18_checked : box27141_2_gram18.checkToFrom row27141Orientation.signs (fun _ => false) box27141_2_gram17_left = true :=
  Tree.checkToFrom_split_eq box27141_2_gram18_run box27141_2_gram18_left_eq box27141_2_gram18_right_eq box27141_2_gram19_checked box27141_2_gram22_checked

private theorem box27141_2_gram23_run : box27141_2_gram17_right.bind (run row27141Orientation.signs 0 0x0) = box27141_2_gram17_right :=
  run_from_zero row27141Orientation.signs 0 box27141_2_gram17_right

private def box27141_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_2_gram17_right 0 0 1 6 (135742263295922) false).map Grid.toRows)
private def box27141_2_gram23_left : Option (Grid 12) := box27141_2_gram23_leftRows.map Grid.ofRows
private theorem box27141_2_gram23_left_eq : splitChild? row27141Orientation.signs box27141_2_gram17_right 0 0 1 6 (135742263295922) false = box27141_2_gram23_left := by decide +kernel

private def box27141_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_2_gram17_right 0 0 1 6 (135742263295922) true).map Grid.toRows)
private def box27141_2_gram23_right : Option (Grid 12) := box27141_2_gram23_rightRows.map Grid.ofRows
private theorem box27141_2_gram23_right_eq : splitChild? row27141Orientation.signs box27141_2_gram17_right 0 0 1 6 (135742263295922) true = box27141_2_gram23_right := by decide +kernel

private def box27141_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_2_gram23_left.bind (run row27141Orientation.signs 19 0xb186b16586b1b6818641843086b9806484638631b640b4108410b06580615061634160416310))).map Grid.toRows)
private def box27141_2_gram24_run0 : Option (Grid 12) := box27141_2_gram24_run0Rows.map Grid.ofRows
private theorem box27141_2_gram24_run0_eq : (box27141_2_gram23_left.bind (run row27141Orientation.signs 19 0xb186b16586b1b6818641843086b9806484638631b640b4108410b06580615061634160416310)) = box27141_2_gram24_run0 := by decide +kernel

private theorem box27141_2_gram24_run : box27141_2_gram23_left.bind (run row27141Orientation.signs 19 0xb186b16586b1b6818641843086b9806484638631b640b4108410b06580615061634160416310) = box27141_2_gram24_run0 :=
  box27141_2_gram24_run0_eq

def box27141_2_gram24 : Tree 12 := .close 19 0xb186b16586b1b6818641843086b9806484638631b640b4108410b06580615061634160416310
private theorem box27141_2_gram24_checked : box27141_2_gram24.checkToFrom row27141Orientation.signs (fun _ => false) box27141_2_gram23_left = true :=
  Tree.checkToFrom_close_eq box27141_2_gram24_run (by decide +kernel)

private def box27141_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_2_gram23_right.bind (run row27141Orientation.signs 9 0x86b998b132506310b165b691526150616041))).map Grid.toRows)
private def box27141_2_gram25_run0 : Option (Grid 12) := box27141_2_gram25_run0Rows.map Grid.ofRows
private theorem box27141_2_gram25_run0_eq : (box27141_2_gram23_right.bind (run row27141Orientation.signs 9 0x86b998b132506310b165b691526150616041)) = box27141_2_gram25_run0 := by decide +kernel

private theorem box27141_2_gram25_run : box27141_2_gram23_right.bind (run row27141Orientation.signs 9 0x86b998b132506310b165b691526150616041) = box27141_2_gram25_run0 :=
  box27141_2_gram25_run0_eq

private def box27141_2_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_2_gram25_run0 0 0 4 6 (-31015187891978) false).map Grid.toRows)
private def box27141_2_gram25_left : Option (Grid 12) := box27141_2_gram25_leftRows.map Grid.ofRows
private theorem box27141_2_gram25_left_eq : splitChild? row27141Orientation.signs box27141_2_gram25_run0 0 0 4 6 (-31015187891978) false = box27141_2_gram25_left := by decide +kernel

private def box27141_2_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_2_gram25_run0 0 0 4 6 (-31015187891978) true).map Grid.toRows)
private def box27141_2_gram25_right : Option (Grid 12) := box27141_2_gram25_rightRows.map Grid.ofRows
private theorem box27141_2_gram25_right_eq : splitChild? row27141Orientation.signs box27141_2_gram25_run0 0 0 4 6 (-31015187891978) true = box27141_2_gram25_right := by decide +kernel

private def box27141_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_2_gram25_left.bind (run row27141Orientation.signs 22 0x526121308694325084a6869484a686945261213084a6869484a3a89150413250a964a1645461526160412130))).map Grid.toRows)
private def box27141_2_gram26_run0 : Option (Grid 12) := box27141_2_gram26_run0Rows.map Grid.ofRows
private theorem box27141_2_gram26_run0_eq : (box27141_2_gram25_left.bind (run row27141Orientation.signs 22 0x526121308694325084a6869484a686945261213084a6869484a3a89150413250a964a1645461526160412130)) = box27141_2_gram26_run0 := by decide +kernel

private theorem box27141_2_gram26_run : box27141_2_gram25_left.bind (run row27141Orientation.signs 22 0x526121308694325084a6869484a686945261213084a6869484a3a89150413250a964a1645461526160412130) = box27141_2_gram26_run0 :=
  box27141_2_gram26_run0_eq

private def box27141_2_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_2_gram26_run0 0 0 1 6 (147267917889820) false).map Grid.toRows)
private def box27141_2_gram26_left : Option (Grid 12) := box27141_2_gram26_leftRows.map Grid.ofRows
private theorem box27141_2_gram26_left_eq : splitChild? row27141Orientation.signs box27141_2_gram26_run0 0 0 1 6 (147267917889820) false = box27141_2_gram26_left := by decide +kernel

private def box27141_2_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_2_gram26_run0 0 0 1 6 (147267917889820) true).map Grid.toRows)
private def box27141_2_gram26_right : Option (Grid 12) := box27141_2_gram26_rightRows.map Grid.ofRows
private theorem box27141_2_gram26_right_eq : splitChild? row27141Orientation.signs box27141_2_gram26_run0 0 0 1 6 (147267917889820) true = box27141_2_gram26_right := by decide +kernel

private def box27141_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_2_gram26_left.bind (run row27141Orientation.signs 18 0x986498b16481846186418640843086949184806484638653856163416041863163406310))).map Grid.toRows)
private def box27141_2_gram27_run0 : Option (Grid 12) := box27141_2_gram27_run0Rows.map Grid.ofRows
private theorem box27141_2_gram27_run0_eq : (box27141_2_gram26_left.bind (run row27141Orientation.signs 18 0x986498b16481846186418640843086949184806484638653856163416041863163406310)) = box27141_2_gram27_run0 := by decide +kernel

private theorem box27141_2_gram27_run : box27141_2_gram26_left.bind (run row27141Orientation.signs 18 0x986498b16481846186418640843086949184806484638653856163416041863163406310) = box27141_2_gram27_run0 :=
  box27141_2_gram27_run0_eq

def box27141_2_gram27 : Tree 12 := .close 18 0x986498b16481846186418640843086949184806484638653856163416041863163406310
private theorem box27141_2_gram27_checked : box27141_2_gram27.checkToFrom row27141Orientation.signs (fun _ => false) box27141_2_gram26_left = true :=
  Tree.checkToFrom_close_eq box27141_2_gram27_run (by decide +kernel)

private def box27141_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_2_gram26_right.bind (run row27141Orientation.signs 30 0x219882a78296218686949184a8638463a26398b1928132508640634082a7b1658694918480648463a253b69152615061634160418631325063406310))).map Grid.toRows)
private def box27141_2_gram28_run0 : Option (Grid 12) := box27141_2_gram28_run0Rows.map Grid.ofRows
private theorem box27141_2_gram28_run0_eq : (box27141_2_gram26_right.bind (run row27141Orientation.signs 30 0x219882a78296218686949184a8638463a26398b1928132508640634082a7b1658694918480648463a253b69152615061634160418631325063406310)) = box27141_2_gram28_run0 := by decide +kernel

private theorem box27141_2_gram28_run : box27141_2_gram26_right.bind (run row27141Orientation.signs 30 0x219882a78296218686949184a8638463a26398b1928132508640634082a7b1658694918480648463a253b69152615061634160418631325063406310) = box27141_2_gram28_run0 :=
  box27141_2_gram28_run0_eq

def box27141_2_gram28 : Tree 12 := .close 30 0x219882a78296218686949184a8638463a26398b1928132508640634082a7b1658694918480648463a253b69152615061634160418631325063406310
private theorem box27141_2_gram28_checked : box27141_2_gram28.checkToFrom row27141Orientation.signs (fun _ => false) box27141_2_gram26_right = true :=
  Tree.checkToFrom_close_eq box27141_2_gram28_run (by decide +kernel)

def box27141_2_gram26 : Tree 12 := .split 22 0x526121308694325084a6869484a686945261213084a6869484a3a89150413250a964a1645461526160412130 1 6 (147267917889820) box27141_2_gram27 box27141_2_gram28
private theorem box27141_2_gram26_checked : box27141_2_gram26.checkToFrom row27141Orientation.signs (fun _ => false) box27141_2_gram25_left = true :=
  Tree.checkToFrom_split_eq box27141_2_gram26_run box27141_2_gram26_left_eq box27141_2_gram26_right_eq box27141_2_gram27_checked box27141_2_gram28_checked

private def box27141_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_2_gram25_right.bind (run row27141Orientation.signs 32 0x21b8b2a882a7a287b2968296b684a8648463a25386b1b68192815261b45186418640213082a7b1658694a864b6548463a253546186313250546352615061634160412130))).map Grid.toRows)
private def box27141_2_gram29_run0 : Option (Grid 12) := box27141_2_gram29_run0Rows.map Grid.ofRows
private theorem box27141_2_gram29_run0_eq : (box27141_2_gram25_right.bind (run row27141Orientation.signs 32 0x21b8b2a882a7a287b2968296b684a8648463a25386b1b68192815261b45186418640213082a7b1658694a864b6548463a253546186313250546352615061634160412130)) = box27141_2_gram29_run0 := by decide +kernel

private def box27141_2_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_2_gram29_run0.bind (run row27141Orientation.signs 2 0x21b8b2a8))).map Grid.toRows)
private def box27141_2_gram29_run32 : Option (Grid 12) := box27141_2_gram29_run32Rows.map Grid.ofRows
private theorem box27141_2_gram29_run32_eq : (box27141_2_gram29_run0.bind (run row27141Orientation.signs 2 0x21b8b2a8)) = box27141_2_gram29_run32 := by decide +kernel

private theorem box27141_2_gram29_run : box27141_2_gram25_right.bind (run row27141Orientation.signs 34 0x21b8b2a882a7a287b2968296b684a8648463a25386b1b68192815261b45186418640213082a7b1658694a864b6548463a253546186313250546352615061634160412130) = box27141_2_gram29_run32 :=
  run_from_eq row27141Orientation.signs 32 2 0x21b8b2a882a7a287b2968296b684a8648463a25386b1b68192815261b45186418640213082a7b1658694a864b6548463a253546186313250546352615061634160412130 box27141_2_gram29_run0_eq (box27141_2_gram29_run32_eq)

def box27141_2_gram29 : Tree 12 := .close 34 0x21b8b2a882a7a287b2968296b684a8648463a25386b1b68192815261b45186418640213082a7b1658694a864b6548463a253546186313250546352615061634160412130
private theorem box27141_2_gram29_checked : box27141_2_gram29.checkToFrom row27141Orientation.signs (fun _ => false) box27141_2_gram25_right = true :=
  Tree.checkToFrom_close_eq box27141_2_gram29_run (by decide +kernel)

def box27141_2_gram25 : Tree 12 := .split 9 0x86b998b132506310b165b691526150616041 4 6 (-31015187891978) box27141_2_gram26 box27141_2_gram29
private theorem box27141_2_gram25_checked : box27141_2_gram25.checkToFrom row27141Orientation.signs (fun _ => false) box27141_2_gram23_right = true :=
  Tree.checkToFrom_split_eq box27141_2_gram25_run box27141_2_gram25_left_eq box27141_2_gram25_right_eq box27141_2_gram26_checked box27141_2_gram29_checked

def box27141_2_gram23 : Tree 12 := .split 0 0x0 1 6 (135742263295922) box27141_2_gram24 box27141_2_gram25
private theorem box27141_2_gram23_checked : box27141_2_gram23.checkToFrom row27141Orientation.signs (fun _ => false) box27141_2_gram17_right = true :=
  Tree.checkToFrom_split_eq box27141_2_gram23_run box27141_2_gram23_left_eq box27141_2_gram23_right_eq box27141_2_gram24_checked box27141_2_gram25_checked

def box27141_2_gram17 : Tree 12 := .split 0 0x0 4 6 (-46276845860070) box27141_2_gram18 box27141_2_gram23
private theorem box27141_2_gram17_checked : box27141_2_gram17.checkToFrom row27141Orientation.signs (fun _ => false) box27141_2_gram16_left = true :=
  Tree.checkToFrom_split_eq box27141_2_gram17_run box27141_2_gram17_left_eq box27141_2_gram17_right_eq box27141_2_gram18_checked box27141_2_gram23_checked

private def box27141_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_2_gram16_right.bind (run row27141Orientation.signs 3 0x7062b6916041))).map Grid.toRows)
private def box27141_2_gram30_run0 : Option (Grid 12) := box27141_2_gram30_run0Rows.map Grid.ofRows
private theorem box27141_2_gram30_run0_eq : (box27141_2_gram16_right.bind (run row27141Orientation.signs 3 0x7062b6916041)) = box27141_2_gram30_run0 := by decide +kernel

private theorem box27141_2_gram30_run : box27141_2_gram16_right.bind (run row27141Orientation.signs 3 0x7062b6916041) = box27141_2_gram30_run0 :=
  box27141_2_gram30_run0_eq

private def box27141_2_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_2_gram30_run0 0 0 4 6 (-46276845860070) false).map Grid.toRows)
private def box27141_2_gram30_left : Option (Grid 12) := box27141_2_gram30_leftRows.map Grid.ofRows
private theorem box27141_2_gram30_left_eq : splitChild? row27141Orientation.signs box27141_2_gram30_run0 0 0 4 6 (-46276845860070) false = box27141_2_gram30_left := by decide +kernel

private def box27141_2_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_2_gram30_run0 0 0 4 6 (-46276845860070) true).map Grid.toRows)
private def box27141_2_gram30_right : Option (Grid 12) := box27141_2_gram30_rightRows.map Grid.ofRows
private theorem box27141_2_gram30_right_eq : splitChild? row27141Orientation.signs box27141_2_gram30_run0 0 0 4 6 (-46276845860070) true = box27141_2_gram30_right := by decide +kernel

private def box27141_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_2_gram30_left.bind (run row27141Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27141_2_gram31_run0 : Option (Grid 12) := box27141_2_gram31_run0Rows.map Grid.ofRows
private theorem box27141_2_gram31_run0_eq : (box27141_2_gram30_left.bind (run row27141Orientation.signs 1 0x6041)) = box27141_2_gram31_run0 := by decide +kernel

private theorem box27141_2_gram31_run : box27141_2_gram30_left.bind (run row27141Orientation.signs 1 0x6041) = box27141_2_gram31_run0 :=
  box27141_2_gram31_run0_eq

def box27141_2_gram31 : Tree 12 := .close 1 0x6041
private theorem box27141_2_gram31_checked : box27141_2_gram31.checkToFrom row27141Orientation.signs (fun _ => false) box27141_2_gram30_left = true :=
  Tree.checkToFrom_close_eq box27141_2_gram31_run (by decide +kernel)

private def box27141_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_2_gram30_right.bind (run row27141Orientation.signs 2 0xa964a164))).map Grid.toRows)
private def box27141_2_gram32_run0 : Option (Grid 12) := box27141_2_gram32_run0Rows.map Grid.ofRows
private theorem box27141_2_gram32_run0_eq : (box27141_2_gram30_right.bind (run row27141Orientation.signs 2 0xa964a164)) = box27141_2_gram32_run0 := by decide +kernel

private theorem box27141_2_gram32_run : box27141_2_gram30_right.bind (run row27141Orientation.signs 2 0xa964a164) = box27141_2_gram32_run0 :=
  box27141_2_gram32_run0_eq

private def box27141_2_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_2_gram32_run0 0 0 1 6 (181844881671515) false).map Grid.toRows)
private def box27141_2_gram32_left : Option (Grid 12) := box27141_2_gram32_leftRows.map Grid.ofRows
private theorem box27141_2_gram32_left_eq : splitChild? row27141Orientation.signs box27141_2_gram32_run0 0 0 1 6 (181844881671515) false = box27141_2_gram32_left := by decide +kernel

private def box27141_2_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_2_gram32_run0 0 0 1 6 (181844881671515) true).map Grid.toRows)
private def box27141_2_gram32_right : Option (Grid 12) := box27141_2_gram32_rightRows.map Grid.ofRows
private theorem box27141_2_gram32_right_eq : splitChild? row27141Orientation.signs box27141_2_gram32_run0 0 0 1 6 (181844881671515) true = box27141_2_gram32_right := by decide +kernel

private def box27141_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_2_gram32_left.bind (run row27141Orientation.signs 32 0xa28774a67064a25376a2a07282b1a891504154a03250a1402130a28774a670645263a25376a2a072a8913250a140a28774a670645263a25376a2a07282b1a891a1402130a28774a62165706476a2a07282b1a8913250a1402130a28774a670645263a25376a2a07282b132502130a28774a67064a25376a282b1b28182a7a28774a6b2965263a25376a282b1b29192813250213082a7b296a2765263a25376a292813250213082a72165a263526332505263a891325042a6526398b150413250b165546152615061634163406310))).map Grid.toRows)
private def box27141_2_gram33_run0 : Option (Grid 12) := box27141_2_gram33_run0Rows.map Grid.ofRows
private theorem box27141_2_gram33_run0_eq : (box27141_2_gram32_left.bind (run row27141Orientation.signs 32 0xa28774a67064a25376a2a07282b1a891504154a03250a1402130a28774a670645263a25376a2a072a8913250a140a28774a670645263a25376a2a07282b1a891a1402130a28774a62165706476a2a07282b1a8913250a1402130a28774a670645263a25376a2a07282b132502130a28774a67064a25376a282b1b28182a7a28774a6b2965263a25376a282b1b29192813250213082a7b296a2765263a25376a292813250213082a72165a263526332505263a891325042a6526398b150413250b165546152615061634163406310)) = box27141_2_gram33_run0 := by decide +kernel

private def box27141_2_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_2_gram33_run0.bind (run row27141Orientation.signs 32 0xa28774a67064a25376a2a07282b1a891504154a03250a1402130a28774a670645263a25376a2a072a8913250a140a28774a670645263a25376a2a07282b1a891a1402130a28774a62165706476a2a07282b1a8913250a1402130a28774a670645263a25376a2a07282b132502130a28774a67064a25376a282b1b28182a7a28774a6b2965263a25376a282b1b291))).map Grid.toRows)
private def box27141_2_gram33_run32 : Option (Grid 12) := box27141_2_gram33_run32Rows.map Grid.ofRows
private theorem box27141_2_gram33_run32_eq : (box27141_2_gram33_run0.bind (run row27141Orientation.signs 32 0xa28774a67064a25376a2a07282b1a891504154a03250a1402130a28774a670645263a25376a2a072a8913250a140a28774a670645263a25376a2a07282b1a891a1402130a28774a62165706476a2a07282b1a8913250a1402130a28774a670645263a25376a2a07282b132502130a28774a67064a25376a282b1b28182a7a28774a6b2965263a25376a282b1b291)) = box27141_2_gram33_run32 := by decide +kernel

private def box27141_2_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_2_gram33_run32.bind (run row27141Orientation.signs 32 0xa28774a67064a25376a2a07282b1a891504154a03250a1402130a28774a670645263a25376a2a072a8913250a140a28774a670645263a25376a2a07282b1a891a1402130a28774a62165706476a2))).map Grid.toRows)
private def box27141_2_gram33_run64 : Option (Grid 12) := box27141_2_gram33_run64Rows.map Grid.ofRows
private theorem box27141_2_gram33_run64_eq : (box27141_2_gram33_run32.bind (run row27141Orientation.signs 32 0xa28774a67064a25376a2a07282b1a891504154a03250a1402130a28774a670645263a25376a2a072a8913250a140a28774a670645263a25376a2a07282b1a891a1402130a28774a62165706476a2)) = box27141_2_gram33_run64 := by decide +kernel

private def box27141_2_gram33_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_2_gram33_run64.bind (run row27141Orientation.signs 7 0xa28774a67064a25376a2a07282b1))).map Grid.toRows)
private def box27141_2_gram33_run96 : Option (Grid 12) := box27141_2_gram33_run96Rows.map Grid.ofRows
private theorem box27141_2_gram33_run96_eq : (box27141_2_gram33_run64.bind (run row27141Orientation.signs 7 0xa28774a67064a25376a2a07282b1)) = box27141_2_gram33_run96 := by decide +kernel

private theorem box27141_2_gram33_run : box27141_2_gram32_left.bind (run row27141Orientation.signs 103 0xa28774a67064a25376a2a07282b1a891504154a03250a1402130a28774a670645263a25376a2a072a8913250a140a28774a670645263a25376a2a07282b1a891a1402130a28774a62165706476a2a07282b1a8913250a1402130a28774a670645263a25376a2a07282b132502130a28774a67064a25376a282b1b28182a7a28774a6b2965263a25376a282b1b29192813250213082a7b296a2765263a25376a292813250213082a72165a263526332505263a891325042a6526398b150413250b165546152615061634163406310) = box27141_2_gram33_run96 :=
  run_from_eq row27141Orientation.signs 32 71 0xa28774a67064a25376a2a07282b1a891504154a03250a1402130a28774a670645263a25376a2a072a8913250a140a28774a670645263a25376a2a07282b1a891a1402130a28774a62165706476a2a07282b1a8913250a1402130a28774a670645263a25376a2a07282b132502130a28774a67064a25376a282b1b28182a7a28774a6b2965263a25376a282b1b29192813250213082a7b296a2765263a25376a292813250213082a72165a263526332505263a891325042a6526398b150413250b165546152615061634163406310 box27141_2_gram33_run0_eq (run_from_eq row27141Orientation.signs 32 39 0xa28774a67064a25376a2a07282b1a891504154a03250a1402130a28774a670645263a25376a2a072a8913250a140a28774a670645263a25376a2a07282b1a891a1402130a28774a62165706476a2a07282b1a8913250a1402130a28774a670645263a25376a2a07282b132502130a28774a67064a25376a282b1b28182a7a28774a6b2965263a25376a282b1b291 box27141_2_gram33_run32_eq (run_from_eq row27141Orientation.signs 32 7 0xa28774a67064a25376a2a07282b1a891504154a03250a1402130a28774a670645263a25376a2a072a8913250a140a28774a670645263a25376a2a07282b1a891a1402130a28774a62165706476a2 box27141_2_gram33_run64_eq (box27141_2_gram33_run96_eq)))

private def box27141_2_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_2_gram33_run96 0 0 4 6 (-31015187891978) false).map Grid.toRows)
private def box27141_2_gram33_left : Option (Grid 12) := box27141_2_gram33_leftRows.map Grid.ofRows
private theorem box27141_2_gram33_left_eq : splitChild? row27141Orientation.signs box27141_2_gram33_run96 0 0 4 6 (-31015187891978) false = box27141_2_gram33_left := by decide +kernel

private def box27141_2_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_2_gram33_run96 0 0 4 6 (-31015187891978) true).map Grid.toRows)
private def box27141_2_gram33_right : Option (Grid 12) := box27141_2_gram33_rightRows.map Grid.ofRows
private theorem box27141_2_gram33_right_eq : splitChild? row27141Orientation.signs box27141_2_gram33_run96 0 0 4 6 (-31015187891978) true = box27141_2_gram33_right := by decide +kernel

private def box27141_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_2_gram33_left.bind (run row27141Orientation.signs 32 0x438684768694867484637462863298b1863174a042507640634082a774a686949164a064706484a350a35463a2635263a65376a2a0727062a89154616341604132506340a140))).map Grid.toRows)
private def box27141_2_gram34_run0 : Option (Grid 12) := box27141_2_gram34_run0Rows.map Grid.ofRows
private theorem box27141_2_gram34_run0_eq : (box27141_2_gram33_left.bind (run row27141Orientation.signs 32 0x438684768694867484637462863298b1863174a042507640634082a774a686949164a064706484a350a35463a2635263a65376a2a0727062a89154616341604132506340a140)) = box27141_2_gram34_run0 := by decide +kernel

private def box27141_2_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_2_gram34_run0.bind (run row27141Orientation.signs 3 0x438684768694))).map Grid.toRows)
private def box27141_2_gram34_run32 : Option (Grid 12) := box27141_2_gram34_run32Rows.map Grid.ofRows
private theorem box27141_2_gram34_run32_eq : (box27141_2_gram34_run0.bind (run row27141Orientation.signs 3 0x438684768694)) = box27141_2_gram34_run32 := by decide +kernel

private theorem box27141_2_gram34_run : box27141_2_gram33_left.bind (run row27141Orientation.signs 35 0x438684768694867484637462863298b1863174a042507640634082a774a686949164a064706484a350a35463a2635263a65376a2a0727062a89154616341604132506340a140) = box27141_2_gram34_run32 :=
  run_from_eq row27141Orientation.signs 32 3 0x438684768694867484637462863298b1863174a042507640634082a774a686949164a064706484a350a35463a2635263a65376a2a0727062a89154616341604132506340a140 box27141_2_gram34_run0_eq (box27141_2_gram34_run32_eq)

def box27141_2_gram34 : Tree 12 := .close 35 0x438684768694867484637462863298b1863174a042507640634082a774a686949164a064706484a350a35463a2635263a65376a2a0727062a89154616341604132506340a140
private theorem box27141_2_gram34_checked : box27141_2_gram34.checkToFrom row27141Orientation.signs (fun _ => false) box27141_2_gram33_left = true :=
  Tree.checkToFrom_close_eq box27141_2_gram34_run (by decide +kernel)

private def box27141_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_2_gram33_right.bind (run row27141Orientation.signs 32 0x70647462706274a042a07640a28774a660a4a0647064a653a25376a2a07274627062a891534154a042a04250a9406340a28774a660a47064a25376a2a072906298b182b1a89192813250a140213082a7a28774a62165a9649164a06470645463a2635263a653a891634132506340a140))).map Grid.toRows)
private def box27141_2_gram35_run0 : Option (Grid 12) := box27141_2_gram35_run0Rows.map Grid.ofRows
private theorem box27141_2_gram35_run0_eq : (box27141_2_gram33_right.bind (run row27141Orientation.signs 32 0x70647462706274a042a07640a28774a660a4a0647064a653a25376a2a07274627062a891534154a042a04250a9406340a28774a660a47064a25376a2a072906298b182b1a89192813250a140213082a7a28774a62165a9649164a06470645463a2635263a653a891634132506340a140)) = box27141_2_gram35_run0 := by decide +kernel

private def box27141_2_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_2_gram35_run0.bind (run row27141Orientation.signs 24 0x70647462706274a042a07640a28774a660a4a0647064a653a25376a2a07274627062a891534154a042a04250a9406340))).map Grid.toRows)
private def box27141_2_gram35_run32 : Option (Grid 12) := box27141_2_gram35_run32Rows.map Grid.ofRows
private theorem box27141_2_gram35_run32_eq : (box27141_2_gram35_run0.bind (run row27141Orientation.signs 24 0x70647462706274a042a07640a28774a660a4a0647064a653a25376a2a07274627062a891534154a042a04250a9406340)) = box27141_2_gram35_run32 := by decide +kernel

private theorem box27141_2_gram35_run : box27141_2_gram33_right.bind (run row27141Orientation.signs 56 0x70647462706274a042a07640a28774a660a4a0647064a653a25376a2a07274627062a891534154a042a04250a9406340a28774a660a47064a25376a2a072906298b182b1a89192813250a140213082a7a28774a62165a9649164a06470645463a2635263a653a891634132506340a140) = box27141_2_gram35_run32 :=
  run_from_eq row27141Orientation.signs 32 24 0x70647462706274a042a07640a28774a660a4a0647064a653a25376a2a07274627062a891534154a042a04250a9406340a28774a660a47064a25376a2a072906298b182b1a89192813250a140213082a7a28774a62165a9649164a06470645463a2635263a653a891634132506340a140 box27141_2_gram35_run0_eq (box27141_2_gram35_run32_eq)

def box27141_2_gram35 : Tree 12 := .close 56 0x70647462706274a042a07640a28774a660a4a0647064a653a25376a2a07274627062a891534154a042a04250a9406340a28774a660a47064a25376a2a072906298b182b1a89192813250a140213082a7a28774a62165a9649164a06470645463a2635263a653a891634132506340a140
private theorem box27141_2_gram35_checked : box27141_2_gram35.checkToFrom row27141Orientation.signs (fun _ => false) box27141_2_gram33_right = true :=
  Tree.checkToFrom_close_eq box27141_2_gram35_run (by decide +kernel)

def box27141_2_gram33 : Tree 12 := .split 103 0xa28774a67064a25376a2a07282b1a891504154a03250a1402130a28774a670645263a25376a2a072a8913250a140a28774a670645263a25376a2a07282b1a891a1402130a28774a62165706476a2a07282b1a8913250a1402130a28774a670645263a25376a2a07282b132502130a28774a67064a25376a282b1b28182a7a28774a6b2965263a25376a282b1b29192813250213082a7b296a2765263a25376a292813250213082a72165a263526332505263a891325042a6526398b150413250b165546152615061634163406310 4 6 (-31015187891978) box27141_2_gram34 box27141_2_gram35
private theorem box27141_2_gram33_checked : box27141_2_gram33.checkToFrom row27141Orientation.signs (fun _ => false) box27141_2_gram32_left = true :=
  Tree.checkToFrom_split_eq box27141_2_gram33_run box27141_2_gram33_left_eq box27141_2_gram33_right_eq box27141_2_gram34_checked box27141_2_gram35_checked

private def box27141_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_2_gram32_right.bind (run row27141Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27141_2_gram36_run0 : Option (Grid 12) := box27141_2_gram36_run0Rows.map Grid.ofRows
private theorem box27141_2_gram36_run0_eq : (box27141_2_gram32_right.bind (run row27141Orientation.signs 1 0x6041)) = box27141_2_gram36_run0 := by decide +kernel

private theorem box27141_2_gram36_run : box27141_2_gram32_right.bind (run row27141Orientation.signs 1 0x6041) = box27141_2_gram36_run0 :=
  box27141_2_gram36_run0_eq

def box27141_2_gram36 : Tree 12 := .close 1 0x6041
private theorem box27141_2_gram36_checked : box27141_2_gram36.checkToFrom row27141Orientation.signs (fun _ => false) box27141_2_gram32_right = true :=
  Tree.checkToFrom_close_eq box27141_2_gram36_run (by decide +kernel)

def box27141_2_gram32 : Tree 12 := .split 2 0xa964a164 1 6 (181844881671515) box27141_2_gram33 box27141_2_gram36
private theorem box27141_2_gram32_checked : box27141_2_gram32.checkToFrom row27141Orientation.signs (fun _ => false) box27141_2_gram30_right = true :=
  Tree.checkToFrom_split_eq box27141_2_gram32_run box27141_2_gram32_left_eq box27141_2_gram32_right_eq box27141_2_gram33_checked box27141_2_gram36_checked

def box27141_2_gram30 : Tree 12 := .split 3 0x7062b6916041 4 6 (-46276845860070) box27141_2_gram31 box27141_2_gram32
private theorem box27141_2_gram30_checked : box27141_2_gram30.checkToFrom row27141Orientation.signs (fun _ => false) box27141_2_gram16_right = true :=
  Tree.checkToFrom_split_eq box27141_2_gram30_run box27141_2_gram30_left_eq box27141_2_gram30_right_eq box27141_2_gram31_checked box27141_2_gram32_checked

def box27141_2_gram16 : Tree 12 := .split 0 0x0 1 6 (158793572483719) box27141_2_gram17 box27141_2_gram30
private theorem box27141_2_gram16_checked : box27141_2_gram16.checkToFrom row27141Orientation.signs (fun _ => false) box27141_2_gram10_right = true :=
  Tree.checkToFrom_split_eq box27141_2_gram16_run box27141_2_gram16_left_eq box27141_2_gram16_right_eq box27141_2_gram17_checked box27141_2_gram30_checked

def box27141_2_gram10 : Tree 12 := .split 2 0x86b9b691 4 6 (-76800161796253) box27141_2_gram11 box27141_2_gram16
private theorem box27141_2_gram10_checked : box27141_2_gram10.checkToFrom row27141Orientation.signs (fun _ => false) box27141_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27141_2_gram10_run box27141_2_gram10_left_eq box27141_2_gram10_right_eq box27141_2_gram11_checked box27141_2_gram16_checked

def box27141_2_gram0 : Tree 12 := .split 9 0x86722130321054a3a04376a298b1b0412130 1 6 (112690954108126) box27141_2_gram1 box27141_2_gram10
private theorem box27141_2_gram0_checked : box27141_2_gram0.checkToFrom row27141Orientation.signs (fun _ => false) box27141_2_start = true :=
  Tree.checkToFrom_split_eq box27141_2_gram0_run box27141_2_gram0_left_eq box27141_2_gram0_right_eq box27141_2_gram1_checked box27141_2_gram10_checked

def box27141_2 : CoherenceTree 12 := .box box27141_2_gram0

theorem box27141_2_checked : box27141_2.withAngles row27141Pattern row27141Orientation.signs row27141Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27141Pattern) (s := row27141Orientation.signs) (cuts := row27141Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box27141_2_gram0)
    box27141_2_start_eq box27141_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
