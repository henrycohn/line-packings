module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10562Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10562Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10562 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10562_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10562Pattern row10562Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box10562_15_start : Option (Grid 12) := box10562_15_startRows.map Grid.ofRows
private theorem box10562_15_start_eq : (some (angleStart row10562Pattern row10562Cuts (209329421742506, 209698857649439))) = box10562_15_start := by decide +kernel

private def box10562_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_15_start.bind (run row10562Orientation.signs 6 0x60322130a38787a365823260))).map Grid.toRows)
private def box10562_15_gram0_run0 : Option (Grid 12) := box10562_15_gram0_run0Rows.map Grid.ofRows
private theorem box10562_15_gram0_run0_eq : (box10562_15_start.bind (run row10562Orientation.signs 6 0x60322130a38787a365823260)) = box10562_15_gram0_run0 := by decide +kernel

private theorem box10562_15_gram0_run : box10562_15_start.bind (run row10562Orientation.signs 6 0x60322130a38787a365823260) = box10562_15_gram0_run0 :=
  box10562_15_gram0_run0_eq

private def box10562_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_15_gram0_run0 0 0 4 7 (-117625676214498) false).map Grid.toRows)
private def box10562_15_gram0_left : Option (Grid 12) := box10562_15_gram0_leftRows.map Grid.ofRows
private theorem box10562_15_gram0_left_eq : splitChild? row10562Orientation.signs box10562_15_gram0_run0 0 0 4 7 (-117625676214498) false = box10562_15_gram0_left := by decide +kernel

private def box10562_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_15_gram0_run0 0 0 4 7 (-117625676214498) true).map Grid.toRows)
private def box10562_15_gram0_right : Option (Grid 12) := box10562_15_gram0_rightRows.map Grid.ofRows
private theorem box10562_15_gram0_right_eq : splitChild? row10562Orientation.signs box10562_15_gram0_run0 0 0 4 7 (-117625676214498) true = box10562_15_gram0_right := by decide +kernel

private def box10562_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_15_gram0_left.bind (run row10562Orientation.signs 1 0x6487))).map Grid.toRows)
private def box10562_15_gram1_run0 : Option (Grid 12) := box10562_15_gram1_run0Rows.map Grid.ofRows
private theorem box10562_15_gram1_run0_eq : (box10562_15_gram0_left.bind (run row10562Orientation.signs 1 0x6487)) = box10562_15_gram1_run0 := by decide +kernel

private theorem box10562_15_gram1_run : box10562_15_gram0_left.bind (run row10562Orientation.signs 1 0x6487) = box10562_15_gram1_run0 :=
  box10562_15_gram1_run0_eq

private def box10562_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_15_gram1_run0 0 0 3 4 (89740091990569) false).map Grid.toRows)
private def box10562_15_gram1_left : Option (Grid 12) := box10562_15_gram1_leftRows.map Grid.ofRows
private theorem box10562_15_gram1_left_eq : splitChild? row10562Orientation.signs box10562_15_gram1_run0 0 0 3 4 (89740091990569) false = box10562_15_gram1_left := by decide +kernel

private def box10562_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_15_gram1_run0 0 0 3 4 (89740091990569) true).map Grid.toRows)
private def box10562_15_gram1_right : Option (Grid 12) := box10562_15_gram1_rightRows.map Grid.ofRows
private theorem box10562_15_gram1_right_eq : splitChild? row10562Orientation.signs box10562_15_gram1_run0 0 0 3 4 (89740091990569) true = box10562_15_gram1_right := by decide +kernel

private def box10562_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_15_gram1_left.bind (run row10562Orientation.signs 6 0x438080434031438080434031))).map Grid.toRows)
private def box10562_15_gram2_run0 : Option (Grid 12) := box10562_15_gram2_run0Rows.map Grid.ofRows
private theorem box10562_15_gram2_run0_eq : (box10562_15_gram1_left.bind (run row10562Orientation.signs 6 0x438080434031438080434031)) = box10562_15_gram2_run0 := by decide +kernel

private theorem box10562_15_gram2_run : box10562_15_gram1_left.bind (run row10562Orientation.signs 6 0x438080434031438080434031) = box10562_15_gram2_run0 :=
  box10562_15_gram2_run0_eq

private def box10562_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_15_gram2_run0 0 0 4 7 (-143481193899488) false).map Grid.toRows)
private def box10562_15_gram2_left : Option (Grid 12) := box10562_15_gram2_leftRows.map Grid.ofRows
private theorem box10562_15_gram2_left_eq : splitChild? row10562Orientation.signs box10562_15_gram2_run0 0 0 4 7 (-143481193899488) false = box10562_15_gram2_left := by decide +kernel

private def box10562_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_15_gram2_run0 0 0 4 7 (-143481193899488) true).map Grid.toRows)
private def box10562_15_gram2_right : Option (Grid 12) := box10562_15_gram2_rightRows.map Grid.ofRows
private theorem box10562_15_gram2_right_eq : splitChild? row10562Orientation.signs box10562_15_gram2_run0 0 0 4 7 (-143481193899488) true = box10562_15_gram2_right := by decide +kernel

private def box10562_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_15_gram2_left.bind (run row10562Orientation.signs 1 0x7043))).map Grid.toRows)
private def box10562_15_gram3_run0 : Option (Grid 12) := box10562_15_gram3_run0Rows.map Grid.ofRows
private theorem box10562_15_gram3_run0_eq : (box10562_15_gram2_left.bind (run row10562Orientation.signs 1 0x7043)) = box10562_15_gram3_run0 := by decide +kernel

private theorem box10562_15_gram3_run : box10562_15_gram2_left.bind (run row10562Orientation.signs 1 0x7043) = box10562_15_gram3_run0 :=
  box10562_15_gram3_run0_eq

def box10562_15_gram3 : Tree 12 := .close 1 0x7043
private theorem box10562_15_gram3_checked : box10562_15_gram3.checkToFrom row10562Orientation.signs (fun _ => false) box10562_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box10562_15_gram3_run (by decide +kernel)

private def box10562_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_15_gram2_right.bind (run row10562Orientation.signs 6 0xba8585baba85a8b5ba94a974))).map Grid.toRows)
private def box10562_15_gram4_run0 : Option (Grid 12) := box10562_15_gram4_run0Rows.map Grid.ofRows
private theorem box10562_15_gram4_run0_eq : (box10562_15_gram2_right.bind (run row10562Orientation.signs 6 0xba8585baba85a8b5ba94a974)) = box10562_15_gram4_run0 := by decide +kernel

private theorem box10562_15_gram4_run : box10562_15_gram2_right.bind (run row10562Orientation.signs 6 0xba8585baba85a8b5ba94a974) = box10562_15_gram4_run0 :=
  box10562_15_gram4_run0_eq

private def box10562_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_15_gram4_run0 0 0 3 4 (73713068819261) false).map Grid.toRows)
private def box10562_15_gram4_left : Option (Grid 12) := box10562_15_gram4_leftRows.map Grid.ofRows
private theorem box10562_15_gram4_left_eq : splitChild? row10562Orientation.signs box10562_15_gram4_run0 0 0 3 4 (73713068819261) false = box10562_15_gram4_left := by decide +kernel

private def box10562_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_15_gram4_run0 0 0 3 4 (73713068819261) true).map Grid.toRows)
private def box10562_15_gram4_right : Option (Grid 12) := box10562_15_gram4_rightRows.map Grid.ofRows
private theorem box10562_15_gram4_right_eq : splitChild? row10562Orientation.signs box10562_15_gram4_run0 0 0 3 4 (73713068819261) true = box10562_15_gram4_right := by decide +kernel

private def box10562_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_15_gram4_left.bind (run row10562Orientation.signs 2 0x43104083))).map Grid.toRows)
private def box10562_15_gram5_run0 : Option (Grid 12) := box10562_15_gram5_run0Rows.map Grid.ofRows
private theorem box10562_15_gram5_run0_eq : (box10562_15_gram4_left.bind (run row10562Orientation.signs 2 0x43104083)) = box10562_15_gram5_run0 := by decide +kernel

private theorem box10562_15_gram5_run : box10562_15_gram4_left.bind (run row10562Orientation.signs 2 0x43104083) = box10562_15_gram5_run0 :=
  box10562_15_gram5_run0_eq

def box10562_15_gram5 : Tree 12 := .close 2 0x43104083
private theorem box10562_15_gram5_checked : box10562_15_gram5.checkToFrom row10562Orientation.signs (fun _ => false) box10562_15_gram4_left = true :=
  Tree.checkToFrom_close_eq box10562_15_gram5_run (by decide +kernel)

private def box10562_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_15_gram4_right.bind (run row10562Orientation.signs 10 0x90b4b0435062b08690a4b3846084a04370434031))).map Grid.toRows)
private def box10562_15_gram6_run0 : Option (Grid 12) := box10562_15_gram6_run0Rows.map Grid.ofRows
private theorem box10562_15_gram6_run0_eq : (box10562_15_gram4_right.bind (run row10562Orientation.signs 10 0x90b4b0435062b08690a4b3846084a04370434031)) = box10562_15_gram6_run0 := by decide +kernel

private theorem box10562_15_gram6_run : box10562_15_gram4_right.bind (run row10562Orientation.signs 10 0x90b4b0435062b08690a4b3846084a04370434031) = box10562_15_gram6_run0 :=
  box10562_15_gram6_run0_eq

private def box10562_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_15_gram6_run0 0 0 4 7 (-130553435056993) false).map Grid.toRows)
private def box10562_15_gram6_left : Option (Grid 12) := box10562_15_gram6_leftRows.map Grid.ofRows
private theorem box10562_15_gram6_left_eq : splitChild? row10562Orientation.signs box10562_15_gram6_run0 0 0 4 7 (-130553435056993) false = box10562_15_gram6_left := by decide +kernel

private def box10562_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_15_gram6_run0 0 0 4 7 (-130553435056993) true).map Grid.toRows)
private def box10562_15_gram6_right : Option (Grid 12) := box10562_15_gram6_rightRows.map Grid.ofRows
private theorem box10562_15_gram6_right_eq : splitChild? row10562Orientation.signs box10562_15_gram6_run0 0 0 4 7 (-130553435056993) true = box10562_15_gram6_right := by decide +kernel

private def box10562_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_15_gram6_left.bind (run row10562Orientation.signs 1 0x7043))).map Grid.toRows)
private def box10562_15_gram7_run0 : Option (Grid 12) := box10562_15_gram7_run0Rows.map Grid.ofRows
private theorem box10562_15_gram7_run0_eq : (box10562_15_gram6_left.bind (run row10562Orientation.signs 1 0x7043)) = box10562_15_gram7_run0 := by decide +kernel

private theorem box10562_15_gram7_run : box10562_15_gram6_left.bind (run row10562Orientation.signs 1 0x7043) = box10562_15_gram7_run0 :=
  box10562_15_gram7_run0_eq

def box10562_15_gram7 : Tree 12 := .close 1 0x7043
private theorem box10562_15_gram7_checked : box10562_15_gram7.checkToFrom row10562Orientation.signs (fun _ => false) box10562_15_gram6_left = true :=
  Tree.checkToFrom_close_eq box10562_15_gram7_run (by decide +kernel)

private def box10562_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_15_gram6_right.bind (run row10562Orientation.signs 21 0x60a9a6b860a8a09898a6a0b5ba8598a490a4a694508285ba64a9a6b8a097a8b590a4ba94a694a9749874))).map Grid.toRows)
private def box10562_15_gram8_run0 : Option (Grid 12) := box10562_15_gram8_run0Rows.map Grid.ofRows
private theorem box10562_15_gram8_run0_eq : (box10562_15_gram6_right.bind (run row10562Orientation.signs 21 0x60a9a6b860a8a09898a6a0b5ba8598a490a4a694508285ba64a9a6b8a097a8b590a4ba94a694a9749874)) = box10562_15_gram8_run0 := by decide +kernel

private theorem box10562_15_gram8_run : box10562_15_gram6_right.bind (run row10562Orientation.signs 21 0x60a9a6b860a8a09898a6a0b5ba8598a490a4a694508285ba64a9a6b8a097a8b590a4ba94a694a9749874) = box10562_15_gram8_run0 :=
  box10562_15_gram8_run0_eq

def box10562_15_gram8 : Tree 12 := .close 21 0x60a9a6b860a8a09898a6a0b5ba8598a490a4a694508285ba64a9a6b8a097a8b590a4ba94a694a9749874
private theorem box10562_15_gram8_checked : box10562_15_gram8.checkToFrom row10562Orientation.signs (fun _ => false) box10562_15_gram6_right = true :=
  Tree.checkToFrom_close_eq box10562_15_gram8_run (by decide +kernel)

def box10562_15_gram6 : Tree 12 := .split 10 0x90b4b0435062b08690a4b3846084a04370434031 4 7 (-130553435056993) box10562_15_gram7 box10562_15_gram8
private theorem box10562_15_gram6_checked : box10562_15_gram6.checkToFrom row10562Orientation.signs (fun _ => false) box10562_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box10562_15_gram6_run box10562_15_gram6_left_eq box10562_15_gram6_right_eq box10562_15_gram7_checked box10562_15_gram8_checked

def box10562_15_gram4 : Tree 12 := .split 6 0xba8585baba85a8b5ba94a974 3 4 (73713068819261) box10562_15_gram5 box10562_15_gram6
private theorem box10562_15_gram4_checked : box10562_15_gram4.checkToFrom row10562Orientation.signs (fun _ => false) box10562_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box10562_15_gram4_run box10562_15_gram4_left_eq box10562_15_gram4_right_eq box10562_15_gram5_checked box10562_15_gram6_checked

def box10562_15_gram2 : Tree 12 := .split 6 0x438080434031438080434031 4 7 (-143481193899488) box10562_15_gram3 box10562_15_gram4
private theorem box10562_15_gram2_checked : box10562_15_gram2.checkToFrom row10562Orientation.signs (fun _ => false) box10562_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box10562_15_gram2_run box10562_15_gram2_left_eq box10562_15_gram2_right_eq box10562_15_gram3_checked box10562_15_gram4_checked

private def box10562_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_15_gram1_right.bind (run row10562Orientation.signs 1 0x7043))).map Grid.toRows)
private def box10562_15_gram9_run0 : Option (Grid 12) := box10562_15_gram9_run0Rows.map Grid.ofRows
private theorem box10562_15_gram9_run0_eq : (box10562_15_gram1_right.bind (run row10562Orientation.signs 1 0x7043)) = box10562_15_gram9_run0 := by decide +kernel

private theorem box10562_15_gram9_run : box10562_15_gram1_right.bind (run row10562Orientation.signs 1 0x7043) = box10562_15_gram9_run0 :=
  box10562_15_gram9_run0_eq

def box10562_15_gram9 : Tree 12 := .close 1 0x7043
private theorem box10562_15_gram9_checked : box10562_15_gram9.checkToFrom row10562Orientation.signs (fun _ => false) box10562_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box10562_15_gram9_run (by decide +kernel)

def box10562_15_gram1 : Tree 12 := .split 1 0x6487 3 4 (89740091990569) box10562_15_gram2 box10562_15_gram9
private theorem box10562_15_gram1_checked : box10562_15_gram1.checkToFrom row10562Orientation.signs (fun _ => false) box10562_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box10562_15_gram1_run box10562_15_gram1_left_eq box10562_15_gram1_right_eq box10562_15_gram2_checked box10562_15_gram9_checked

private def box10562_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_15_gram0_right.bind (run row10562Orientation.signs 27 0x65b885b6403143804310403143804031431040314380431065b885b6403143804310403143804310403143804310b7a8ba94a9744031))).map Grid.toRows)
private def box10562_15_gram10_run0 : Option (Grid 12) := box10562_15_gram10_run0Rows.map Grid.ofRows
private theorem box10562_15_gram10_run0_eq : (box10562_15_gram0_right.bind (run row10562Orientation.signs 27 0x65b885b6403143804310403143804031431040314380431065b885b6403143804310403143804310403143804310b7a8ba94a9744031)) = box10562_15_gram10_run0 := by decide +kernel

private theorem box10562_15_gram10_run : box10562_15_gram0_right.bind (run row10562Orientation.signs 27 0x65b885b6403143804310403143804031431040314380431065b885b6403143804310403143804310403143804310b7a8ba94a9744031) = box10562_15_gram10_run0 :=
  box10562_15_gram10_run0_eq

private def box10562_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_15_gram10_run0 0 0 3 4 (101006904872563) false).map Grid.toRows)
private def box10562_15_gram10_left : Option (Grid 12) := box10562_15_gram10_leftRows.map Grid.ofRows
private theorem box10562_15_gram10_left_eq : splitChild? row10562Orientation.signs box10562_15_gram10_run0 0 0 3 4 (101006904872563) false = box10562_15_gram10_left := by decide +kernel

private def box10562_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_15_gram10_run0 0 0 3 4 (101006904872563) true).map Grid.toRows)
private def box10562_15_gram10_right : Option (Grid 12) := box10562_15_gram10_rightRows.map Grid.ofRows
private theorem box10562_15_gram10_right_eq : splitChild? row10562Orientation.signs box10562_15_gram10_run0 0 0 3 4 (101006904872563) true = box10562_15_gram10_right := by decide +kernel

private def box10562_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_15_gram10_left.bind (run row10562Orientation.signs 6 0x85b6ba8565b885b665b885b6))).map Grid.toRows)
private def box10562_15_gram11_run0 : Option (Grid 12) := box10562_15_gram11_run0Rows.map Grid.ofRows
private theorem box10562_15_gram11_run0_eq : (box10562_15_gram10_left.bind (run row10562Orientation.signs 6 0x85b6ba8565b885b665b885b6)) = box10562_15_gram11_run0 := by decide +kernel

private theorem box10562_15_gram11_run : box10562_15_gram10_left.bind (run row10562Orientation.signs 6 0x85b6ba8565b885b665b885b6) = box10562_15_gram11_run0 :=
  box10562_15_gram11_run0_eq

private def box10562_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_15_gram11_run0 0 0 4 7 (-73751024084050) false).map Grid.toRows)
private def box10562_15_gram11_left : Option (Grid 12) := box10562_15_gram11_leftRows.map Grid.ofRows
private theorem box10562_15_gram11_left_eq : splitChild? row10562Orientation.signs box10562_15_gram11_run0 0 0 4 7 (-73751024084050) false = box10562_15_gram11_left := by decide +kernel

private def box10562_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_15_gram11_run0 0 0 4 7 (-73751024084050) true).map Grid.toRows)
private def box10562_15_gram11_right : Option (Grid 12) := box10562_15_gram11_rightRows.map Grid.ofRows
private theorem box10562_15_gram11_right_eq : splitChild? row10562Orientation.signs box10562_15_gram11_run0 0 0 4 7 (-73751024084050) true = box10562_15_gram11_right := by decide +kernel

private theorem box10562_15_gram12_run : box10562_15_gram11_left.bind (run row10562Orientation.signs 0 0x0) = box10562_15_gram11_left :=
  run_from_zero row10562Orientation.signs 0 box10562_15_gram11_left

private def box10562_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_15_gram11_left 0 0 3 4 (77154861407511) false).map Grid.toRows)
private def box10562_15_gram12_left : Option (Grid 12) := box10562_15_gram12_leftRows.map Grid.ofRows
private theorem box10562_15_gram12_left_eq : splitChild? row10562Orientation.signs box10562_15_gram11_left 0 0 3 4 (77154861407511) false = box10562_15_gram12_left := by decide +kernel

private def box10562_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_15_gram11_left 0 0 3 4 (77154861407511) true).map Grid.toRows)
private def box10562_15_gram12_right : Option (Grid 12) := box10562_15_gram12_rightRows.map Grid.ofRows
private theorem box10562_15_gram12_right_eq : splitChild? row10562Orientation.signs box10562_15_gram11_left 0 0 3 4 (77154861407511) true = box10562_15_gram12_right := by decide +kernel

private def box10562_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_15_gram12_left.bind (run row10562Orientation.signs 29 0x82414231438042802180213042103210218380313280324021304210814380434380326042508043508250626032438032606084648340838043))).map Grid.toRows)
private def box10562_15_gram13_run0 : Option (Grid 12) := box10562_15_gram13_run0Rows.map Grid.ofRows
private theorem box10562_15_gram13_run0_eq : (box10562_15_gram12_left.bind (run row10562Orientation.signs 29 0x82414231438042802180213042103210218380313280324021304210814380434380326042508043508250626032438032606084648340838043)) = box10562_15_gram13_run0 := by decide +kernel

private theorem box10562_15_gram13_run : box10562_15_gram12_left.bind (run row10562Orientation.signs 29 0x82414231438042802180213042103210218380313280324021304210814380434380326042508043508250626032438032606084648340838043) = box10562_15_gram13_run0 :=
  box10562_15_gram13_run0_eq

def box10562_15_gram13 : Tree 12 := .close 29 0x82414231438042802180213042103210218380313280324021304210814380434380326042508043508250626032438032606084648340838043
private theorem box10562_15_gram13_checked : box10562_15_gram13.checkToFrom row10562Orientation.signs (fun _ => false) box10562_15_gram12_left = true :=
  Tree.checkToFrom_close_eq box10562_15_gram13_run (by decide +kernel)

private theorem box10562_15_gram14_run : box10562_15_gram12_right.bind (run row10562Orientation.signs 0 0x0) = box10562_15_gram12_right :=
  run_from_zero row10562Orientation.signs 0 box10562_15_gram12_right

private def box10562_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_15_gram12_right 0 0 4 7 (-95688350149274) false).map Grid.toRows)
private def box10562_15_gram14_left : Option (Grid 12) := box10562_15_gram14_leftRows.map Grid.ofRows
private theorem box10562_15_gram14_left_eq : splitChild? row10562Orientation.signs box10562_15_gram12_right 0 0 4 7 (-95688350149274) false = box10562_15_gram14_left := by decide +kernel

private def box10562_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_15_gram12_right 0 0 4 7 (-95688350149274) true).map Grid.toRows)
private def box10562_15_gram14_right : Option (Grid 12) := box10562_15_gram14_rightRows.map Grid.ofRows
private theorem box10562_15_gram14_right_eq : splitChild? row10562Orientation.signs box10562_15_gram12_right 0 0 4 7 (-95688350149274) true = box10562_15_gram14_right := by decide +kernel

private theorem box10562_15_gram15_run : box10562_15_gram14_left.bind (run row10562Orientation.signs 0 0x0) = box10562_15_gram14_left :=
  run_from_zero row10562Orientation.signs 0 box10562_15_gram14_left

private def box10562_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_15_gram14_left 0 0 3 4 (89080883140037) false).map Grid.toRows)
private def box10562_15_gram15_left : Option (Grid 12) := box10562_15_gram15_leftRows.map Grid.ofRows
private theorem box10562_15_gram15_left_eq : splitChild? row10562Orientation.signs box10562_15_gram14_left 0 0 3 4 (89080883140037) false = box10562_15_gram15_left := by decide +kernel

private def box10562_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_15_gram14_left 0 0 3 4 (89080883140037) true).map Grid.toRows)
private def box10562_15_gram15_right : Option (Grid 12) := box10562_15_gram15_rightRows.map Grid.ofRows
private theorem box10562_15_gram15_right_eq : splitChild? row10562Orientation.signs box10562_15_gram14_left 0 0 3 4 (89080883140037) true = box10562_15_gram15_right := by decide +kernel

private def box10562_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_15_gram15_left.bind (run row10562Orientation.signs 9 0x4210213050623260b0866084648380434031))).map Grid.toRows)
private def box10562_15_gram16_run0 : Option (Grid 12) := box10562_15_gram16_run0Rows.map Grid.ofRows
private theorem box10562_15_gram16_run0_eq : (box10562_15_gram15_left.bind (run row10562Orientation.signs 9 0x4210213050623260b0866084648380434031)) = box10562_15_gram16_run0 := by decide +kernel

private theorem box10562_15_gram16_run : box10562_15_gram15_left.bind (run row10562Orientation.signs 9 0x4210213050623260b0866084648380434031) = box10562_15_gram16_run0 :=
  box10562_15_gram16_run0_eq

private def box10562_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_15_gram16_run0 0 0 4 7 (-106657013181886) false).map Grid.toRows)
private def box10562_15_gram16_left : Option (Grid 12) := box10562_15_gram16_leftRows.map Grid.ofRows
private theorem box10562_15_gram16_left_eq : splitChild? row10562Orientation.signs box10562_15_gram16_run0 0 0 4 7 (-106657013181886) false = box10562_15_gram16_left := by decide +kernel

private def box10562_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_15_gram16_run0 0 0 4 7 (-106657013181886) true).map Grid.toRows)
private def box10562_15_gram16_right : Option (Grid 12) := box10562_15_gram16_rightRows.map Grid.ofRows
private theorem box10562_15_gram16_right_eq : splitChild? row10562Orientation.signs box10562_15_gram16_run0 0 0 4 7 (-106657013181886) true = box10562_15_gram16_right := by decide +kernel

private def box10562_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_15_gram16_left.bind (run row10562Orientation.signs 18 0x312021433241423142804250213050825480324085baba85508285ba42a8a8b5ba94a974))).map Grid.toRows)
private def box10562_15_gram17_run0 : Option (Grid 12) := box10562_15_gram17_run0Rows.map Grid.ofRows
private theorem box10562_15_gram17_run0_eq : (box10562_15_gram16_left.bind (run row10562Orientation.signs 18 0x312021433241423142804250213050825480324085baba85508285ba42a8a8b5ba94a974)) = box10562_15_gram17_run0 := by decide +kernel

private theorem box10562_15_gram17_run : box10562_15_gram16_left.bind (run row10562Orientation.signs 18 0x312021433241423142804250213050825480324085baba85508285ba42a8a8b5ba94a974) = box10562_15_gram17_run0 :=
  box10562_15_gram17_run0_eq

def box10562_15_gram17 : Tree 12 := .close 18 0x312021433241423142804250213050825480324085baba85508285ba42a8a8b5ba94a974
private theorem box10562_15_gram17_checked : box10562_15_gram17.checkToFrom row10562Orientation.signs (fun _ => false) box10562_15_gram16_left = true :=
  Tree.checkToFrom_close_eq box10562_15_gram17_run (by decide +kernel)

private def box10562_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_15_gram16_right.bind (run row10562Orientation.signs 7 0x85baba8585baa197a8b5ba94a974))).map Grid.toRows)
private def box10562_15_gram18_run0 : Option (Grid 12) := box10562_15_gram18_run0Rows.map Grid.ofRows
private theorem box10562_15_gram18_run0_eq : (box10562_15_gram16_right.bind (run row10562Orientation.signs 7 0x85baba8585baa197a8b5ba94a974)) = box10562_15_gram18_run0 := by decide +kernel

private theorem box10562_15_gram18_run : box10562_15_gram16_right.bind (run row10562Orientation.signs 7 0x85baba8585baa197a8b5ba94a974) = box10562_15_gram18_run0 :=
  box10562_15_gram18_run0_eq

private def box10562_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_15_gram18_run0 0 0 3 4 (83117872273774) false).map Grid.toRows)
private def box10562_15_gram18_left : Option (Grid 12) := box10562_15_gram18_leftRows.map Grid.ofRows
private theorem box10562_15_gram18_left_eq : splitChild? row10562Orientation.signs box10562_15_gram18_run0 0 0 3 4 (83117872273774) false = box10562_15_gram18_left := by decide +kernel

private def box10562_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_15_gram18_run0 0 0 3 4 (83117872273774) true).map Grid.toRows)
private def box10562_15_gram18_right : Option (Grid 12) := box10562_15_gram18_rightRows.map Grid.ofRows
private theorem box10562_15_gram18_right_eq : splitChild? row10562Orientation.signs box10562_15_gram18_run0 0 0 3 4 (83117872273774) true = box10562_15_gram18_right := by decide +kernel

private def box10562_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_15_gram18_left.bind (run row10562Orientation.signs 24 0xb087b786b0a5a074b7838743b043a04370435082506276918741a041703191a4b38461846084a1746483814371434031))).map Grid.toRows)
private def box10562_15_gram19_run0 : Option (Grid 12) := box10562_15_gram19_run0Rows.map Grid.ofRows
private theorem box10562_15_gram19_run0_eq : (box10562_15_gram18_left.bind (run row10562Orientation.signs 24 0xb087b786b0a5a074b7838743b043a04370435082506276918741a041703191a4b38461846084a1746483814371434031)) = box10562_15_gram19_run0 := by decide +kernel

private theorem box10562_15_gram19_run : box10562_15_gram18_left.bind (run row10562Orientation.signs 24 0xb087b786b0a5a074b7838743b043a04370435082506276918741a041703191a4b38461846084a1746483814371434031) = box10562_15_gram19_run0 :=
  box10562_15_gram19_run0_eq

def box10562_15_gram19 : Tree 12 := .close 24 0xb087b786b0a5a074b7838743b043a04370435082506276918741a041703191a4b38461846084a1746483814371434031
private theorem box10562_15_gram19_checked : box10562_15_gram19.checkToFrom row10562Orientation.signs (fun _ => false) box10562_15_gram18_left = true :=
  Tree.checkToFrom_close_eq box10562_15_gram19_run (by decide +kernel)

private def box10562_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_15_gram18_right.bind (run row10562Orientation.signs 16 0x4231428021303210428321833280324042505082506260846483814380434031))).map Grid.toRows)
private def box10562_15_gram20_run0 : Option (Grid 12) := box10562_15_gram20_run0Rows.map Grid.ofRows
private theorem box10562_15_gram20_run0_eq : (box10562_15_gram18_right.bind (run row10562Orientation.signs 16 0x4231428021303210428321833280324042505082506260846483814380434031)) = box10562_15_gram20_run0 := by decide +kernel

private theorem box10562_15_gram20_run : box10562_15_gram18_right.bind (run row10562Orientation.signs 16 0x4231428021303210428321833280324042505082506260846483814380434031) = box10562_15_gram20_run0 :=
  box10562_15_gram20_run0_eq

def box10562_15_gram20 : Tree 12 := .close 16 0x4231428021303210428321833280324042505082506260846483814380434031
private theorem box10562_15_gram20_checked : box10562_15_gram20.checkToFrom row10562Orientation.signs (fun _ => false) box10562_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box10562_15_gram20_run (by decide +kernel)

def box10562_15_gram18 : Tree 12 := .split 7 0x85baba8585baa197a8b5ba94a974 3 4 (83117872273774) box10562_15_gram19 box10562_15_gram20
private theorem box10562_15_gram18_checked : box10562_15_gram18.checkToFrom row10562Orientation.signs (fun _ => false) box10562_15_gram16_right = true :=
  Tree.checkToFrom_split_eq box10562_15_gram18_run box10562_15_gram18_left_eq box10562_15_gram18_right_eq box10562_15_gram19_checked box10562_15_gram20_checked

def box10562_15_gram16 : Tree 12 := .split 9 0x4210213050623260b0866084648380434031 4 7 (-106657013181886) box10562_15_gram17 box10562_15_gram18
private theorem box10562_15_gram16_checked : box10562_15_gram16.checkToFrom row10562Orientation.signs (fun _ => false) box10562_15_gram15_left = true :=
  Tree.checkToFrom_split_eq box10562_15_gram16_run box10562_15_gram16_left_eq box10562_15_gram16_right_eq box10562_15_gram17_checked box10562_15_gram18_checked

private def box10562_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_15_gram15_right.bind (run row10562Orientation.signs 23 0x4231324021304231324021304231324042312130324042312130324042312130324042a34210a374814380434031))).map Grid.toRows)
private def box10562_15_gram21_run0 : Option (Grid 12) := box10562_15_gram21_run0Rows.map Grid.ofRows
private theorem box10562_15_gram21_run0_eq : (box10562_15_gram15_right.bind (run row10562Orientation.signs 23 0x4231324021304231324021304231324042312130324042312130324042312130324042a34210a374814380434031)) = box10562_15_gram21_run0 := by decide +kernel

private theorem box10562_15_gram21_run : box10562_15_gram15_right.bind (run row10562Orientation.signs 23 0x4231324021304231324021304231324042312130324042312130324042312130324042a34210a374814380434031) = box10562_15_gram21_run0 :=
  box10562_15_gram21_run0_eq

private def box10562_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_15_gram21_run0 0 0 4 7 (-106657013181886) false).map Grid.toRows)
private def box10562_15_gram21_left : Option (Grid 12) := box10562_15_gram21_leftRows.map Grid.ofRows
private theorem box10562_15_gram21_left_eq : splitChild? row10562Orientation.signs box10562_15_gram21_run0 0 0 4 7 (-106657013181886) false = box10562_15_gram21_left := by decide +kernel

private def box10562_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_15_gram21_run0 0 0 4 7 (-106657013181886) true).map Grid.toRows)
private def box10562_15_gram21_right : Option (Grid 12) := box10562_15_gram21_rightRows.map Grid.ofRows
private theorem box10562_15_gram21_right_eq : splitChild? row10562Orientation.signs box10562_15_gram21_run0 0 0 4 7 (-106657013181886) true = box10562_15_gram21_right := by decide +kernel

private def box10562_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_15_gram21_left.bind (run row10562Orientation.signs 14 0x4321428021304210321021877280723072a8a8b5ba94a97487437043))).map Grid.toRows)
private def box10562_15_gram22_run0 : Option (Grid 12) := box10562_15_gram22_run0Rows.map Grid.ofRows
private theorem box10562_15_gram22_run0_eq : (box10562_15_gram21_left.bind (run row10562Orientation.signs 14 0x4321428021304210321021877280723072a8a8b5ba94a97487437043)) = box10562_15_gram22_run0 := by decide +kernel

private theorem box10562_15_gram22_run : box10562_15_gram21_left.bind (run row10562Orientation.signs 14 0x4321428021304210321021877280723072a8a8b5ba94a97487437043) = box10562_15_gram22_run0 :=
  box10562_15_gram22_run0_eq

def box10562_15_gram22 : Tree 12 := .close 14 0x4321428021304210321021877280723072a8a8b5ba94a97487437043
private theorem box10562_15_gram22_checked : box10562_15_gram22.checkToFrom row10562Orientation.signs (fun _ => false) box10562_15_gram21_left = true :=
  Tree.checkToFrom_close_eq box10562_15_gram22_run (by decide +kernel)

private def box10562_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_15_gram21_right.bind (run row10562Orientation.signs 26 0x84323241823142808240213042103210218342312130321021832130321021833240213042a3423132402130a374423132402130))).map Grid.toRows)
private def box10562_15_gram23_run0 : Option (Grid 12) := box10562_15_gram23_run0Rows.map Grid.ofRows
private theorem box10562_15_gram23_run0_eq : (box10562_15_gram21_right.bind (run row10562Orientation.signs 26 0x84323241823142808240213042103210218342312130321021832130321021833240213042a3423132402130a374423132402130)) = box10562_15_gram23_run0 := by decide +kernel

private theorem box10562_15_gram23_run : box10562_15_gram21_right.bind (run row10562Orientation.signs 26 0x84323241823142808240213042103210218342312130321021832130321021833240213042a3423132402130a374423132402130) = box10562_15_gram23_run0 :=
  box10562_15_gram23_run0_eq

def box10562_15_gram23 : Tree 12 := .close 26 0x84323241823142808240213042103210218342312130321021832130321021833240213042a3423132402130a374423132402130
private theorem box10562_15_gram23_checked : box10562_15_gram23.checkToFrom row10562Orientation.signs (fun _ => false) box10562_15_gram21_right = true :=
  Tree.checkToFrom_close_eq box10562_15_gram23_run (by decide +kernel)

def box10562_15_gram21 : Tree 12 := .split 23 0x4231324021304231324021304231324042312130324042312130324042312130324042a34210a374814380434031 4 7 (-106657013181886) box10562_15_gram22 box10562_15_gram23
private theorem box10562_15_gram21_checked : box10562_15_gram21.checkToFrom row10562Orientation.signs (fun _ => false) box10562_15_gram15_right = true :=
  Tree.checkToFrom_split_eq box10562_15_gram21_run box10562_15_gram21_left_eq box10562_15_gram21_right_eq box10562_15_gram22_checked box10562_15_gram23_checked

def box10562_15_gram15 : Tree 12 := .split 0 0x0 3 4 (89080883140037) box10562_15_gram16 box10562_15_gram21
private theorem box10562_15_gram15_checked : box10562_15_gram15.checkToFrom row10562Orientation.signs (fun _ => false) box10562_15_gram14_left = true :=
  Tree.checkToFrom_split_eq box10562_15_gram15_run box10562_15_gram15_left_eq box10562_15_gram15_right_eq box10562_15_gram16_checked box10562_15_gram21_checked

private def box10562_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_15_gram14_right.bind (run row10562Orientation.signs 1 0xa974))).map Grid.toRows)
private def box10562_15_gram24_run0 : Option (Grid 12) := box10562_15_gram24_run0Rows.map Grid.ofRows
private theorem box10562_15_gram24_run0_eq : (box10562_15_gram14_right.bind (run row10562Orientation.signs 1 0xa974)) = box10562_15_gram24_run0 := by decide +kernel

private theorem box10562_15_gram24_run : box10562_15_gram14_right.bind (run row10562Orientation.signs 1 0xa974) = box10562_15_gram24_run0 :=
  box10562_15_gram24_run0_eq

private def box10562_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_15_gram24_run0 0 0 3 4 (89080883140037) false).map Grid.toRows)
private def box10562_15_gram24_left : Option (Grid 12) := box10562_15_gram24_leftRows.map Grid.ofRows
private theorem box10562_15_gram24_left_eq : splitChild? row10562Orientation.signs box10562_15_gram24_run0 0 0 3 4 (89080883140037) false = box10562_15_gram24_left := by decide +kernel

private def box10562_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_15_gram24_run0 0 0 3 4 (89080883140037) true).map Grid.toRows)
private def box10562_15_gram24_right : Option (Grid 12) := box10562_15_gram24_rightRows.map Grid.ofRows
private theorem box10562_15_gram24_right_eq : splitChild? row10562Orientation.signs box10562_15_gram24_run0 0 0 3 4 (89080883140037) true = box10562_15_gram24_right := by decide +kernel

private def box10562_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_15_gram24_left.bind (run row10562Orientation.signs 24 0x312021b992b832b892a8b19882b5b2a59874b1838743a280a8408740b3849174a074a07381437143a043804370434031))).map Grid.toRows)
private def box10562_15_gram25_run0 : Option (Grid 12) := box10562_15_gram25_run0Rows.map Grid.ofRows
private theorem box10562_15_gram25_run0_eq : (box10562_15_gram24_left.bind (run row10562Orientation.signs 24 0x312021b992b832b892a8b19882b5b2a59874b1838743a280a8408740b3849174a074a07381437143a043804370434031)) = box10562_15_gram25_run0 := by decide +kernel

private theorem box10562_15_gram25_run : box10562_15_gram24_left.bind (run row10562Orientation.signs 24 0x312021b992b832b892a8b19882b5b2a59874b1838743a280a8408740b3849174a074a07381437143a043804370434031) = box10562_15_gram25_run0 :=
  box10562_15_gram25_run0_eq

def box10562_15_gram25 : Tree 12 := .close 24 0x312021b992b832b892a8b19882b5b2a59874b1838743a280a8408740b3849174a074a07381437143a043804370434031
private theorem box10562_15_gram25_checked : box10562_15_gram25.checkToFrom row10562Orientation.signs (fun _ => false) box10562_15_gram24_left = true :=
  Tree.checkToFrom_close_eq box10562_15_gram25_run (by decide +kernel)

private def box10562_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_15_gram24_right.bind (run row10562Orientation.signs 5 0x42108143a04380434031))).map Grid.toRows)
private def box10562_15_gram26_run0 : Option (Grid 12) := box10562_15_gram26_run0Rows.map Grid.ofRows
private theorem box10562_15_gram26_run0_eq : (box10562_15_gram24_right.bind (run row10562Orientation.signs 5 0x42108143a04380434031)) = box10562_15_gram26_run0 := by decide +kernel

private theorem box10562_15_gram26_run : box10562_15_gram24_right.bind (run row10562Orientation.signs 5 0x42108143a04380434031) = box10562_15_gram26_run0 :=
  box10562_15_gram26_run0_eq

private def box10562_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_15_gram26_run0 0 0 4 7 (-84719687116662) false).map Grid.toRows)
private def box10562_15_gram26_left : Option (Grid 12) := box10562_15_gram26_leftRows.map Grid.ofRows
private theorem box10562_15_gram26_left_eq : splitChild? row10562Orientation.signs box10562_15_gram26_run0 0 0 4 7 (-84719687116662) false = box10562_15_gram26_left := by decide +kernel

private def box10562_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_15_gram26_run0 0 0 4 7 (-84719687116662) true).map Grid.toRows)
private def box10562_15_gram26_right : Option (Grid 12) := box10562_15_gram26_rightRows.map Grid.ofRows
private theorem box10562_15_gram26_right_eq : splitChild? row10562Orientation.signs box10562_15_gram26_run0 0 0 4 7 (-84719687116662) true = box10562_15_gram26_right := by decide +kernel

private def box10562_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_15_gram26_left.bind (run row10562Orientation.signs 27 0x4321428082402130421032102183423132402130423142a0a280a8403240213042a3a341a04142313240a17442a3a197a974a3749174))).map Grid.toRows)
private def box10562_15_gram27_run0 : Option (Grid 12) := box10562_15_gram27_run0Rows.map Grid.ofRows
private theorem box10562_15_gram27_run0_eq : (box10562_15_gram26_left.bind (run row10562Orientation.signs 27 0x4321428082402130421032102183423132402130423142a0a280a8403240213042a3a341a04142313240a17442a3a197a974a3749174)) = box10562_15_gram27_run0 := by decide +kernel

private theorem box10562_15_gram27_run : box10562_15_gram26_left.bind (run row10562Orientation.signs 27 0x4321428082402130421032102183423132402130423142a0a280a8403240213042a3a341a04142313240a17442a3a197a974a3749174) = box10562_15_gram27_run0 :=
  box10562_15_gram27_run0_eq

def box10562_15_gram27 : Tree 12 := .close 27 0x4321428082402130421032102183423132402130423142a0a280a8403240213042a3a341a04142313240a17442a3a197a974a3749174
private theorem box10562_15_gram27_checked : box10562_15_gram27.checkToFrom row10562Orientation.signs (fun _ => false) box10562_15_gram26_left = true :=
  Tree.checkToFrom_close_eq box10562_15_gram27_run (by decide +kernel)

private def box10562_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_15_gram26_right.bind (run row10562Orientation.signs 13 0x72b872a8728682b5b2a58743a280a8408740b794a074a0737043))).map Grid.toRows)
private def box10562_15_gram28_run0 : Option (Grid 12) := box10562_15_gram28_run0Rows.map Grid.ofRows
private theorem box10562_15_gram28_run0_eq : (box10562_15_gram26_right.bind (run row10562Orientation.signs 13 0x72b872a8728682b5b2a58743a280a8408740b794a074a0737043)) = box10562_15_gram28_run0 := by decide +kernel

private theorem box10562_15_gram28_run : box10562_15_gram26_right.bind (run row10562Orientation.signs 13 0x72b872a8728682b5b2a58743a280a8408740b794a074a0737043) = box10562_15_gram28_run0 :=
  box10562_15_gram28_run0_eq

def box10562_15_gram28 : Tree 12 := .close 13 0x72b872a8728682b5b2a58743a280a8408740b794a074a0737043
private theorem box10562_15_gram28_checked : box10562_15_gram28.checkToFrom row10562Orientation.signs (fun _ => false) box10562_15_gram26_right = true :=
  Tree.checkToFrom_close_eq box10562_15_gram28_run (by decide +kernel)

def box10562_15_gram26 : Tree 12 := .split 5 0x42108143a04380434031 4 7 (-84719687116662) box10562_15_gram27 box10562_15_gram28
private theorem box10562_15_gram26_checked : box10562_15_gram26.checkToFrom row10562Orientation.signs (fun _ => false) box10562_15_gram24_right = true :=
  Tree.checkToFrom_split_eq box10562_15_gram26_run box10562_15_gram26_left_eq box10562_15_gram26_right_eq box10562_15_gram27_checked box10562_15_gram28_checked

def box10562_15_gram24 : Tree 12 := .split 1 0xa974 3 4 (89080883140037) box10562_15_gram25 box10562_15_gram26
private theorem box10562_15_gram24_checked : box10562_15_gram24.checkToFrom row10562Orientation.signs (fun _ => false) box10562_15_gram14_right = true :=
  Tree.checkToFrom_split_eq box10562_15_gram24_run box10562_15_gram24_left_eq box10562_15_gram24_right_eq box10562_15_gram25_checked box10562_15_gram26_checked

def box10562_15_gram14 : Tree 12 := .split 0 0x0 4 7 (-95688350149274) box10562_15_gram15 box10562_15_gram24
private theorem box10562_15_gram14_checked : box10562_15_gram14.checkToFrom row10562Orientation.signs (fun _ => false) box10562_15_gram12_right = true :=
  Tree.checkToFrom_split_eq box10562_15_gram14_run box10562_15_gram14_left_eq box10562_15_gram14_right_eq box10562_15_gram15_checked box10562_15_gram24_checked

def box10562_15_gram12 : Tree 12 := .split 0 0x0 3 4 (77154861407511) box10562_15_gram13 box10562_15_gram14
private theorem box10562_15_gram12_checked : box10562_15_gram12.checkToFrom row10562Orientation.signs (fun _ => false) box10562_15_gram11_left = true :=
  Tree.checkToFrom_split_eq box10562_15_gram12_run box10562_15_gram12_left_eq box10562_15_gram12_right_eq box10562_15_gram13_checked box10562_15_gram14_checked

private def box10562_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_15_gram11_right.bind (run row10562Orientation.signs 5 0xa97474a9a97474a9a974))).map Grid.toRows)
private def box10562_15_gram29_run0 : Option (Grid 12) := box10562_15_gram29_run0Rows.map Grid.ofRows
private theorem box10562_15_gram29_run0_eq : (box10562_15_gram11_right.bind (run row10562Orientation.signs 5 0xa97474a9a97474a9a974)) = box10562_15_gram29_run0 := by decide +kernel

private theorem box10562_15_gram29_run : box10562_15_gram11_right.bind (run row10562Orientation.signs 5 0xa97474a9a97474a9a974) = box10562_15_gram29_run0 :=
  box10562_15_gram29_run0_eq

def box10562_15_gram29 : Tree 12 := .close 5 0xa97474a9a97474a9a974
private theorem box10562_15_gram29_checked : box10562_15_gram29.checkToFrom row10562Orientation.signs (fun _ => false) box10562_15_gram11_right = true :=
  Tree.checkToFrom_close_eq box10562_15_gram29_run (by decide +kernel)

def box10562_15_gram11 : Tree 12 := .split 6 0x85b6ba8565b885b665b885b6 4 7 (-73751024084050) box10562_15_gram12 box10562_15_gram29
private theorem box10562_15_gram11_checked : box10562_15_gram11.checkToFrom row10562Orientation.signs (fun _ => false) box10562_15_gram10_left = true :=
  Tree.checkToFrom_split_eq box10562_15_gram11_run box10562_15_gram11_left_eq box10562_15_gram11_right_eq box10562_15_gram12_checked box10562_15_gram29_checked

private def box10562_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_15_gram10_right.bind (run row10562Orientation.signs 25 0x42808210421021838143804342314031324021304310423140313240213043104210403132604310608442a3649340314310))).map Grid.toRows)
private def box10562_15_gram30_run0 : Option (Grid 12) := box10562_15_gram30_run0Rows.map Grid.ofRows
private theorem box10562_15_gram30_run0_eq : (box10562_15_gram10_right.bind (run row10562Orientation.signs 25 0x42808210421021838143804342314031324021304310423140313240213043104210403132604310608442a3649340314310)) = box10562_15_gram30_run0 := by decide +kernel

private theorem box10562_15_gram30_run : box10562_15_gram10_right.bind (run row10562Orientation.signs 25 0x42808210421021838143804342314031324021304310423140313240213043104210403132604310608442a3649340314310) = box10562_15_gram30_run0 :=
  box10562_15_gram30_run0_eq

def box10562_15_gram30 : Tree 12 := .close 25 0x42808210421021838143804342314031324021304310423140313240213043104210403132604310608442a3649340314310
private theorem box10562_15_gram30_checked : box10562_15_gram30.checkToFrom row10562Orientation.signs (fun _ => false) box10562_15_gram10_right = true :=
  Tree.checkToFrom_close_eq box10562_15_gram30_run (by decide +kernel)

def box10562_15_gram10 : Tree 12 := .split 27 0x65b885b6403143804310403143804031431040314380431065b885b6403143804310403143804310403143804310b7a8ba94a9744031 3 4 (101006904872563) box10562_15_gram11 box10562_15_gram30
private theorem box10562_15_gram10_checked : box10562_15_gram10.checkToFrom row10562Orientation.signs (fun _ => false) box10562_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box10562_15_gram10_run box10562_15_gram10_left_eq box10562_15_gram10_right_eq box10562_15_gram11_checked box10562_15_gram30_checked

def box10562_15_gram0 : Tree 12 := .split 6 0x60322130a38787a365823260 4 7 (-117625676214498) box10562_15_gram1 box10562_15_gram10
private theorem box10562_15_gram0_checked : box10562_15_gram0.checkToFrom row10562Orientation.signs (fun _ => false) box10562_15_start = true :=
  Tree.checkToFrom_split_eq box10562_15_gram0_run box10562_15_gram0_left_eq box10562_15_gram0_right_eq box10562_15_gram1_checked box10562_15_gram10_checked

def box10562_15 : CoherenceTree 12 := .box box10562_15_gram0

theorem box10562_15_checked : box10562_15.withAngles row10562Pattern row10562Orientation.signs row10562Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10562Pattern) (s := row10562Orientation.signs) (cuts := row10562Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box10562_15_gram0)
    box10562_15_start_eq box10562_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
