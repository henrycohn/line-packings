module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30251 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30251_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30251Pattern row30251Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box30251_7_start : Option (Grid 12) := box30251_7_startRows.map Grid.ofRows
private theorem box30251_7_start_eq : (some (angleStart row30251Pattern row30251Cuts (206373934487043, 206743370393976))) = box30251_7_start := by decide +kernel

private def box30251_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_start.bind (run row30251Orientation.signs 6 0xa652658276b8826565823180))).map Grid.toRows)
private def box30251_7_gram0_run0 : Option (Grid 12) := box30251_7_gram0_run0Rows.map Grid.ofRows
private theorem box30251_7_gram0_run0_eq : (box30251_7_start.bind (run row30251Orientation.signs 6 0xa652658276b8826565823180)) = box30251_7_gram0_run0 := by decide +kernel

private theorem box30251_7_gram0_run : box30251_7_start.bind (run row30251Orientation.signs 6 0xa652658276b8826565823180) = box30251_7_gram0_run0 :=
  box30251_7_gram0_run0_eq

private def box30251_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram0_run0 0 0 3 5 (-113944985933378) false).map Grid.toRows)
private def box30251_7_gram0_left : Option (Grid 12) := box30251_7_gram0_leftRows.map Grid.ofRows
private theorem box30251_7_gram0_left_eq : splitChild? row30251Orientation.signs box30251_7_gram0_run0 0 0 3 5 (-113944985933378) false = box30251_7_gram0_left := by decide +kernel

private def box30251_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram0_run0 0 0 3 5 (-113944985933378) true).map Grid.toRows)
private def box30251_7_gram0_right : Option (Grid 12) := box30251_7_gram0_rightRows.map Grid.ofRows
private theorem box30251_7_gram0_right_eq : splitChild? row30251Orientation.signs box30251_7_gram0_run0 0 0 3 5 (-113944985933378) true = box30251_7_gram0_right := by decide +kernel

private def box30251_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram0_left.bind (run row30251Orientation.signs 16 0x6120605353616120605353616120605353616120605353616120615321536053))).map Grid.toRows)
private def box30251_7_gram1_run0 : Option (Grid 12) := box30251_7_gram1_run0Rows.map Grid.ofRows
private theorem box30251_7_gram1_run0_eq : (box30251_7_gram0_left.bind (run row30251Orientation.signs 16 0x6120605353616120605353616120605353616120605353616120615321536053)) = box30251_7_gram1_run0 := by decide +kernel

private theorem box30251_7_gram1_run : box30251_7_gram0_left.bind (run row30251Orientation.signs 16 0x6120605353616120605353616120605353616120605353616120615321536053) = box30251_7_gram1_run0 :=
  box30251_7_gram1_run0_eq

private def box30251_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram1_run0 0 0 3 10 (-113944985933378) false).map Grid.toRows)
private def box30251_7_gram1_left : Option (Grid 12) := box30251_7_gram1_leftRows.map Grid.ofRows
private theorem box30251_7_gram1_left_eq : splitChild? row30251Orientation.signs box30251_7_gram1_run0 0 0 3 10 (-113944985933378) false = box30251_7_gram1_left := by decide +kernel

private def box30251_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram1_run0 0 0 3 10 (-113944985933378) true).map Grid.toRows)
private def box30251_7_gram1_right : Option (Grid 12) := box30251_7_gram1_rightRows.map Grid.ofRows
private theorem box30251_7_gram1_right_eq : splitChild? row30251Orientation.signs box30251_7_gram1_run0 0 0 3 10 (-113944985933378) true = box30251_7_gram1_right := by decide +kernel

private def box30251_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram1_left.bind (run row30251Orientation.signs 11 0x653171303165a852a652653182653165653131656531))).map Grid.toRows)
private def box30251_7_gram2_run0 : Option (Grid 12) := box30251_7_gram2_run0Rows.map Grid.ofRows
private theorem box30251_7_gram2_run0_eq : (box30251_7_gram1_left.bind (run row30251Orientation.signs 11 0x653171303165a852a652653182653165653131656531)) = box30251_7_gram2_run0 := by decide +kernel

private theorem box30251_7_gram2_run : box30251_7_gram1_left.bind (run row30251Orientation.signs 11 0x653171303165a852a652653182653165653131656531) = box30251_7_gram2_run0 :=
  box30251_7_gram2_run0_eq

private def box30251_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram2_run0 0 0 0 5 (89324797774289) false).map Grid.toRows)
private def box30251_7_gram2_left : Option (Grid 12) := box30251_7_gram2_leftRows.map Grid.ofRows
private theorem box30251_7_gram2_left_eq : splitChild? row30251Orientation.signs box30251_7_gram2_run0 0 0 0 5 (89324797774289) false = box30251_7_gram2_left := by decide +kernel

private def box30251_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram2_run0 0 0 0 5 (89324797774289) true).map Grid.toRows)
private def box30251_7_gram2_right : Option (Grid 12) := box30251_7_gram2_rightRows.map Grid.ofRows
private theorem box30251_7_gram2_right_eq : splitChild? row30251Orientation.signs box30251_7_gram2_run0 0 0 0 5 (89324797774289) true = box30251_7_gram2_right := by decide +kernel

private def box30251_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram2_left.bind (run row30251Orientation.signs 1 0xa052))).map Grid.toRows)
private def box30251_7_gram3_run0 : Option (Grid 12) := box30251_7_gram3_run0Rows.map Grid.ofRows
private theorem box30251_7_gram3_run0_eq : (box30251_7_gram2_left.bind (run row30251Orientation.signs 1 0xa052)) = box30251_7_gram3_run0 := by decide +kernel

private theorem box30251_7_gram3_run : box30251_7_gram2_left.bind (run row30251Orientation.signs 1 0xa052) = box30251_7_gram3_run0 :=
  box30251_7_gram3_run0_eq

private def box30251_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram3_run0 0 0 3 10 (-160344178163677) false).map Grid.toRows)
private def box30251_7_gram3_left : Option (Grid 12) := box30251_7_gram3_leftRows.map Grid.ofRows
private theorem box30251_7_gram3_left_eq : splitChild? row30251Orientation.signs box30251_7_gram3_run0 0 0 3 10 (-160344178163677) false = box30251_7_gram3_left := by decide +kernel

private def box30251_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram3_run0 0 0 3 10 (-160344178163677) true).map Grid.toRows)
private def box30251_7_gram3_right : Option (Grid 12) := box30251_7_gram3_rightRows.map Grid.ofRows
private theorem box30251_7_gram3_right_eq : splitChild? row30251Orientation.signs box30251_7_gram3_run0 0 0 3 10 (-160344178163677) true = box30251_7_gram3_right := by decide +kernel

private theorem box30251_7_gram4_run : box30251_7_gram3_left.bind (run row30251Orientation.signs 0 0x0) = box30251_7_gram3_left :=
  run_from_zero row30251Orientation.signs 0 box30251_7_gram3_left

private def box30251_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram3_left 0 0 0 5 (55235699623534) false).map Grid.toRows)
private def box30251_7_gram4_left : Option (Grid 12) := box30251_7_gram4_leftRows.map Grid.ofRows
private theorem box30251_7_gram4_left_eq : splitChild? row30251Orientation.signs box30251_7_gram3_left 0 0 0 5 (55235699623534) false = box30251_7_gram4_left := by decide +kernel

private def box30251_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram3_left 0 0 0 5 (55235699623534) true).map Grid.toRows)
private def box30251_7_gram4_right : Option (Grid 12) := box30251_7_gram4_rightRows.map Grid.ofRows
private theorem box30251_7_gram4_right_eq : splitChild? row30251Orientation.signs box30251_7_gram3_left 0 0 0 5 (55235699623534) true = box30251_7_gram4_right := by decide +kernel

private def box30251_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram4_left.bind (run row30251Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30251_7_gram5_run0 : Option (Grid 12) := box30251_7_gram5_run0Rows.map Grid.ofRows
private theorem box30251_7_gram5_run0_eq : (box30251_7_gram4_left.bind (run row30251Orientation.signs 1 0x2150)) = box30251_7_gram5_run0 := by decide +kernel

private theorem box30251_7_gram5_run : box30251_7_gram4_left.bind (run row30251Orientation.signs 1 0x2150) = box30251_7_gram5_run0 :=
  box30251_7_gram5_run0_eq

def box30251_7_gram5 : Tree 12 := .close 1 0x2150
private theorem box30251_7_gram5_checked : box30251_7_gram5.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box30251_7_gram5_run (by decide +kernel)

private def box30251_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram4_right.bind (run row30251Orientation.signs 3 0x513053a77530))).map Grid.toRows)
private def box30251_7_gram6_run0 : Option (Grid 12) := box30251_7_gram6_run0Rows.map Grid.ofRows
private theorem box30251_7_gram6_run0_eq : (box30251_7_gram4_right.bind (run row30251Orientation.signs 3 0x513053a77530)) = box30251_7_gram6_run0 := by decide +kernel

private theorem box30251_7_gram6_run : box30251_7_gram4_right.bind (run row30251Orientation.signs 3 0x513053a77530) = box30251_7_gram6_run0 :=
  box30251_7_gram6_run0_eq

def box30251_7_gram6 : Tree 12 := .close 3 0x513053a77530
private theorem box30251_7_gram6_checked : box30251_7_gram6.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box30251_7_gram6_run (by decide +kernel)

def box30251_7_gram4 : Tree 12 := .split 0 0x0 0 5 (55235699623534) box30251_7_gram5 box30251_7_gram6
private theorem box30251_7_gram4_checked : box30251_7_gram4.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box30251_7_gram4_run box30251_7_gram4_left_eq box30251_7_gram4_right_eq box30251_7_gram5_checked box30251_7_gram6_checked

private def box30251_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram3_right.bind (run row30251Orientation.signs 28 0x8120821082a680a6a08660a360a2a062a861a6518031a186a673a0637681a651a1867183a083a6738073a6517650a18687a375a3a673a853))).map Grid.toRows)
private def box30251_7_gram7_run0 : Option (Grid 12) := box30251_7_gram7_run0Rows.map Grid.ofRows
private theorem box30251_7_gram7_run0_eq : (box30251_7_gram3_right.bind (run row30251Orientation.signs 28 0x8120821082a680a6a08660a360a2a062a861a6518031a186a673a0637681a651a1867183a083a6738073a6517650a18687a375a3a673a853)) = box30251_7_gram7_run0 := by decide +kernel

private theorem box30251_7_gram7_run : box30251_7_gram3_right.bind (run row30251Orientation.signs 28 0x8120821082a680a6a08660a360a2a062a861a6518031a186a673a0637681a651a1867183a083a6738073a6517650a18687a375a3a673a853) = box30251_7_gram7_run0 :=
  box30251_7_gram7_run0_eq

def box30251_7_gram7 : Tree 12 := .close 28 0x8120821082a680a6a08660a360a2a062a861a6518031a186a673a0637681a651a1867183a083a6738073a6517650a18687a375a3a673a853
private theorem box30251_7_gram7_checked : box30251_7_gram7.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box30251_7_gram7_run (by decide +kernel)

def box30251_7_gram3 : Tree 12 := .split 1 0xa052 3 10 (-160344178163677) box30251_7_gram4 box30251_7_gram7
private theorem box30251_7_gram3_checked : box30251_7_gram3.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box30251_7_gram3_run box30251_7_gram3_left_eq box30251_7_gram3_right_eq box30251_7_gram4_checked box30251_7_gram7_checked

private def box30251_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram2_right.bind (run row30251Orientation.signs 1 0x6053))).map Grid.toRows)
private def box30251_7_gram8_run0 : Option (Grid 12) := box30251_7_gram8_run0Rows.map Grid.ofRows
private theorem box30251_7_gram8_run0_eq : (box30251_7_gram2_right.bind (run row30251Orientation.signs 1 0x6053)) = box30251_7_gram8_run0 := by decide +kernel

private theorem box30251_7_gram8_run : box30251_7_gram2_right.bind (run row30251Orientation.signs 1 0x6053) = box30251_7_gram8_run0 :=
  box30251_7_gram8_run0_eq

def box30251_7_gram8 : Tree 12 := .close 1 0x6053
private theorem box30251_7_gram8_checked : box30251_7_gram8.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box30251_7_gram8_run (by decide +kernel)

def box30251_7_gram2 : Tree 12 := .split 11 0x653171303165a852a652653182653165653131656531 0 5 (89324797774289) box30251_7_gram3 box30251_7_gram8
private theorem box30251_7_gram2_checked : box30251_7_gram2.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box30251_7_gram2_run box30251_7_gram2_left_eq box30251_7_gram2_right_eq box30251_7_gram3_checked box30251_7_gram8_checked

private def box30251_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram1_right.bind (run row30251Orientation.signs 32 0x81a661a5a165a673a853a85276815361a65187316531612071a5a3658265716360327681a65165317130a18632a571a5a2858265316575a3a8538753a653a852536165316120a18682653165a853a652a3526032653132a53165a6536531))).map Grid.toRows)
private def box30251_7_gram9_run0 : Option (Grid 12) := box30251_7_gram9_run0Rows.map Grid.ofRows
private theorem box30251_7_gram9_run0_eq : (box30251_7_gram1_right.bind (run row30251Orientation.signs 32 0x81a661a5a165a673a853a85276815361a65187316531612071a5a3658265716360327681a65165317130a18632a571a5a2858265316575a3a8538753a653a852536165316120a18682653165a853a652a3526032653132a53165a6536531)) = box30251_7_gram9_run0 := by decide +kernel

private def box30251_7_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram9_run0.bind (run row30251Orientation.signs 15 0x81a661a5a165a673a853a85276815361a65187316531612071a5a3658265))).map Grid.toRows)
private def box30251_7_gram9_run32 : Option (Grid 12) := box30251_7_gram9_run32Rows.map Grid.ofRows
private theorem box30251_7_gram9_run32_eq : (box30251_7_gram9_run0.bind (run row30251Orientation.signs 15 0x81a661a5a165a673a853a85276815361a65187316531612071a5a3658265)) = box30251_7_gram9_run32 := by decide +kernel

private theorem box30251_7_gram9_run : box30251_7_gram1_right.bind (run row30251Orientation.signs 47 0x81a661a5a165a673a853a85276815361a65187316531612071a5a3658265716360327681a65165317130a18632a571a5a2858265316575a3a8538753a653a852536165316120a18682653165a853a652a3526032653132a53165a6536531) = box30251_7_gram9_run32 :=
  run_from_eq row30251Orientation.signs 32 15 0x81a661a5a165a673a853a85276815361a65187316531612071a5a3658265716360327681a65165317130a18632a571a5a2858265316575a3a8538753a653a852536165316120a18682653165a853a652a3526032653132a53165a6536531 box30251_7_gram9_run0_eq (box30251_7_gram9_run32_eq)

def box30251_7_gram9 : Tree 12 := .close 47 0x81a661a5a165a673a853a85276815361a65187316531612071a5a3658265716360327681a65165317130a18632a571a5a2858265316575a3a8538753a653a852536165316120a18682653165a853a652a3526032653132a53165a6536531
private theorem box30251_7_gram9_checked : box30251_7_gram9.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box30251_7_gram9_run (by decide +kernel)

def box30251_7_gram1 : Tree 12 := .split 16 0x6120605353616120605353616120605353616120605353616120615321536053 3 10 (-113944985933378) box30251_7_gram2 box30251_7_gram9
private theorem box30251_7_gram1_checked : box30251_7_gram1.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box30251_7_gram1_run box30251_7_gram1_left_eq box30251_7_gram1_right_eq box30251_7_gram2_checked box30251_7_gram9_checked

private theorem box30251_7_gram10_run : box30251_7_gram0_right.bind (run row30251Orientation.signs 0 0x0) = box30251_7_gram0_right :=
  run_from_zero row30251Orientation.signs 0 box30251_7_gram0_right

private def box30251_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram0_right 0 0 3 10 (-113944985933378) false).map Grid.toRows)
private def box30251_7_gram10_left : Option (Grid 12) := box30251_7_gram10_leftRows.map Grid.ofRows
private theorem box30251_7_gram10_left_eq : splitChild? row30251Orientation.signs box30251_7_gram0_right 0 0 3 10 (-113944985933378) false = box30251_7_gram10_left := by decide +kernel

private def box30251_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram0_right 0 0 3 10 (-113944985933378) true).map Grid.toRows)
private def box30251_7_gram10_right : Option (Grid 12) := box30251_7_gram10_rightRows.map Grid.ofRows
private theorem box30251_7_gram10_right_eq : splitChild? row30251Orientation.signs box30251_7_gram0_right 0 0 3 10 (-113944985933378) true = box30251_7_gram10_right := by decide +kernel

private theorem box30251_7_gram11_run : box30251_7_gram10_left.bind (run row30251Orientation.signs 0 0x0) = box30251_7_gram10_left :=
  run_from_zero row30251Orientation.signs 0 box30251_7_gram10_left

private def box30251_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram10_left 0 0 0 5 (113188284582429) false).map Grid.toRows)
private def box30251_7_gram11_left : Option (Grid 12) := box30251_7_gram11_leftRows.map Grid.ofRows
private theorem box30251_7_gram11_left_eq : splitChild? row30251Orientation.signs box30251_7_gram10_left 0 0 0 5 (113188284582429) false = box30251_7_gram11_left := by decide +kernel

private def box30251_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram10_left 0 0 0 5 (113188284582429) true).map Grid.toRows)
private def box30251_7_gram11_right : Option (Grid 12) := box30251_7_gram11_rightRows.map Grid.ofRows
private theorem box30251_7_gram11_right_eq : splitChild? row30251Orientation.signs box30251_7_gram10_left 0 0 0 5 (113188284582429) true = box30251_7_gram11_right := by decide +kernel

private theorem box30251_7_gram12_run : box30251_7_gram11_left.bind (run row30251Orientation.signs 0 0x0) = box30251_7_gram11_left :=
  run_from_zero row30251Orientation.signs 0 box30251_7_gram11_left

private def box30251_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram11_left 0 0 3 5 (-67545793703079) false).map Grid.toRows)
private def box30251_7_gram12_left : Option (Grid 12) := box30251_7_gram12_leftRows.map Grid.ofRows
private theorem box30251_7_gram12_left_eq : splitChild? row30251Orientation.signs box30251_7_gram11_left 0 0 3 5 (-67545793703079) false = box30251_7_gram12_left := by decide +kernel

private def box30251_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram11_left 0 0 3 5 (-67545793703079) true).map Grid.toRows)
private def box30251_7_gram12_right : Option (Grid 12) := box30251_7_gram12_rightRows.map Grid.ofRows
private theorem box30251_7_gram12_right_eq : splitChild? row30251Orientation.signs box30251_7_gram11_left 0 0 3 5 (-67545793703079) true = box30251_7_gram12_right := by decide +kernel

private theorem box30251_7_gram13_run : box30251_7_gram12_left.bind (run row30251Orientation.signs 0 0x0) = box30251_7_gram12_left :=
  run_from_zero row30251Orientation.signs 0 box30251_7_gram12_left

private def box30251_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram12_left 0 0 3 10 (-160344178163677) false).map Grid.toRows)
private def box30251_7_gram13_left : Option (Grid 12) := box30251_7_gram13_leftRows.map Grid.ofRows
private theorem box30251_7_gram13_left_eq : splitChild? row30251Orientation.signs box30251_7_gram12_left 0 0 3 10 (-160344178163677) false = box30251_7_gram13_left := by decide +kernel

private def box30251_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram12_left 0 0 3 10 (-160344178163677) true).map Grid.toRows)
private def box30251_7_gram13_right : Option (Grid 12) := box30251_7_gram13_rightRows.map Grid.ofRows
private theorem box30251_7_gram13_right_eq : splitChild? row30251Orientation.signs box30251_7_gram12_left 0 0 3 10 (-160344178163677) true = box30251_7_gram13_right := by decide +kernel

private def box30251_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram13_left.bind (run row30251Orientation.signs 4 0x807387a375a3a853))).map Grid.toRows)
private def box30251_7_gram14_run0 : Option (Grid 12) := box30251_7_gram14_run0Rows.map Grid.ofRows
private theorem box30251_7_gram14_run0_eq : (box30251_7_gram13_left.bind (run row30251Orientation.signs 4 0x807387a375a3a853)) = box30251_7_gram14_run0 := by decide +kernel

private theorem box30251_7_gram14_run : box30251_7_gram13_left.bind (run row30251Orientation.signs 4 0x807387a375a3a853) = box30251_7_gram14_run0 :=
  box30251_7_gram14_run0_eq

private def box30251_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram14_run0 0 0 0 5 (67167443027604) false).map Grid.toRows)
private def box30251_7_gram14_left : Option (Grid 12) := box30251_7_gram14_leftRows.map Grid.ofRows
private theorem box30251_7_gram14_left_eq : splitChild? row30251Orientation.signs box30251_7_gram14_run0 0 0 0 5 (67167443027604) false = box30251_7_gram14_left := by decide +kernel

private def box30251_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram14_run0 0 0 0 5 (67167443027604) true).map Grid.toRows)
private def box30251_7_gram14_right : Option (Grid 12) := box30251_7_gram14_rightRows.map Grid.ofRows
private theorem box30251_7_gram14_right_eq : splitChild? row30251Orientation.signs box30251_7_gram14_run0 0 0 0 5 (67167443027604) true = box30251_7_gram14_right := by decide +kernel

private def box30251_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram14_left.bind (run row30251Orientation.signs 11 0x21505021215050212150502121505021215050212150))).map Grid.toRows)
private def box30251_7_gram15_run0 : Option (Grid 12) := box30251_7_gram15_run0Rows.map Grid.ofRows
private theorem box30251_7_gram15_run0_eq : (box30251_7_gram14_left.bind (run row30251Orientation.signs 11 0x21505021215050212150502121505021215050212150)) = box30251_7_gram15_run0 := by decide +kernel

private theorem box30251_7_gram15_run : box30251_7_gram14_left.bind (run row30251Orientation.signs 11 0x21505021215050212150502121505021215050212150) = box30251_7_gram15_run0 :=
  box30251_7_gram15_run0_eq

def box30251_7_gram15 : Tree 12 := .close 11 0x21505021215050212150502121505021215050212150
private theorem box30251_7_gram15_checked : box30251_7_gram15.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram14_left = true :=
  Tree.checkToFrom_close_eq box30251_7_gram15_run (by decide +kernel)

private def box30251_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram14_right.bind (run row30251Orientation.signs 4 0x7130318080532150))).map Grid.toRows)
private def box30251_7_gram16_run0 : Option (Grid 12) := box30251_7_gram16_run0Rows.map Grid.ofRows
private theorem box30251_7_gram16_run0_eq : (box30251_7_gram14_right.bind (run row30251Orientation.signs 4 0x7130318080532150)) = box30251_7_gram16_run0 := by decide +kernel

private theorem box30251_7_gram16_run : box30251_7_gram14_right.bind (run row30251Orientation.signs 4 0x7130318080532150) = box30251_7_gram16_run0 :=
  box30251_7_gram16_run0_eq

private def box30251_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram16_run0 0 0 3 5 (-90745389818229) false).map Grid.toRows)
private def box30251_7_gram16_left : Option (Grid 12) := box30251_7_gram16_leftRows.map Grid.ofRows
private theorem box30251_7_gram16_left_eq : splitChild? row30251Orientation.signs box30251_7_gram16_run0 0 0 3 5 (-90745389818229) false = box30251_7_gram16_left := by decide +kernel

private def box30251_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram16_run0 0 0 3 5 (-90745389818229) true).map Grid.toRows)
private def box30251_7_gram16_right : Option (Grid 12) := box30251_7_gram16_rightRows.map Grid.ofRows
private theorem box30251_7_gram16_right_eq : splitChild? row30251Orientation.signs box30251_7_gram16_run0 0 0 3 5 (-90745389818229) true = box30251_7_gram16_right := by decide +kernel

private def box30251_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram16_left.bind (run row30251Orientation.signs 6 0xa753753053a7a37575a37530))).map Grid.toRows)
private def box30251_7_gram17_run0 : Option (Grid 12) := box30251_7_gram17_run0Rows.map Grid.ofRows
private theorem box30251_7_gram17_run0_eq : (box30251_7_gram16_left.bind (run row30251Orientation.signs 6 0xa753753053a7a37575a37530)) = box30251_7_gram17_run0 := by decide +kernel

private theorem box30251_7_gram17_run : box30251_7_gram16_left.bind (run row30251Orientation.signs 6 0xa753753053a7a37575a37530) = box30251_7_gram17_run0 :=
  box30251_7_gram17_run0_eq

def box30251_7_gram17 : Tree 12 := .close 6 0xa753753053a7a37575a37530
private theorem box30251_7_gram17_checked : box30251_7_gram17.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram16_left = true :=
  Tree.checkToFrom_close_eq box30251_7_gram17_run (by decide +kernel)

private def box30251_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram16_right.bind (run row30251Orientation.signs 32 0x865165a0a670765081306520612080a6a086a083a67380737063506361536053a062605276816120a673657360536052768161206573605360527681a05171306573875376813180612071a575a3875380536053))).map Grid.toRows)
private def box30251_7_gram18_run0 : Option (Grid 12) := box30251_7_gram18_run0Rows.map Grid.ofRows
private theorem box30251_7_gram18_run0_eq : (box30251_7_gram16_right.bind (run row30251Orientation.signs 32 0x865165a0a670765081306520612080a6a086a083a67380737063506361536053a062605276816120a673657360536052768161206573605360527681a05171306573875376813180612071a575a3875380536053)) = box30251_7_gram18_run0 := by decide +kernel

private def box30251_7_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram18_run0.bind (run row30251Orientation.signs 10 0x865165a0a670765081306520612080a6a086a083))).map Grid.toRows)
private def box30251_7_gram18_run32 : Option (Grid 12) := box30251_7_gram18_run32Rows.map Grid.ofRows
private theorem box30251_7_gram18_run32_eq : (box30251_7_gram18_run0.bind (run row30251Orientation.signs 10 0x865165a0a670765081306520612080a6a086a083)) = box30251_7_gram18_run32 := by decide +kernel

private theorem box30251_7_gram18_run : box30251_7_gram16_right.bind (run row30251Orientation.signs 42 0x865165a0a670765081306520612080a6a086a083a67380737063506361536053a062605276816120a673657360536052768161206573605360527681a05171306573875376813180612071a575a3875380536053) = box30251_7_gram18_run32 :=
  run_from_eq row30251Orientation.signs 32 10 0x865165a0a670765081306520612080a6a086a083a67380737063506361536053a062605276816120a673657360536052768161206573605360527681a05171306573875376813180612071a575a3875380536053 box30251_7_gram18_run0_eq (box30251_7_gram18_run32_eq)

def box30251_7_gram18 : Tree 12 := .close 42 0x865165a0a670765081306520612080a6a086a083a67380737063506361536053a062605276816120a673657360536052768161206573605360527681a05171306573875376813180612071a575a3875380536053
private theorem box30251_7_gram18_checked : box30251_7_gram18.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram16_right = true :=
  Tree.checkToFrom_close_eq box30251_7_gram18_run (by decide +kernel)

def box30251_7_gram16 : Tree 12 := .split 4 0x7130318080532150 3 5 (-90745389818229) box30251_7_gram17 box30251_7_gram18
private theorem box30251_7_gram16_checked : box30251_7_gram16.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram14_right = true :=
  Tree.checkToFrom_split_eq box30251_7_gram16_run box30251_7_gram16_left_eq box30251_7_gram16_right_eq box30251_7_gram17_checked box30251_7_gram18_checked

def box30251_7_gram14 : Tree 12 := .split 4 0x807387a375a3a853 0 5 (67167443027604) box30251_7_gram15 box30251_7_gram16
private theorem box30251_7_gram14_checked : box30251_7_gram14.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram13_left = true :=
  Tree.checkToFrom_split_eq box30251_7_gram14_run box30251_7_gram14_left_eq box30251_7_gram14_right_eq box30251_7_gram15_checked box30251_7_gram16_checked

private def box30251_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram13_right.bind (run row30251Orientation.signs 5 0xa67376838073875375a3))).map Grid.toRows)
private def box30251_7_gram19_run0 : Option (Grid 12) := box30251_7_gram19_run0Rows.map Grid.ofRows
private theorem box30251_7_gram19_run0_eq : (box30251_7_gram13_right.bind (run row30251Orientation.signs 5 0xa67376838073875375a3)) = box30251_7_gram19_run0 := by decide +kernel

private theorem box30251_7_gram19_run : box30251_7_gram13_right.bind (run row30251Orientation.signs 5 0xa67376838073875375a3) = box30251_7_gram19_run0 :=
  box30251_7_gram19_run0_eq

private def box30251_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram19_run0 0 0 0 5 (67167443027604) false).map Grid.toRows)
private def box30251_7_gram19_left : Option (Grid 12) := box30251_7_gram19_leftRows.map Grid.ofRows
private theorem box30251_7_gram19_left_eq : splitChild? row30251Orientation.signs box30251_7_gram19_run0 0 0 0 5 (67167443027604) false = box30251_7_gram19_left := by decide +kernel

private def box30251_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram19_run0 0 0 0 5 (67167443027604) true).map Grid.toRows)
private def box30251_7_gram19_right : Option (Grid 12) := box30251_7_gram19_rightRows.map Grid.ofRows
private theorem box30251_7_gram19_right_eq : splitChild? row30251Orientation.signs box30251_7_gram19_run0 0 0 0 5 (67167443027604) true = box30251_7_gram19_right := by decide +kernel

private def box30251_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram19_left.bind (run row30251Orientation.signs 11 0x21505021215050212150502121505021215050212150))).map Grid.toRows)
private def box30251_7_gram20_run0 : Option (Grid 12) := box30251_7_gram20_run0Rows.map Grid.ofRows
private theorem box30251_7_gram20_run0_eq : (box30251_7_gram19_left.bind (run row30251Orientation.signs 11 0x21505021215050212150502121505021215050212150)) = box30251_7_gram20_run0 := by decide +kernel

private theorem box30251_7_gram20_run : box30251_7_gram19_left.bind (run row30251Orientation.signs 11 0x21505021215050212150502121505021215050212150) = box30251_7_gram20_run0 :=
  box30251_7_gram20_run0_eq

def box30251_7_gram20 : Tree 12 := .close 11 0x21505021215050212150502121505021215050212150
private theorem box30251_7_gram20_checked : box30251_7_gram20.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram19_left = true :=
  Tree.checkToFrom_close_eq box30251_7_gram20_run (by decide +kernel)

private def box30251_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram19_right.bind (run row30251Orientation.signs 5 0x7130a051318080532150))).map Grid.toRows)
private def box30251_7_gram21_run0 : Option (Grid 12) := box30251_7_gram21_run0Rows.map Grid.ofRows
private theorem box30251_7_gram21_run0_eq : (box30251_7_gram19_right.bind (run row30251Orientation.signs 5 0x7130a051318080532150)) = box30251_7_gram21_run0 := by decide +kernel

private theorem box30251_7_gram21_run : box30251_7_gram19_right.bind (run row30251Orientation.signs 5 0x7130a051318080532150) = box30251_7_gram21_run0 :=
  box30251_7_gram21_run0_eq

private def box30251_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram21_run0 0 0 3 5 (-90745389818229) false).map Grid.toRows)
private def box30251_7_gram21_left : Option (Grid 12) := box30251_7_gram21_leftRows.map Grid.ofRows
private theorem box30251_7_gram21_left_eq : splitChild? row30251Orientation.signs box30251_7_gram21_run0 0 0 3 5 (-90745389818229) false = box30251_7_gram21_left := by decide +kernel

private def box30251_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram21_run0 0 0 3 5 (-90745389818229) true).map Grid.toRows)
private def box30251_7_gram21_right : Option (Grid 12) := box30251_7_gram21_rightRows.map Grid.ofRows
private theorem box30251_7_gram21_right_eq : splitChild? row30251Orientation.signs box30251_7_gram21_run0 0 0 3 5 (-90745389818229) true = box30251_7_gram21_right := by decide +kernel

private def box30251_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram21_left.bind (run row30251Orientation.signs 18 0xa08680a3a673a062a6527681a05165313180a12061207183a0838073a853875360537530))).map Grid.toRows)
private def box30251_7_gram22_run0 : Option (Grid 12) := box30251_7_gram22_run0Rows.map Grid.ofRows
private theorem box30251_7_gram22_run0_eq : (box30251_7_gram21_left.bind (run row30251Orientation.signs 18 0xa08680a3a673a062a6527681a05165313180a12061207183a0838073a853875360537530)) = box30251_7_gram22_run0 := by decide +kernel

private theorem box30251_7_gram22_run : box30251_7_gram21_left.bind (run row30251Orientation.signs 18 0xa08680a3a673a062a6527681a05165313180a12061207183a0838073a853875360537530) = box30251_7_gram22_run0 :=
  box30251_7_gram22_run0_eq

def box30251_7_gram22 : Tree 12 := .close 18 0xa08680a3a673a062a6527681a05165313180a12061207183a0838073a853875360537530
private theorem box30251_7_gram22_checked : box30251_7_gram22.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram21_left = true :=
  Tree.checkToFrom_close_eq box30251_7_gram22_run (by decide +kernel)

private def box30251_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram21_right.bind (run row30251Orientation.signs 21 0x708680a360a2a0626052a083a6736573807387537681a051a120612071a575a3a083a853875380536053))).map Grid.toRows)
private def box30251_7_gram23_run0 : Option (Grid 12) := box30251_7_gram23_run0Rows.map Grid.ofRows
private theorem box30251_7_gram23_run0_eq : (box30251_7_gram21_right.bind (run row30251Orientation.signs 21 0x708680a360a2a0626052a083a6736573807387537681a051a120612071a575a3a083a853875380536053)) = box30251_7_gram23_run0 := by decide +kernel

private theorem box30251_7_gram23_run : box30251_7_gram21_right.bind (run row30251Orientation.signs 21 0x708680a360a2a0626052a083a6736573807387537681a051a120612071a575a3a083a853875380536053) = box30251_7_gram23_run0 :=
  box30251_7_gram23_run0_eq

def box30251_7_gram23 : Tree 12 := .close 21 0x708680a360a2a0626052a083a6736573807387537681a051a120612071a575a3a083a853875380536053
private theorem box30251_7_gram23_checked : box30251_7_gram23.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram21_right = true :=
  Tree.checkToFrom_close_eq box30251_7_gram23_run (by decide +kernel)

def box30251_7_gram21 : Tree 12 := .split 5 0x7130a051318080532150 3 5 (-90745389818229) box30251_7_gram22 box30251_7_gram23
private theorem box30251_7_gram21_checked : box30251_7_gram21.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram19_right = true :=
  Tree.checkToFrom_split_eq box30251_7_gram21_run box30251_7_gram21_left_eq box30251_7_gram21_right_eq box30251_7_gram22_checked box30251_7_gram23_checked

def box30251_7_gram19 : Tree 12 := .split 5 0xa67376838073875375a3 0 5 (67167443027604) box30251_7_gram20 box30251_7_gram21
private theorem box30251_7_gram19_checked : box30251_7_gram19.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram13_right = true :=
  Tree.checkToFrom_split_eq box30251_7_gram19_run box30251_7_gram19_left_eq box30251_7_gram19_right_eq box30251_7_gram20_checked box30251_7_gram21_checked

def box30251_7_gram13 : Tree 12 := .split 0 0x0 3 10 (-160344178163677) box30251_7_gram14 box30251_7_gram19
private theorem box30251_7_gram13_checked : box30251_7_gram13.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram12_left = true :=
  Tree.checkToFrom_split_eq box30251_7_gram13_run box30251_7_gram13_left_eq box30251_7_gram13_right_eq box30251_7_gram14_checked box30251_7_gram19_checked

private theorem box30251_7_gram24_run : box30251_7_gram12_right.bind (run row30251Orientation.signs 0 0x0) = box30251_7_gram12_right :=
  run_from_zero row30251Orientation.signs 0 box30251_7_gram12_right

private def box30251_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram12_right 0 0 3 10 (-160344178163677) false).map Grid.toRows)
private def box30251_7_gram24_left : Option (Grid 12) := box30251_7_gram24_leftRows.map Grid.ofRows
private theorem box30251_7_gram24_left_eq : splitChild? row30251Orientation.signs box30251_7_gram12_right 0 0 3 10 (-160344178163677) false = box30251_7_gram24_left := by decide +kernel

private def box30251_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram12_right 0 0 3 10 (-160344178163677) true).map Grid.toRows)
private def box30251_7_gram24_right : Option (Grid 12) := box30251_7_gram24_rightRows.map Grid.ofRows
private theorem box30251_7_gram24_right_eq : splitChild? row30251Orientation.signs box30251_7_gram12_right 0 0 3 10 (-160344178163677) true = box30251_7_gram24_right := by decide +kernel

private def box30251_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram24_left.bind (run row30251Orientation.signs 9 0x8753615353a7768375837183807387a3a853))).map Grid.toRows)
private def box30251_7_gram25_run0 : Option (Grid 12) := box30251_7_gram25_run0Rows.map Grid.ofRows
private theorem box30251_7_gram25_run0_eq : (box30251_7_gram24_left.bind (run row30251Orientation.signs 9 0x8753615353a7768375837183807387a3a853)) = box30251_7_gram25_run0 := by decide +kernel

private theorem box30251_7_gram25_run : box30251_7_gram24_left.bind (run row30251Orientation.signs 9 0x8753615353a7768375837183807387a3a853) = box30251_7_gram25_run0 :=
  box30251_7_gram25_run0_eq

private def box30251_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram25_run0 0 0 0 5 (67167443027604) false).map Grid.toRows)
private def box30251_7_gram25_left : Option (Grid 12) := box30251_7_gram25_leftRows.map Grid.ofRows
private theorem box30251_7_gram25_left_eq : splitChild? row30251Orientation.signs box30251_7_gram25_run0 0 0 0 5 (67167443027604) false = box30251_7_gram25_left := by decide +kernel

private def box30251_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram25_run0 0 0 0 5 (67167443027604) true).map Grid.toRows)
private def box30251_7_gram25_right : Option (Grid 12) := box30251_7_gram25_rightRows.map Grid.ofRows
private theorem box30251_7_gram25_right_eq : splitChild? row30251Orientation.signs box30251_7_gram25_run0 0 0 0 5 (67167443027604) true = box30251_7_gram25_right := by decide +kernel

private def box30251_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram25_left.bind (run row30251Orientation.signs 11 0x21505021215050212150502121505021215050212150))).map Grid.toRows)
private def box30251_7_gram26_run0 : Option (Grid 12) := box30251_7_gram26_run0Rows.map Grid.ofRows
private theorem box30251_7_gram26_run0_eq : (box30251_7_gram25_left.bind (run row30251Orientation.signs 11 0x21505021215050212150502121505021215050212150)) = box30251_7_gram26_run0 := by decide +kernel

private theorem box30251_7_gram26_run : box30251_7_gram25_left.bind (run row30251Orientation.signs 11 0x21505021215050212150502121505021215050212150) = box30251_7_gram26_run0 :=
  box30251_7_gram26_run0_eq

def box30251_7_gram26 : Tree 12 := .close 11 0x21505021215050212150502121505021215050212150
private theorem box30251_7_gram26_checked : box30251_7_gram26.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram25_left = true :=
  Tree.checkToFrom_close_eq box30251_7_gram26_run (by decide +kernel)

private def box30251_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram25_right.bind (run row30251Orientation.signs 5 0x71303180321080532150))).map Grid.toRows)
private def box30251_7_gram27_run0 : Option (Grid 12) := box30251_7_gram27_run0Rows.map Grid.ofRows
private theorem box30251_7_gram27_run0_eq : (box30251_7_gram25_right.bind (run row30251Orientation.signs 5 0x71303180321080532150)) = box30251_7_gram27_run0 := by decide +kernel

private theorem box30251_7_gram27_run : box30251_7_gram25_right.bind (run row30251Orientation.signs 5 0x71303180321080532150) = box30251_7_gram27_run0 :=
  box30251_7_gram27_run0_eq

private def box30251_7_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram27_run0 0 0 3 10 (-183543774278827) false).map Grid.toRows)
private def box30251_7_gram27_left : Option (Grid 12) := box30251_7_gram27_leftRows.map Grid.ofRows
private theorem box30251_7_gram27_left_eq : splitChild? row30251Orientation.signs box30251_7_gram27_run0 0 0 3 10 (-183543774278827) false = box30251_7_gram27_left := by decide +kernel

private def box30251_7_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram27_run0 0 0 3 10 (-183543774278827) true).map Grid.toRows)
private def box30251_7_gram27_right : Option (Grid 12) := box30251_7_gram27_rightRows.map Grid.ofRows
private theorem box30251_7_gram27_right_eq : splitChild? row30251Orientation.signs box30251_7_gram27_run0 0 0 3 10 (-183543774278827) true = box30251_7_gram27_right := by decide +kernel

private def box30251_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram27_left.bind (run row30251Orientation.signs 32 0x612061876087718671a47083706387536153805360a2a06261527681612074a853a7608771a4a18475a3a083a67365738073a85380537681612084a975a874a853a7608784a5a98587a3a853))).map Grid.toRows)
private def box30251_7_gram28_run0 : Option (Grid 12) := box30251_7_gram28_run0Rows.map Grid.ofRows
private theorem box30251_7_gram28_run0_eq : (box30251_7_gram27_left.bind (run row30251Orientation.signs 32 0x612061876087718671a47083706387536153805360a2a06261527681612074a853a7608771a4a18475a3a083a67365738073a85380537681612084a975a874a853a7608784a5a98587a3a853)) = box30251_7_gram28_run0 := by decide +kernel

private def box30251_7_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram28_run0.bind (run row30251Orientation.signs 6 0x612061876087718671a47083))).map Grid.toRows)
private def box30251_7_gram28_run32 : Option (Grid 12) := box30251_7_gram28_run32Rows.map Grid.ofRows
private theorem box30251_7_gram28_run32_eq : (box30251_7_gram28_run0.bind (run row30251Orientation.signs 6 0x612061876087718671a47083)) = box30251_7_gram28_run32 := by decide +kernel

private theorem box30251_7_gram28_run : box30251_7_gram27_left.bind (run row30251Orientation.signs 38 0x612061876087718671a47083706387536153805360a2a06261527681612074a853a7608771a4a18475a3a083a67365738073a85380537681612084a975a874a853a7608784a5a98587a3a853) = box30251_7_gram28_run32 :=
  run_from_eq row30251Orientation.signs 32 6 0x612061876087718671a47083706387536153805360a2a06261527681612074a853a7608771a4a18475a3a083a67365738073a85380537681612084a975a874a853a7608784a5a98587a3a853 box30251_7_gram28_run0_eq (box30251_7_gram28_run32_eq)

def box30251_7_gram28 : Tree 12 := .close 38 0x612061876087718671a47083706387536153805360a2a06261527681612074a853a7608771a4a18475a3a083a67365738073a85380537681612084a975a874a853a7608784a5a98587a3a853
private theorem box30251_7_gram28_checked : box30251_7_gram28.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram27_left = true :=
  Tree.checkToFrom_close_eq box30251_7_gram28_run (by decide +kernel)

private def box30251_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram27_right.bind (run row30251Orientation.signs 32 0xa286a873a673867382737263768171a086708760326076506120608780a6a186615360a2a062806261526052a083a6736573807380537681a051612053a7608771a5a18487a375a3))).map Grid.toRows)
private def box30251_7_gram29_run0 : Option (Grid 12) := box30251_7_gram29_run0Rows.map Grid.ofRows
private theorem box30251_7_gram29_run0_eq : (box30251_7_gram27_right.bind (run row30251Orientation.signs 32 0xa286a873a673867382737263768171a086708760326076506120608780a6a186615360a2a062806261526052a083a6736573807380537681a051612053a7608771a5a18487a375a3)) = box30251_7_gram29_run0 := by decide +kernel

private def box30251_7_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram29_run0.bind (run row30251Orientation.signs 4 0xa286a873a6738673))).map Grid.toRows)
private def box30251_7_gram29_run32 : Option (Grid 12) := box30251_7_gram29_run32Rows.map Grid.ofRows
private theorem box30251_7_gram29_run32_eq : (box30251_7_gram29_run0.bind (run row30251Orientation.signs 4 0xa286a873a6738673)) = box30251_7_gram29_run32 := by decide +kernel

private theorem box30251_7_gram29_run : box30251_7_gram27_right.bind (run row30251Orientation.signs 36 0xa286a873a673867382737263768171a086708760326076506120608780a6a186615360a2a062806261526052a083a6736573807380537681a051612053a7608771a5a18487a375a3) = box30251_7_gram29_run32 :=
  run_from_eq row30251Orientation.signs 32 4 0xa286a873a673867382737263768171a086708760326076506120608780a6a186615360a2a062806261526052a083a6736573807380537681a051612053a7608771a5a18487a375a3 box30251_7_gram29_run0_eq (box30251_7_gram29_run32_eq)

def box30251_7_gram29 : Tree 12 := .close 36 0xa286a873a673867382737263768171a086708760326076506120608780a6a186615360a2a062806261526052a083a6736573807380537681a051612053a7608771a5a18487a375a3
private theorem box30251_7_gram29_checked : box30251_7_gram29.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram27_right = true :=
  Tree.checkToFrom_close_eq box30251_7_gram29_run (by decide +kernel)

def box30251_7_gram27 : Tree 12 := .split 5 0x71303180321080532150 3 10 (-183543774278827) box30251_7_gram28 box30251_7_gram29
private theorem box30251_7_gram27_checked : box30251_7_gram27.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram25_right = true :=
  Tree.checkToFrom_split_eq box30251_7_gram27_run box30251_7_gram27_left_eq box30251_7_gram27_right_eq box30251_7_gram28_checked box30251_7_gram29_checked

def box30251_7_gram25 : Tree 12 := .split 9 0x8753615353a7768375837183807387a3a853 0 5 (67167443027604) box30251_7_gram26 box30251_7_gram27
private theorem box30251_7_gram25_checked : box30251_7_gram25.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram24_left = true :=
  Tree.checkToFrom_split_eq box30251_7_gram25_run box30251_7_gram25_left_eq box30251_7_gram25_right_eq box30251_7_gram26_checked box30251_7_gram27_checked

private theorem box30251_7_gram30_run : box30251_7_gram24_right.bind (run row30251Orientation.signs 0 0x0) = box30251_7_gram24_right :=
  run_from_zero row30251Orientation.signs 0 box30251_7_gram24_right

private def box30251_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram24_right 0 0 0 5 (67167443027604) false).map Grid.toRows)
private def box30251_7_gram30_left : Option (Grid 12) := box30251_7_gram30_leftRows.map Grid.ofRows
private theorem box30251_7_gram30_left_eq : splitChild? row30251Orientation.signs box30251_7_gram24_right 0 0 0 5 (67167443027604) false = box30251_7_gram30_left := by decide +kernel

private def box30251_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram24_right 0 0 0 5 (67167443027604) true).map Grid.toRows)
private def box30251_7_gram30_right : Option (Grid 12) := box30251_7_gram30_rightRows.map Grid.ofRows
private theorem box30251_7_gram30_right_eq : splitChild? row30251Orientation.signs box30251_7_gram24_right 0 0 0 5 (67167443027604) true = box30251_7_gram30_right := by decide +kernel

private def box30251_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram30_left.bind (run row30251Orientation.signs 11 0x21505021215050212150502121505021215050212150))).map Grid.toRows)
private def box30251_7_gram31_run0 : Option (Grid 12) := box30251_7_gram31_run0Rows.map Grid.ofRows
private theorem box30251_7_gram31_run0_eq : (box30251_7_gram30_left.bind (run row30251Orientation.signs 11 0x21505021215050212150502121505021215050212150)) = box30251_7_gram31_run0 := by decide +kernel

private theorem box30251_7_gram31_run : box30251_7_gram30_left.bind (run row30251Orientation.signs 11 0x21505021215050212150502121505021215050212150) = box30251_7_gram31_run0 :=
  box30251_7_gram31_run0_eq

def box30251_7_gram31 : Tree 12 := .close 11 0x21505021215050212150502121505021215050212150
private theorem box30251_7_gram31_checked : box30251_7_gram31.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram30_left = true :=
  Tree.checkToFrom_close_eq box30251_7_gram31_run (by decide +kernel)

private def box30251_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram30_right.bind (run row30251Orientation.signs 2 0x32102150))).map Grid.toRows)
private def box30251_7_gram32_run0 : Option (Grid 12) := box30251_7_gram32_run0Rows.map Grid.ofRows
private theorem box30251_7_gram32_run0_eq : (box30251_7_gram30_right.bind (run row30251Orientation.signs 2 0x32102150)) = box30251_7_gram32_run0 := by decide +kernel

private theorem box30251_7_gram32_run : box30251_7_gram30_right.bind (run row30251Orientation.signs 2 0x32102150) = box30251_7_gram32_run0 :=
  box30251_7_gram32_run0_eq

private def box30251_7_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram32_run0 0 0 3 5 (-44346197587930) false).map Grid.toRows)
private def box30251_7_gram32_left : Option (Grid 12) := box30251_7_gram32_leftRows.map Grid.ofRows
private theorem box30251_7_gram32_left_eq : splitChild? row30251Orientation.signs box30251_7_gram32_run0 0 0 3 5 (-44346197587930) false = box30251_7_gram32_left := by decide +kernel

private def box30251_7_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram32_run0 0 0 3 5 (-44346197587930) true).map Grid.toRows)
private def box30251_7_gram32_right : Option (Grid 12) := box30251_7_gram32_rightRows.map Grid.ofRows
private theorem box30251_7_gram32_right_eq : splitChild? row30251Orientation.signs box30251_7_gram32_run0 0 0 3 5 (-44346197587930) true = box30251_7_gram32_right := by decide +kernel

private def box30251_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram32_left.bind (run row30251Orientation.signs 12 0x7130a120a0513180a120a08380738753a05175a3a8538053))).map Grid.toRows)
private def box30251_7_gram33_run0 : Option (Grid 12) := box30251_7_gram33_run0Rows.map Grid.ofRows
private theorem box30251_7_gram33_run0_eq : (box30251_7_gram32_left.bind (run row30251Orientation.signs 12 0x7130a120a0513180a120a08380738753a05175a3a8538053)) = box30251_7_gram33_run0 := by decide +kernel

private theorem box30251_7_gram33_run : box30251_7_gram32_left.bind (run row30251Orientation.signs 12 0x7130a120a0513180a120a08380738753a05175a3a8538053) = box30251_7_gram33_run0 :=
  box30251_7_gram33_run0_eq

private def box30251_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram33_run0 0 0 3 10 (-137144582048528) false).map Grid.toRows)
private def box30251_7_gram33_left : Option (Grid 12) := box30251_7_gram33_leftRows.map Grid.ofRows
private theorem box30251_7_gram33_left_eq : splitChild? row30251Orientation.signs box30251_7_gram33_run0 0 0 3 10 (-137144582048528) false = box30251_7_gram33_left := by decide +kernel

private def box30251_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram33_run0 0 0 3 10 (-137144582048528) true).map Grid.toRows)
private def box30251_7_gram33_right : Option (Grid 12) := box30251_7_gram33_rightRows.map Grid.ofRows
private theorem box30251_7_gram33_right_eq : splitChild? row30251Orientation.signs box30251_7_gram33_run0 0 0 3 10 (-137144582048528) true = box30251_7_gram33_right := by decide +kernel

private def box30251_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram33_left.bind (run row30251Orientation.signs 29 0x30a5a06550a3a083a67365738063506360a26582a06276817120612060878265a083a673657380737263875332707650725071a5728575a36053))).map Grid.toRows)
private def box30251_7_gram34_run0 : Option (Grid 12) := box30251_7_gram34_run0Rows.map Grid.ofRows
private theorem box30251_7_gram34_run0_eq : (box30251_7_gram33_left.bind (run row30251Orientation.signs 29 0x30a5a06550a3a083a67365738063506360a26582a06276817120612060878265a083a673657380737263875332707650725071a5728575a36053)) = box30251_7_gram34_run0 := by decide +kernel

private theorem box30251_7_gram34_run : box30251_7_gram33_left.bind (run row30251Orientation.signs 29 0x30a5a06550a3a083a67365738063506360a26582a06276817120612060878265a083a673657380737263875332707650725071a5728575a36053) = box30251_7_gram34_run0 :=
  box30251_7_gram34_run0_eq

def box30251_7_gram34 : Tree 12 := .close 29 0x30a5a06550a3a083a67365738063506360a26582a06276817120612060878265a083a673657380737263875332707650725071a5728575a36053
private theorem box30251_7_gram34_checked : box30251_7_gram34.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram33_left = true :=
  Tree.checkToFrom_close_eq box30251_7_gram34_run (by decide +kernel)

private def box30251_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram33_right.bind (run row30251Orientation.signs 14 0x753232707230321031a572a332707250a120321031a5728575a3a083))).map Grid.toRows)
private def box30251_7_gram35_run0 : Option (Grid 12) := box30251_7_gram35_run0Rows.map Grid.ofRows
private theorem box30251_7_gram35_run0_eq : (box30251_7_gram33_right.bind (run row30251Orientation.signs 14 0x753232707230321031a572a332707250a120321031a5728575a3a083)) = box30251_7_gram35_run0 := by decide +kernel

private theorem box30251_7_gram35_run : box30251_7_gram33_right.bind (run row30251Orientation.signs 14 0x753232707230321031a572a332707250a120321031a5728575a3a083) = box30251_7_gram35_run0 :=
  box30251_7_gram35_run0_eq

def box30251_7_gram35 : Tree 12 := .close 14 0x753232707230321031a572a332707250a120321031a5728575a3a083
private theorem box30251_7_gram35_checked : box30251_7_gram35.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram33_right = true :=
  Tree.checkToFrom_close_eq box30251_7_gram35_run (by decide +kernel)

def box30251_7_gram33 : Tree 12 := .split 12 0x7130a120a0513180a120a08380738753a05175a3a8538053 3 10 (-137144582048528) box30251_7_gram34 box30251_7_gram35
private theorem box30251_7_gram33_checked : box30251_7_gram33.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram32_left = true :=
  Tree.checkToFrom_split_eq box30251_7_gram33_run box30251_7_gram33_left_eq box30251_7_gram33_right_eq box30251_7_gram34_checked box30251_7_gram35_checked

private def box30251_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram32_right.bind (run row30251Orientation.signs 32 0x60a5a065a083a6736573806350637653605360a26582a0517650a1208265a083a6736573806360a27650a08380636053658260528265a6736573a05176b875a3a85387538053))).map Grid.toRows)
private def box30251_7_gram36_run0 : Option (Grid 12) := box30251_7_gram36_run0Rows.map Grid.ofRows
private theorem box30251_7_gram36_run0_eq : (box30251_7_gram32_right.bind (run row30251Orientation.signs 32 0x60a5a065a083a6736573806350637653605360a26582a0517650a1208265a083a6736573806360a27650a08380636053658260528265a6736573a05176b875a3a85387538053)) = box30251_7_gram36_run0 := by decide +kernel

private def box30251_7_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram36_run0.bind (run row30251Orientation.signs 3 0x60a5a065a083))).map Grid.toRows)
private def box30251_7_gram36_run32 : Option (Grid 12) := box30251_7_gram36_run32Rows.map Grid.ofRows
private theorem box30251_7_gram36_run32_eq : (box30251_7_gram36_run0.bind (run row30251Orientation.signs 3 0x60a5a065a083)) = box30251_7_gram36_run32 := by decide +kernel

private theorem box30251_7_gram36_run : box30251_7_gram32_right.bind (run row30251Orientation.signs 35 0x60a5a065a083a6736573806350637653605360a26582a0517650a1208265a083a6736573806360a27650a08380636053658260528265a6736573a05176b875a3a85387538053) = box30251_7_gram36_run32 :=
  run_from_eq row30251Orientation.signs 32 3 0x60a5a065a083a6736573806350637653605360a26582a0517650a1208265a083a6736573806360a27650a08380636053658260528265a6736573a05176b875a3a85387538053 box30251_7_gram36_run0_eq (box30251_7_gram36_run32_eq)

def box30251_7_gram36 : Tree 12 := .close 35 0x60a5a065a083a6736573806350637653605360a26582a0517650a1208265a083a6736573806360a27650a08380636053658260528265a6736573a05176b875a3a85387538053
private theorem box30251_7_gram36_checked : box30251_7_gram36.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram32_right = true :=
  Tree.checkToFrom_close_eq box30251_7_gram36_run (by decide +kernel)

def box30251_7_gram32 : Tree 12 := .split 2 0x32102150 3 5 (-44346197587930) box30251_7_gram33 box30251_7_gram36
private theorem box30251_7_gram32_checked : box30251_7_gram32.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram30_right = true :=
  Tree.checkToFrom_split_eq box30251_7_gram32_run box30251_7_gram32_left_eq box30251_7_gram32_right_eq box30251_7_gram33_checked box30251_7_gram36_checked

def box30251_7_gram30 : Tree 12 := .split 0 0x0 0 5 (67167443027604) box30251_7_gram31 box30251_7_gram32
private theorem box30251_7_gram30_checked : box30251_7_gram30.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram24_right = true :=
  Tree.checkToFrom_split_eq box30251_7_gram30_run box30251_7_gram30_left_eq box30251_7_gram30_right_eq box30251_7_gram31_checked box30251_7_gram32_checked

def box30251_7_gram24 : Tree 12 := .split 0 0x0 3 10 (-160344178163677) box30251_7_gram25 box30251_7_gram30
private theorem box30251_7_gram24_checked : box30251_7_gram24.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box30251_7_gram24_run box30251_7_gram24_left_eq box30251_7_gram24_right_eq box30251_7_gram25_checked box30251_7_gram30_checked

def box30251_7_gram12 : Tree 12 := .split 0 0x0 3 5 (-67545793703079) box30251_7_gram13 box30251_7_gram24
private theorem box30251_7_gram12_checked : box30251_7_gram12.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram11_left = true :=
  Tree.checkToFrom_split_eq box30251_7_gram12_run box30251_7_gram12_left_eq box30251_7_gram12_right_eq box30251_7_gram13_checked box30251_7_gram24_checked

private def box30251_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram11_right.bind (run row30251Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30251_7_gram37_run0 : Option (Grid 12) := box30251_7_gram37_run0Rows.map Grid.ofRows
private theorem box30251_7_gram37_run0_eq : (box30251_7_gram11_right.bind (run row30251Orientation.signs 1 0x6052)) = box30251_7_gram37_run0 := by decide +kernel

private theorem box30251_7_gram37_run : box30251_7_gram11_right.bind (run row30251Orientation.signs 1 0x6052) = box30251_7_gram37_run0 :=
  box30251_7_gram37_run0_eq

private def box30251_7_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram37_run0 0 0 3 5 (-67545793703079) false).map Grid.toRows)
private def box30251_7_gram37_left : Option (Grid 12) := box30251_7_gram37_leftRows.map Grid.ofRows
private theorem box30251_7_gram37_left_eq : splitChild? row30251Orientation.signs box30251_7_gram37_run0 0 0 3 5 (-67545793703079) false = box30251_7_gram37_left := by decide +kernel

private def box30251_7_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram37_run0 0 0 3 5 (-67545793703079) true).map Grid.toRows)
private def box30251_7_gram37_right : Option (Grid 12) := box30251_7_gram37_rightRows.map Grid.ofRows
private theorem box30251_7_gram37_right_eq : splitChild? row30251Orientation.signs box30251_7_gram37_run0 0 0 3 5 (-67545793703079) true = box30251_7_gram37_right := by decide +kernel

private def box30251_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram37_left.bind (run row30251Orientation.signs 4 0x53a7753053a77530))).map Grid.toRows)
private def box30251_7_gram38_run0 : Option (Grid 12) := box30251_7_gram38_run0Rows.map Grid.ofRows
private theorem box30251_7_gram38_run0_eq : (box30251_7_gram37_left.bind (run row30251Orientation.signs 4 0x53a7753053a77530)) = box30251_7_gram38_run0 := by decide +kernel

private theorem box30251_7_gram38_run : box30251_7_gram37_left.bind (run row30251Orientation.signs 4 0x53a7753053a77530) = box30251_7_gram38_run0 :=
  box30251_7_gram38_run0_eq

def box30251_7_gram38 : Tree 12 := .close 4 0x53a7753053a77530
private theorem box30251_7_gram38_checked : box30251_7_gram38.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram37_left = true :=
  Tree.checkToFrom_close_eq box30251_7_gram38_run (by decide +kernel)

private def box30251_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram37_right.bind (run row30251Orientation.signs 2 0x80536053))).map Grid.toRows)
private def box30251_7_gram39_run0 : Option (Grid 12) := box30251_7_gram39_run0Rows.map Grid.ofRows
private theorem box30251_7_gram39_run0_eq : (box30251_7_gram37_right.bind (run row30251Orientation.signs 2 0x80536053)) = box30251_7_gram39_run0 := by decide +kernel

private theorem box30251_7_gram39_run : box30251_7_gram37_right.bind (run row30251Orientation.signs 2 0x80536053) = box30251_7_gram39_run0 :=
  box30251_7_gram39_run0_eq

private def box30251_7_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram39_run0 0 0 3 10 (-160344178163677) false).map Grid.toRows)
private def box30251_7_gram39_left : Option (Grid 12) := box30251_7_gram39_leftRows.map Grid.ofRows
private theorem box30251_7_gram39_left_eq : splitChild? row30251Orientation.signs box30251_7_gram39_run0 0 0 3 10 (-160344178163677) false = box30251_7_gram39_left := by decide +kernel

private def box30251_7_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram39_run0 0 0 3 10 (-160344178163677) true).map Grid.toRows)
private def box30251_7_gram39_right : Option (Grid 12) := box30251_7_gram39_rightRows.map Grid.ofRows
private theorem box30251_7_gram39_right_eq : splitChild? row30251Orientation.signs box30251_7_gram39_run0 0 0 3 10 (-160344178163677) true = box30251_7_gram39_right := by decide +kernel

private def box30251_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram39_left.bind (run row30251Orientation.signs 9 0x71308753318053a775837183807387a3a853))).map Grid.toRows)
private def box30251_7_gram40_run0 : Option (Grid 12) := box30251_7_gram40_run0Rows.map Grid.ofRows
private theorem box30251_7_gram40_run0_eq : (box30251_7_gram39_left.bind (run row30251Orientation.signs 9 0x71308753318053a775837183807387a3a853)) = box30251_7_gram40_run0 := by decide +kernel

private theorem box30251_7_gram40_run : box30251_7_gram39_left.bind (run row30251Orientation.signs 9 0x71308753318053a775837183807387a3a853) = box30251_7_gram40_run0 :=
  box30251_7_gram40_run0_eq

private def box30251_7_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram40_run0 0 0 0 5 (149407913792832) false).map Grid.toRows)
private def box30251_7_gram40_left : Option (Grid 12) := box30251_7_gram40_leftRows.map Grid.ofRows
private theorem box30251_7_gram40_left_eq : splitChild? row30251Orientation.signs box30251_7_gram40_run0 0 0 0 5 (149407913792832) false = box30251_7_gram40_left := by decide +kernel

private def box30251_7_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram40_run0 0 0 0 5 (149407913792832) true).map Grid.toRows)
private def box30251_7_gram40_right : Option (Grid 12) := box30251_7_gram40_rightRows.map Grid.ofRows
private theorem box30251_7_gram40_right_eq : splitChild? row30251Orientation.signs box30251_7_gram40_run0 0 0 0 5 (149407913792832) true = box30251_7_gram40_right := by decide +kernel

private def box30251_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram40_left.bind (run row30251Orientation.signs 17 0x815080a6a06360a2a620a086a673768060a2a051a186a67376816120615360532150))).map Grid.toRows)
private def box30251_7_gram41_run0 : Option (Grid 12) := box30251_7_gram41_run0Rows.map Grid.ofRows
private theorem box30251_7_gram41_run0_eq : (box30251_7_gram40_left.bind (run row30251Orientation.signs 17 0x815080a6a06360a2a620a086a673768060a2a051a186a67376816120615360532150)) = box30251_7_gram41_run0 := by decide +kernel

private theorem box30251_7_gram41_run : box30251_7_gram40_left.bind (run row30251Orientation.signs 17 0x815080a6a06360a2a620a086a673768060a2a051a186a67376816120615360532150) = box30251_7_gram41_run0 :=
  box30251_7_gram41_run0_eq

def box30251_7_gram41 : Tree 12 := .close 17 0x815080a6a06360a2a620a086a673768060a2a051a186a67376816120615360532150
private theorem box30251_7_gram41_checked : box30251_7_gram41.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram40_left = true :=
  Tree.checkToFrom_close_eq box30251_7_gram41_run (by decide +kernel)

private def box30251_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram40_right.bind (run row30251Orientation.signs 1 0x8150))).map Grid.toRows)
private def box30251_7_gram42_run0 : Option (Grid 12) := box30251_7_gram42_run0Rows.map Grid.ofRows
private theorem box30251_7_gram42_run0_eq : (box30251_7_gram40_right.bind (run row30251Orientation.signs 1 0x8150)) = box30251_7_gram42_run0 := by decide +kernel

private theorem box30251_7_gram42_run : box30251_7_gram40_right.bind (run row30251Orientation.signs 1 0x8150) = box30251_7_gram42_run0 :=
  box30251_7_gram42_run0_eq

def box30251_7_gram42 : Tree 12 := .close 1 0x8150
private theorem box30251_7_gram42_checked : box30251_7_gram42.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram40_right = true :=
  Tree.checkToFrom_close_eq box30251_7_gram42_run (by decide +kernel)

def box30251_7_gram40 : Tree 12 := .split 9 0x71308753318053a775837183807387a3a853 0 5 (149407913792832) box30251_7_gram41 box30251_7_gram42
private theorem box30251_7_gram40_checked : box30251_7_gram40.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram39_left = true :=
  Tree.checkToFrom_split_eq box30251_7_gram40_run box30251_7_gram40_left_eq box30251_7_gram40_right_eq box30251_7_gram41_checked box30251_7_gram42_checked

private def box30251_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram39_right.bind (run row30251Orientation.signs 26 0x60a5a685a083a873a6738063506360536052876065206573506360a27680a083a063806360536052a6736573768087a375a3a853))).map Grid.toRows)
private def box30251_7_gram43_run0 : Option (Grid 12) := box30251_7_gram43_run0Rows.map Grid.ofRows
private theorem box30251_7_gram43_run0_eq : (box30251_7_gram39_right.bind (run row30251Orientation.signs 26 0x60a5a685a083a873a6738063506360536052876065206573506360a27680a083a063806360536052a6736573768087a375a3a853)) = box30251_7_gram43_run0 := by decide +kernel

private theorem box30251_7_gram43_run : box30251_7_gram39_right.bind (run row30251Orientation.signs 26 0x60a5a685a083a873a6738063506360536052876065206573506360a27680a083a063806360536052a6736573768087a375a3a853) = box30251_7_gram43_run0 :=
  box30251_7_gram43_run0_eq

def box30251_7_gram43 : Tree 12 := .close 26 0x60a5a685a083a873a6738063506360536052876065206573506360a27680a083a063806360536052a6736573768087a375a3a853
private theorem box30251_7_gram43_checked : box30251_7_gram43.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram39_right = true :=
  Tree.checkToFrom_close_eq box30251_7_gram43_run (by decide +kernel)

def box30251_7_gram39 : Tree 12 := .split 2 0x80536053 3 10 (-160344178163677) box30251_7_gram40 box30251_7_gram43
private theorem box30251_7_gram39_checked : box30251_7_gram39.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram37_right = true :=
  Tree.checkToFrom_split_eq box30251_7_gram39_run box30251_7_gram39_left_eq box30251_7_gram39_right_eq box30251_7_gram40_checked box30251_7_gram43_checked

def box30251_7_gram37 : Tree 12 := .split 1 0x6052 3 5 (-67545793703079) box30251_7_gram38 box30251_7_gram39
private theorem box30251_7_gram37_checked : box30251_7_gram37.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram11_right = true :=
  Tree.checkToFrom_split_eq box30251_7_gram37_run box30251_7_gram37_left_eq box30251_7_gram37_right_eq box30251_7_gram38_checked box30251_7_gram39_checked

def box30251_7_gram11 : Tree 12 := .split 0 0x0 0 5 (113188284582429) box30251_7_gram12 box30251_7_gram37
private theorem box30251_7_gram11_checked : box30251_7_gram11.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram10_left = true :=
  Tree.checkToFrom_split_eq box30251_7_gram11_run box30251_7_gram11_left_eq box30251_7_gram11_right_eq box30251_7_gram12_checked box30251_7_gram37_checked

private def box30251_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram10_right.bind (run row30251Orientation.signs 2 0xa673a073))).map Grid.toRows)
private def box30251_7_gram44_run0 : Option (Grid 12) := box30251_7_gram44_run0Rows.map Grid.ofRows
private theorem box30251_7_gram44_run0_eq : (box30251_7_gram10_right.bind (run row30251Orientation.signs 2 0xa673a073)) = box30251_7_gram44_run0 := by decide +kernel

private theorem box30251_7_gram44_run : box30251_7_gram10_right.bind (run row30251Orientation.signs 2 0xa673a073) = box30251_7_gram44_run0 :=
  box30251_7_gram44_run0_eq

private def box30251_7_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram44_run0 0 0 0 5 (113188284582429) false).map Grid.toRows)
private def box30251_7_gram44_left : Option (Grid 12) := box30251_7_gram44_leftRows.map Grid.ofRows
private theorem box30251_7_gram44_left_eq : splitChild? row30251Orientation.signs box30251_7_gram44_run0 0 0 0 5 (113188284582429) false = box30251_7_gram44_left := by decide +kernel

private def box30251_7_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram44_run0 0 0 0 5 (113188284582429) true).map Grid.toRows)
private def box30251_7_gram44_right : Option (Grid 12) := box30251_7_gram44_rightRows.map Grid.ofRows
private theorem box30251_7_gram44_right_eq : splitChild? row30251Orientation.signs box30251_7_gram44_run0 0 0 0 5 (113188284582429) true = box30251_7_gram44_right := by decide +kernel

private def box30251_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram44_left.bind (run row30251Orientation.signs 2 0xa0522150))).map Grid.toRows)
private def box30251_7_gram45_run0 : Option (Grid 12) := box30251_7_gram45_run0Rows.map Grid.ofRows
private theorem box30251_7_gram45_run0_eq : (box30251_7_gram44_left.bind (run row30251Orientation.signs 2 0xa0522150)) = box30251_7_gram45_run0 := by decide +kernel

private theorem box30251_7_gram45_run : box30251_7_gram44_left.bind (run row30251Orientation.signs 2 0xa0522150) = box30251_7_gram45_run0 :=
  box30251_7_gram45_run0_eq

private def box30251_7_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram45_run0 0 0 3 5 (-67545793703079) false).map Grid.toRows)
private def box30251_7_gram45_left : Option (Grid 12) := box30251_7_gram45_leftRows.map Grid.ofRows
private theorem box30251_7_gram45_left_eq : splitChild? row30251Orientation.signs box30251_7_gram45_run0 0 0 3 5 (-67545793703079) false = box30251_7_gram45_left := by decide +kernel

private def box30251_7_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram45_run0 0 0 3 5 (-67545793703079) true).map Grid.toRows)
private def box30251_7_gram45_right : Option (Grid 12) := box30251_7_gram45_rightRows.map Grid.ofRows
private theorem box30251_7_gram45_right_eq : splitChild? row30251Orientation.signs box30251_7_gram45_run0 0 0 3 5 (-67545793703079) true = box30251_7_gram45_right := by decide +kernel

private def box30251_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram45_left.bind (run row30251Orientation.signs 1 0x6153))).map Grid.toRows)
private def box30251_7_gram46_run0 : Option (Grid 12) := box30251_7_gram46_run0Rows.map Grid.ofRows
private theorem box30251_7_gram46_run0_eq : (box30251_7_gram45_left.bind (run row30251Orientation.signs 1 0x6153)) = box30251_7_gram46_run0 := by decide +kernel

private theorem box30251_7_gram46_run : box30251_7_gram45_left.bind (run row30251Orientation.signs 1 0x6153) = box30251_7_gram46_run0 :=
  box30251_7_gram46_run0_eq

private def box30251_7_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram46_run0 0 0 3 10 (-67545793703079) false).map Grid.toRows)
private def box30251_7_gram46_left : Option (Grid 12) := box30251_7_gram46_leftRows.map Grid.ofRows
private theorem box30251_7_gram46_left_eq : splitChild? row30251Orientation.signs box30251_7_gram46_run0 0 0 3 10 (-67545793703079) false = box30251_7_gram46_left := by decide +kernel

private def box30251_7_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram46_run0 0 0 3 10 (-67545793703079) true).map Grid.toRows)
private def box30251_7_gram46_right : Option (Grid 12) := box30251_7_gram46_rightRows.map Grid.ofRows
private theorem box30251_7_gram46_right_eq : splitChild? row30251Orientation.signs box30251_7_gram46_run0 0 0 3 10 (-67545793703079) true = box30251_7_gram46_right := by decide +kernel

private def box30251_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram46_left.bind (run row30251Orientation.signs 8 0xa852a652658282a587a375a3a673a853))).map Grid.toRows)
private def box30251_7_gram47_run0 : Option (Grid 12) := box30251_7_gram47_run0Rows.map Grid.ofRows
private theorem box30251_7_gram47_run0_eq : (box30251_7_gram46_left.bind (run row30251Orientation.signs 8 0xa852a652658282a587a375a3a673a853)) = box30251_7_gram47_run0 := by decide +kernel

private theorem box30251_7_gram47_run : box30251_7_gram46_left.bind (run row30251Orientation.signs 8 0xa852a652658282a587a375a3a673a853) = box30251_7_gram47_run0 :=
  box30251_7_gram47_run0_eq

private def box30251_7_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram47_run0 0 0 0 5 (67167443027604) false).map Grid.toRows)
private def box30251_7_gram47_left : Option (Grid 12) := box30251_7_gram47_leftRows.map Grid.ofRows
private theorem box30251_7_gram47_left_eq : splitChild? row30251Orientation.signs box30251_7_gram47_run0 0 0 0 5 (67167443027604) false = box30251_7_gram47_left := by decide +kernel

private def box30251_7_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram47_run0 0 0 0 5 (67167443027604) true).map Grid.toRows)
private def box30251_7_gram47_right : Option (Grid 12) := box30251_7_gram47_rightRows.map Grid.ofRows
private theorem box30251_7_gram47_right_eq : splitChild? row30251Orientation.signs box30251_7_gram47_run0 0 0 0 5 (67167443027604) true = box30251_7_gram47_right := by decide +kernel

private def box30251_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram47_left.bind (run row30251Orientation.signs 15 0x807580a37583a083a873875387a075a0873080a3a053a052802150212150))).map Grid.toRows)
private def box30251_7_gram48_run0 : Option (Grid 12) := box30251_7_gram48_run0Rows.map Grid.ofRows
private theorem box30251_7_gram48_run0_eq : (box30251_7_gram47_left.bind (run row30251Orientation.signs 15 0x807580a37583a083a873875387a075a0873080a3a053a052802150212150)) = box30251_7_gram48_run0 := by decide +kernel

private theorem box30251_7_gram48_run : box30251_7_gram47_left.bind (run row30251Orientation.signs 15 0x807580a37583a083a873875387a075a0873080a3a053a052802150212150) = box30251_7_gram48_run0 :=
  box30251_7_gram48_run0_eq

def box30251_7_gram48 : Tree 12 := .close 15 0x807580a37583a083a873875387a075a0873080a3a053a052802150212150
private theorem box30251_7_gram48_checked : box30251_7_gram48.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram47_left = true :=
  Tree.checkToFrom_close_eq box30251_7_gram48_run (by decide +kernel)

private def box30251_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram47_right.bind (run row30251Orientation.signs 22 0x70a57583a083a873a062603287a0a8508730321031a580a3a062a186a673768080a380a5a051a18661206053))).map Grid.toRows)
private def box30251_7_gram49_run0 : Option (Grid 12) := box30251_7_gram49_run0Rows.map Grid.ofRows
private theorem box30251_7_gram49_run0_eq : (box30251_7_gram47_right.bind (run row30251Orientation.signs 22 0x70a57583a083a873a062603287a0a8508730321031a580a3a062a186a673768080a380a5a051a18661206053)) = box30251_7_gram49_run0 := by decide +kernel

private theorem box30251_7_gram49_run : box30251_7_gram47_right.bind (run row30251Orientation.signs 22 0x70a57583a083a873a062603287a0a8508730321031a580a3a062a186a673768080a380a5a051a18661206053) = box30251_7_gram49_run0 :=
  box30251_7_gram49_run0_eq

def box30251_7_gram49 : Tree 12 := .close 22 0x70a57583a083a873a062603287a0a8508730321031a580a3a062a186a673768080a380a5a051a18661206053
private theorem box30251_7_gram49_checked : box30251_7_gram49.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram47_right = true :=
  Tree.checkToFrom_close_eq box30251_7_gram49_run (by decide +kernel)

def box30251_7_gram47 : Tree 12 := .split 8 0xa852a652658282a587a375a3a673a853 0 5 (67167443027604) box30251_7_gram48 box30251_7_gram49
private theorem box30251_7_gram47_checked : box30251_7_gram47.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram46_left = true :=
  Tree.checkToFrom_split_eq box30251_7_gram47_run box30251_7_gram47_left_eq box30251_7_gram47_right_eq box30251_7_gram48_checked box30251_7_gram49_checked

private def box30251_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram46_right.bind (run row30251Orientation.signs 32 0x70a5758350a1a05187a08730a12080a380a250a2a051a06350a2a620a063a6526531613031a5a186a852a6523180613031a5a285826580a265826032a12082a532a5a285a673a073a853))).map Grid.toRows)
private def box30251_7_gram50_run0 : Option (Grid 12) := box30251_7_gram50_run0Rows.map Grid.ofRows
private theorem box30251_7_gram50_run0_eq : (box30251_7_gram46_right.bind (run row30251Orientation.signs 32 0x70a5758350a1a05187a08730a12080a380a250a2a051a06350a2a620a063a6526531613031a5a186a852a6523180613031a5a285826580a265826032a12082a532a5a285a673a073a853)) = box30251_7_gram50_run0 := by decide +kernel

private def box30251_7_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram50_run0.bind (run row30251Orientation.signs 5 0x70a5758350a1a05187a0))).map Grid.toRows)
private def box30251_7_gram50_run32 : Option (Grid 12) := box30251_7_gram50_run32Rows.map Grid.ofRows
private theorem box30251_7_gram50_run32_eq : (box30251_7_gram50_run0.bind (run row30251Orientation.signs 5 0x70a5758350a1a05187a0)) = box30251_7_gram50_run32 := by decide +kernel

private theorem box30251_7_gram50_run : box30251_7_gram46_right.bind (run row30251Orientation.signs 37 0x70a5758350a1a05187a08730a12080a380a250a2a051a06350a2a620a063a6526531613031a5a186a852a6523180613031a5a285826580a265826032a12082a532a5a285a673a073a853) = box30251_7_gram50_run32 :=
  run_from_eq row30251Orientation.signs 32 5 0x70a5758350a1a05187a08730a12080a380a250a2a051a06350a2a620a063a6526531613031a5a186a852a6523180613031a5a285826580a265826032a12082a532a5a285a673a073a853 box30251_7_gram50_run0_eq (box30251_7_gram50_run32_eq)

def box30251_7_gram50 : Tree 12 := .close 37 0x70a5758350a1a05187a08730a12080a380a250a2a051a06350a2a620a063a6526531613031a5a186a852a6523180613031a5a285826580a265826032a12082a532a5a285a673a073a853
private theorem box30251_7_gram50_checked : box30251_7_gram50.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram46_right = true :=
  Tree.checkToFrom_close_eq box30251_7_gram50_run (by decide +kernel)

def box30251_7_gram46 : Tree 12 := .split 1 0x6153 3 10 (-67545793703079) box30251_7_gram47 box30251_7_gram50
private theorem box30251_7_gram46_checked : box30251_7_gram46.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram45_left = true :=
  Tree.checkToFrom_split_eq box30251_7_gram46_run box30251_7_gram46_left_eq box30251_7_gram46_right_eq box30251_7_gram47_checked box30251_7_gram50_checked

private theorem box30251_7_gram51_run : box30251_7_gram45_right.bind (run row30251Orientation.signs 0 0x0) = box30251_7_gram45_right :=
  run_from_zero row30251Orientation.signs 0 box30251_7_gram45_right

private def box30251_7_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram45_right 0 0 3 10 (-67545793703079) false).map Grid.toRows)
private def box30251_7_gram51_left : Option (Grid 12) := box30251_7_gram51_leftRows.map Grid.ofRows
private theorem box30251_7_gram51_left_eq : splitChild? row30251Orientation.signs box30251_7_gram45_right 0 0 3 10 (-67545793703079) false = box30251_7_gram51_left := by decide +kernel

private def box30251_7_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram45_right 0 0 3 10 (-67545793703079) true).map Grid.toRows)
private def box30251_7_gram51_right : Option (Grid 12) := box30251_7_gram51_rightRows.map Grid.ofRows
private theorem box30251_7_gram51_right_eq : splitChild? row30251Orientation.signs box30251_7_gram45_right 0 0 3 10 (-67545793703079) true = box30251_7_gram51_right := by decide +kernel

private def box30251_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram51_left.bind (run row30251Orientation.signs 1 0xa853))).map Grid.toRows)
private def box30251_7_gram52_run0 : Option (Grid 12) := box30251_7_gram52_run0Rows.map Grid.ofRows
private theorem box30251_7_gram52_run0_eq : (box30251_7_gram51_left.bind (run row30251Orientation.signs 1 0xa853)) = box30251_7_gram52_run0 := by decide +kernel

private theorem box30251_7_gram52_run : box30251_7_gram51_left.bind (run row30251Orientation.signs 1 0xa853) = box30251_7_gram52_run0 :=
  box30251_7_gram52_run0_eq

private def box30251_7_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram52_run0 0 0 0 5 (67167443027604) false).map Grid.toRows)
private def box30251_7_gram52_left : Option (Grid 12) := box30251_7_gram52_leftRows.map Grid.ofRows
private theorem box30251_7_gram52_left_eq : splitChild? row30251Orientation.signs box30251_7_gram52_run0 0 0 0 5 (67167443027604) false = box30251_7_gram52_left := by decide +kernel

private def box30251_7_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram52_run0 0 0 0 5 (67167443027604) true).map Grid.toRows)
private def box30251_7_gram52_right : Option (Grid 12) := box30251_7_gram52_rightRows.map Grid.ofRows
private theorem box30251_7_gram52_right_eq : splitChild? row30251Orientation.signs box30251_7_gram52_run0 0 0 0 5 (67167443027604) true = box30251_7_gram52_right := by decide +kernel

private def box30251_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram52_left.bind (run row30251Orientation.signs 13 0x653065206032502132a021503210a083a0538053a05250212150))).map Grid.toRows)
private def box30251_7_gram53_run0 : Option (Grid 12) := box30251_7_gram53_run0Rows.map Grid.ofRows
private theorem box30251_7_gram53_run0_eq : (box30251_7_gram52_left.bind (run row30251Orientation.signs 13 0x653065206032502132a021503210a083a0538053a05250212150)) = box30251_7_gram53_run0 := by decide +kernel

private theorem box30251_7_gram53_run : box30251_7_gram52_left.bind (run row30251Orientation.signs 13 0x653065206032502132a021503210a083a0538053a05250212150) = box30251_7_gram53_run0 :=
  box30251_7_gram53_run0_eq

def box30251_7_gram53 : Tree 12 := .close 13 0x653065206032502132a021503210a083a0538053a05250212150
private theorem box30251_7_gram53_checked : box30251_7_gram53.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram52_left = true :=
  Tree.checkToFrom_close_eq box30251_7_gram53_run (by decide +kernel)

private def box30251_7_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram52_right.bind (run row30251Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30251_7_gram54_run0 : Option (Grid 12) := box30251_7_gram54_run0Rows.map Grid.ofRows
private theorem box30251_7_gram54_run0_eq : (box30251_7_gram52_right.bind (run row30251Orientation.signs 1 0x2150)) = box30251_7_gram54_run0 := by decide +kernel

private theorem box30251_7_gram54_run : box30251_7_gram52_right.bind (run row30251Orientation.signs 1 0x2150) = box30251_7_gram54_run0 :=
  box30251_7_gram54_run0_eq

private def box30251_7_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram54_run0 0 0 3 5 (-44346197587930) false).map Grid.toRows)
private def box30251_7_gram54_left : Option (Grid 12) := box30251_7_gram54_leftRows.map Grid.ofRows
private theorem box30251_7_gram54_left_eq : splitChild? row30251Orientation.signs box30251_7_gram54_run0 0 0 3 5 (-44346197587930) false = box30251_7_gram54_left := by decide +kernel

private def box30251_7_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram54_run0 0 0 3 5 (-44346197587930) true).map Grid.toRows)
private def box30251_7_gram54_right : Option (Grid 12) := box30251_7_gram54_rightRows.map Grid.ofRows
private theorem box30251_7_gram54_right_eq : splitChild? row30251Orientation.signs box30251_7_gram54_run0 0 0 3 5 (-44346197587930) true = box30251_7_gram54_right := by decide +kernel

private def box30251_7_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram54_left.bind (run row30251Orientation.signs 20 0x80a780a3a0626032a051a120321031a5a083a67380738753a051a12076b875a3a083a85387538053))).map Grid.toRows)
private def box30251_7_gram55_run0 : Option (Grid 12) := box30251_7_gram55_run0Rows.map Grid.ofRows
private theorem box30251_7_gram55_run0_eq : (box30251_7_gram54_left.bind (run row30251Orientation.signs 20 0x80a780a3a0626032a051a120321031a5a083a67380738753a051a12076b875a3a083a85387538053)) = box30251_7_gram55_run0 := by decide +kernel

private theorem box30251_7_gram55_run : box30251_7_gram54_left.bind (run row30251Orientation.signs 20 0x80a780a3a0626032a051a120321031a5a083a67380738753a051a12076b875a3a083a85387538053) = box30251_7_gram55_run0 :=
  box30251_7_gram55_run0_eq

def box30251_7_gram55 : Tree 12 := .close 20 0x80a780a3a0626032a051a120321031a5a083a67380738753a051a12076b875a3a083a85387538053
private theorem box30251_7_gram55_checked : box30251_7_gram55.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram54_left = true :=
  Tree.checkToFrom_close_eq box30251_7_gram55_run (by decide +kernel)

private def box30251_7_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram54_right.bind (run row30251Orientation.signs 16 0xa62060a2a06260526032321031a5a6736573a12076b875a3a083a85387538053))).map Grid.toRows)
private def box30251_7_gram56_run0 : Option (Grid 12) := box30251_7_gram56_run0Rows.map Grid.ofRows
private theorem box30251_7_gram56_run0_eq : (box30251_7_gram54_right.bind (run row30251Orientation.signs 16 0xa62060a2a06260526032321031a5a6736573a12076b875a3a083a85387538053)) = box30251_7_gram56_run0 := by decide +kernel

private theorem box30251_7_gram56_run : box30251_7_gram54_right.bind (run row30251Orientation.signs 16 0xa62060a2a06260526032321031a5a6736573a12076b875a3a083a85387538053) = box30251_7_gram56_run0 :=
  box30251_7_gram56_run0_eq

def box30251_7_gram56 : Tree 12 := .close 16 0xa62060a2a06260526032321031a5a6736573a12076b875a3a083a85387538053
private theorem box30251_7_gram56_checked : box30251_7_gram56.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram54_right = true :=
  Tree.checkToFrom_close_eq box30251_7_gram56_run (by decide +kernel)

def box30251_7_gram54 : Tree 12 := .split 1 0x2150 3 5 (-44346197587930) box30251_7_gram55 box30251_7_gram56
private theorem box30251_7_gram54_checked : box30251_7_gram54.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram52_right = true :=
  Tree.checkToFrom_split_eq box30251_7_gram54_run box30251_7_gram54_left_eq box30251_7_gram54_right_eq box30251_7_gram55_checked box30251_7_gram56_checked

def box30251_7_gram52 : Tree 12 := .split 1 0xa853 0 5 (67167443027604) box30251_7_gram53 box30251_7_gram54
private theorem box30251_7_gram52_checked : box30251_7_gram52.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram51_left = true :=
  Tree.checkToFrom_split_eq box30251_7_gram52_run box30251_7_gram52_left_eq box30251_7_gram52_right_eq box30251_7_gram53_checked box30251_7_gram54_checked

private def box30251_7_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram51_right.bind (run row30251Orientation.signs 6 0x63206032321031a5a120a073))).map Grid.toRows)
private def box30251_7_gram57_run0 : Option (Grid 12) := box30251_7_gram57_run0Rows.map Grid.ofRows
private theorem box30251_7_gram57_run0_eq : (box30251_7_gram51_right.bind (run row30251Orientation.signs 6 0x63206032321031a5a120a073)) = box30251_7_gram57_run0 := by decide +kernel

private theorem box30251_7_gram57_run : box30251_7_gram51_right.bind (run row30251Orientation.signs 6 0x63206032321031a5a120a073) = box30251_7_gram57_run0 :=
  box30251_7_gram57_run0_eq

def box30251_7_gram57 : Tree 12 := .close 6 0x63206032321031a5a120a073
private theorem box30251_7_gram57_checked : box30251_7_gram57.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram51_right = true :=
  Tree.checkToFrom_close_eq box30251_7_gram57_run (by decide +kernel)

def box30251_7_gram51 : Tree 12 := .split 0 0x0 3 10 (-67545793703079) box30251_7_gram52 box30251_7_gram57
private theorem box30251_7_gram51_checked : box30251_7_gram51.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram45_right = true :=
  Tree.checkToFrom_split_eq box30251_7_gram51_run box30251_7_gram51_left_eq box30251_7_gram51_right_eq box30251_7_gram52_checked box30251_7_gram57_checked

def box30251_7_gram45 : Tree 12 := .split 2 0xa0522150 3 5 (-67545793703079) box30251_7_gram46 box30251_7_gram51
private theorem box30251_7_gram45_checked : box30251_7_gram45.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram44_left = true :=
  Tree.checkToFrom_split_eq box30251_7_gram45_run box30251_7_gram45_left_eq box30251_7_gram45_right_eq box30251_7_gram46_checked box30251_7_gram51_checked

private def box30251_7_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram44_right.bind (run row30251Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30251_7_gram58_run0 : Option (Grid 12) := box30251_7_gram58_run0Rows.map Grid.ofRows
private theorem box30251_7_gram58_run0_eq : (box30251_7_gram44_right.bind (run row30251Orientation.signs 1 0x6052)) = box30251_7_gram58_run0 := by decide +kernel

private theorem box30251_7_gram58_run : box30251_7_gram44_right.bind (run row30251Orientation.signs 1 0x6052) = box30251_7_gram58_run0 :=
  box30251_7_gram58_run0_eq

private def box30251_7_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram58_run0 0 0 3 5 (-67545793703079) false).map Grid.toRows)
private def box30251_7_gram58_left : Option (Grid 12) := box30251_7_gram58_leftRows.map Grid.ofRows
private theorem box30251_7_gram58_left_eq : splitChild? row30251Orientation.signs box30251_7_gram58_run0 0 0 3 5 (-67545793703079) false = box30251_7_gram58_left := by decide +kernel

private def box30251_7_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram58_run0 0 0 3 5 (-67545793703079) true).map Grid.toRows)
private def box30251_7_gram58_right : Option (Grid 12) := box30251_7_gram58_rightRows.map Grid.ofRows
private theorem box30251_7_gram58_right_eq : splitChild? row30251Orientation.signs box30251_7_gram58_run0 0 0 3 5 (-67545793703079) true = box30251_7_gram58_right := by decide +kernel

private def box30251_7_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram58_left.bind (run row30251Orientation.signs 17 0xa063a051a62080a5a182a051612021858265a182a652215065205062a853a0536053))).map Grid.toRows)
private def box30251_7_gram59_run0 : Option (Grid 12) := box30251_7_gram59_run0Rows.map Grid.ofRows
private theorem box30251_7_gram59_run0_eq : (box30251_7_gram58_left.bind (run row30251Orientation.signs 17 0xa063a051a62080a5a182a051612021858265a182a652215065205062a853a0536053)) = box30251_7_gram59_run0 := by decide +kernel

private theorem box30251_7_gram59_run : box30251_7_gram58_left.bind (run row30251Orientation.signs 17 0xa063a051a62080a5a182a051612021858265a182a652215065205062a853a0536053) = box30251_7_gram59_run0 :=
  box30251_7_gram59_run0_eq

private def box30251_7_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram59_run0 0 0 3 10 (-67545793703079) false).map Grid.toRows)
private def box30251_7_gram59_left : Option (Grid 12) := box30251_7_gram59_leftRows.map Grid.ofRows
private theorem box30251_7_gram59_left_eq : splitChild? row30251Orientation.signs box30251_7_gram59_run0 0 0 3 10 (-67545793703079) false = box30251_7_gram59_left := by decide +kernel

private def box30251_7_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram59_run0 0 0 3 10 (-67545793703079) true).map Grid.toRows)
private def box30251_7_gram59_right : Option (Grid 12) := box30251_7_gram59_rightRows.map Grid.ofRows
private theorem box30251_7_gram59_right_eq : splitChild? row30251Orientation.signs box30251_7_gram59_run0 0 0 3 10 (-67545793703079) true = box30251_7_gram59_right := by decide +kernel

private def box30251_7_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram59_left.bind (run row30251Orientation.signs 5 0x20a660a3a6737680a620))).map Grid.toRows)
private def box30251_7_gram60_run0 : Option (Grid 12) := box30251_7_gram60_run0Rows.map Grid.ofRows
private theorem box30251_7_gram60_run0_eq : (box30251_7_gram59_left.bind (run row30251Orientation.signs 5 0x20a660a3a6737680a620)) = box30251_7_gram60_run0 := by decide +kernel

private theorem box30251_7_gram60_run : box30251_7_gram59_left.bind (run row30251Orientation.signs 5 0x20a660a3a6737680a620) = box30251_7_gram60_run0 :=
  box30251_7_gram60_run0_eq

def box30251_7_gram60 : Tree 12 := .close 5 0x20a660a3a6737680a620
private theorem box30251_7_gram60_checked : box30251_7_gram60.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram59_left = true :=
  Tree.checkToFrom_close_eq box30251_7_gram60_run (by decide +kernel)

private def box30251_7_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram59_right.bind (run row30251Orientation.signs 17 0x21a021606120a21061a821a882a5a285a865826565a360a3a673a063a853a653a630))).map Grid.toRows)
private def box30251_7_gram61_run0 : Option (Grid 12) := box30251_7_gram61_run0Rows.map Grid.ofRows
private theorem box30251_7_gram61_run0_eq : (box30251_7_gram59_right.bind (run row30251Orientation.signs 17 0x21a021606120a21061a821a882a5a285a865826565a360a3a673a063a853a653a630)) = box30251_7_gram61_run0 := by decide +kernel

private theorem box30251_7_gram61_run : box30251_7_gram59_right.bind (run row30251Orientation.signs 17 0x21a021606120a21061a821a882a5a285a865826565a360a3a673a063a853a653a630) = box30251_7_gram61_run0 :=
  box30251_7_gram61_run0_eq

def box30251_7_gram61 : Tree 12 := .close 17 0x21a021606120a21061a821a882a5a285a865826565a360a3a673a063a853a653a630
private theorem box30251_7_gram61_checked : box30251_7_gram61.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram59_right = true :=
  Tree.checkToFrom_close_eq box30251_7_gram61_run (by decide +kernel)

def box30251_7_gram59 : Tree 12 := .split 17 0xa063a051a62080a5a182a051612021858265a182a652215065205062a853a0536053 3 10 (-67545793703079) box30251_7_gram60 box30251_7_gram61
private theorem box30251_7_gram59_checked : box30251_7_gram59.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram58_left = true :=
  Tree.checkToFrom_split_eq box30251_7_gram59_run box30251_7_gram59_left_eq box30251_7_gram59_right_eq box30251_7_gram60_checked box30251_7_gram61_checked

private def box30251_7_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram58_right.bind (run row30251Orientation.signs 3 0x768080536053))).map Grid.toRows)
private def box30251_7_gram62_run0 : Option (Grid 12) := box30251_7_gram62_run0Rows.map Grid.ofRows
private theorem box30251_7_gram62_run0_eq : (box30251_7_gram58_right.bind (run row30251Orientation.signs 3 0x768080536053)) = box30251_7_gram62_run0 := by decide +kernel

private theorem box30251_7_gram62_run : box30251_7_gram58_right.bind (run row30251Orientation.signs 3 0x768080536053) = box30251_7_gram62_run0 :=
  box30251_7_gram62_run0_eq

private def box30251_7_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram62_run0 0 0 3 10 (-67545793703079) false).map Grid.toRows)
private def box30251_7_gram62_left : Option (Grid 12) := box30251_7_gram62_leftRows.map Grid.ofRows
private theorem box30251_7_gram62_left_eq : splitChild? row30251Orientation.signs box30251_7_gram62_run0 0 0 3 10 (-67545793703079) false = box30251_7_gram62_left := by decide +kernel

private def box30251_7_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram62_run0 0 0 3 10 (-67545793703079) true).map Grid.toRows)
private def box30251_7_gram62_right : Option (Grid 12) := box30251_7_gram62_rightRows.map Grid.ofRows
private theorem box30251_7_gram62_right_eq : splitChild? row30251Orientation.signs box30251_7_gram62_run0 0 0 3 10 (-67545793703079) true = box30251_7_gram62_right := by decide +kernel

private def box30251_7_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram62_left.bind (run row30251Orientation.signs 1 0xa673))).map Grid.toRows)
private def box30251_7_gram63_run0 : Option (Grid 12) := box30251_7_gram63_run0Rows.map Grid.ofRows
private theorem box30251_7_gram63_run0_eq : (box30251_7_gram62_left.bind (run row30251Orientation.signs 1 0xa673)) = box30251_7_gram63_run0 := by decide +kernel

private theorem box30251_7_gram63_run : box30251_7_gram62_left.bind (run row30251Orientation.signs 1 0xa673) = box30251_7_gram63_run0 :=
  box30251_7_gram63_run0_eq

private def box30251_7_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram63_run0 0 0 0 5 (159209126137253) false).map Grid.toRows)
private def box30251_7_gram63_left : Option (Grid 12) := box30251_7_gram63_leftRows.map Grid.ofRows
private theorem box30251_7_gram63_left_eq : splitChild? row30251Orientation.signs box30251_7_gram63_run0 0 0 0 5 (159209126137253) false = box30251_7_gram63_left := by decide +kernel

private def box30251_7_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram63_run0 0 0 0 5 (159209126137253) true).map Grid.toRows)
private def box30251_7_gram63_right : Option (Grid 12) := box30251_7_gram63_rightRows.map Grid.ofRows
private theorem box30251_7_gram63_right_eq : splitChild? row30251Orientation.signs box30251_7_gram63_run0 0 0 0 5 (159209126137253) true = box30251_7_gram63_right := by decide +kernel

private def box30251_7_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram63_left.bind (run row30251Orientation.signs 2 0x61202150))).map Grid.toRows)
private def box30251_7_gram64_run0 : Option (Grid 12) := box30251_7_gram64_run0Rows.map Grid.ofRows
private theorem box30251_7_gram64_run0_eq : (box30251_7_gram63_left.bind (run row30251Orientation.signs 2 0x61202150)) = box30251_7_gram64_run0 := by decide +kernel

private theorem box30251_7_gram64_run : box30251_7_gram63_left.bind (run row30251Orientation.signs 2 0x61202150) = box30251_7_gram64_run0 :=
  box30251_7_gram64_run0_eq

private def box30251_7_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram64_run0 0 0 3 5 (-44346197587930) false).map Grid.toRows)
private def box30251_7_gram64_left : Option (Grid 12) := box30251_7_gram64_leftRows.map Grid.ofRows
private theorem box30251_7_gram64_left_eq : splitChild? row30251Orientation.signs box30251_7_gram64_run0 0 0 3 5 (-44346197587930) false = box30251_7_gram64_left := by decide +kernel

private def box30251_7_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram64_run0 0 0 3 5 (-44346197587930) true).map Grid.toRows)
private def box30251_7_gram64_right : Option (Grid 12) := box30251_7_gram64_rightRows.map Grid.ofRows
private theorem box30251_7_gram64_right_eq : splitChild? row30251Orientation.signs box30251_7_gram64_run0 0 0 3 5 (-44346197587930) true = box30251_7_gram64_right := by decide +kernel

private def box30251_7_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram64_left.bind (run row30251Orientation.signs 11 0x813080a731a58753a062a051a18675a3a85361536053))).map Grid.toRows)
private def box30251_7_gram65_run0 : Option (Grid 12) := box30251_7_gram65_run0Rows.map Grid.ofRows
private theorem box30251_7_gram65_run0_eq : (box30251_7_gram64_left.bind (run row30251Orientation.signs 11 0x813080a731a58753a062a051a18675a3a85361536053)) = box30251_7_gram65_run0 := by decide +kernel

private theorem box30251_7_gram65_run : box30251_7_gram64_left.bind (run row30251Orientation.signs 11 0x813080a731a58753a062a051a18675a3a85361536053) = box30251_7_gram65_run0 :=
  box30251_7_gram65_run0_eq

def box30251_7_gram65 : Tree 12 := .close 11 0x813080a731a58753a062a051a18675a3a85361536053
private theorem box30251_7_gram65_checked : box30251_7_gram65.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram64_left = true :=
  Tree.checkToFrom_close_eq box30251_7_gram65_run (by decide +kernel)

private def box30251_7_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram64_right.bind (run row30251Orientation.signs 10 0x813031a58063a182605282656573768075a38053))).map Grid.toRows)
private def box30251_7_gram66_run0 : Option (Grid 12) := box30251_7_gram66_run0Rows.map Grid.ofRows
private theorem box30251_7_gram66_run0_eq : (box30251_7_gram64_right.bind (run row30251Orientation.signs 10 0x813031a58063a182605282656573768075a38053)) = box30251_7_gram66_run0 := by decide +kernel

private theorem box30251_7_gram66_run : box30251_7_gram64_right.bind (run row30251Orientation.signs 10 0x813031a58063a182605282656573768075a38053) = box30251_7_gram66_run0 :=
  box30251_7_gram66_run0_eq

def box30251_7_gram66 : Tree 12 := .close 10 0x813031a58063a182605282656573768075a38053
private theorem box30251_7_gram66_checked : box30251_7_gram66.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram64_right = true :=
  Tree.checkToFrom_close_eq box30251_7_gram66_run (by decide +kernel)

def box30251_7_gram64 : Tree 12 := .split 2 0x61202150 3 5 (-44346197587930) box30251_7_gram65 box30251_7_gram66
private theorem box30251_7_gram64_checked : box30251_7_gram64.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram63_left = true :=
  Tree.checkToFrom_split_eq box30251_7_gram64_run box30251_7_gram64_left_eq box30251_7_gram64_right_eq box30251_7_gram65_checked box30251_7_gram66_checked

private def box30251_7_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram63_right.bind (run row30251Orientation.signs 3 0x108580636052))).map Grid.toRows)
private def box30251_7_gram67_run0 : Option (Grid 12) := box30251_7_gram67_run0Rows.map Grid.ofRows
private theorem box30251_7_gram67_run0_eq : (box30251_7_gram63_right.bind (run row30251Orientation.signs 3 0x108580636052)) = box30251_7_gram67_run0 := by decide +kernel

private theorem box30251_7_gram67_run : box30251_7_gram63_right.bind (run row30251Orientation.signs 3 0x108580636052) = box30251_7_gram67_run0 :=
  box30251_7_gram67_run0_eq

def box30251_7_gram67 : Tree 12 := .close 3 0x108580636052
private theorem box30251_7_gram67_checked : box30251_7_gram67.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram63_right = true :=
  Tree.checkToFrom_close_eq box30251_7_gram67_run (by decide +kernel)

def box30251_7_gram63 : Tree 12 := .split 1 0xa673 0 5 (159209126137253) box30251_7_gram64 box30251_7_gram67
private theorem box30251_7_gram63_checked : box30251_7_gram63.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram62_left = true :=
  Tree.checkToFrom_split_eq box30251_7_gram63_run box30251_7_gram63_left_eq box30251_7_gram63_right_eq box30251_7_gram64_checked box30251_7_gram67_checked

private def box30251_7_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram62_right.bind (run row30251Orientation.signs 3 0xa673a073a853))).map Grid.toRows)
private def box30251_7_gram68_run0 : Option (Grid 12) := box30251_7_gram68_run0Rows.map Grid.ofRows
private theorem box30251_7_gram68_run0_eq : (box30251_7_gram62_right.bind (run row30251Orientation.signs 3 0xa673a073a853)) = box30251_7_gram68_run0 := by decide +kernel

private theorem box30251_7_gram68_run : box30251_7_gram62_right.bind (run row30251Orientation.signs 3 0xa673a073a853) = box30251_7_gram68_run0 :=
  box30251_7_gram68_run0_eq

private def box30251_7_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram68_run0 0 0 0 5 (159209126137253) false).map Grid.toRows)
private def box30251_7_gram68_left : Option (Grid 12) := box30251_7_gram68_leftRows.map Grid.ofRows
private theorem box30251_7_gram68_left_eq : splitChild? row30251Orientation.signs box30251_7_gram68_run0 0 0 0 5 (159209126137253) false = box30251_7_gram68_left := by decide +kernel

private def box30251_7_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_7_gram68_run0 0 0 0 5 (159209126137253) true).map Grid.toRows)
private def box30251_7_gram68_right : Option (Grid 12) := box30251_7_gram68_rightRows.map Grid.ofRows
private theorem box30251_7_gram68_right_eq : splitChild? row30251Orientation.signs box30251_7_gram68_run0 0 0 0 5 (159209126137253) true = box30251_7_gram68_right := by decide +kernel

private def box30251_7_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram68_left.bind (run row30251Orientation.signs 13 0xa063a653a652a0516520a132603232a0a051321031a5a1822150))).map Grid.toRows)
private def box30251_7_gram69_run0 : Option (Grid 12) := box30251_7_gram69_run0Rows.map Grid.ofRows
private theorem box30251_7_gram69_run0_eq : (box30251_7_gram68_left.bind (run row30251Orientation.signs 13 0xa063a653a652a0516520a132603232a0a051321031a5a1822150)) = box30251_7_gram69_run0 := by decide +kernel

private theorem box30251_7_gram69_run : box30251_7_gram68_left.bind (run row30251Orientation.signs 13 0xa063a653a652a0516520a132603232a0a051321031a5a1822150) = box30251_7_gram69_run0 :=
  box30251_7_gram69_run0_eq

def box30251_7_gram69 : Tree 12 := .close 13 0xa063a653a652a0516520a132603232a0a051321031a5a1822150
private theorem box30251_7_gram69_checked : box30251_7_gram69.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram68_left = true :=
  Tree.checkToFrom_close_eq box30251_7_gram69_run (by decide +kernel)

private def box30251_7_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_7_gram68_right.bind (run row30251Orientation.signs 3 0x108580636052))).map Grid.toRows)
private def box30251_7_gram70_run0 : Option (Grid 12) := box30251_7_gram70_run0Rows.map Grid.ofRows
private theorem box30251_7_gram70_run0_eq : (box30251_7_gram68_right.bind (run row30251Orientation.signs 3 0x108580636052)) = box30251_7_gram70_run0 := by decide +kernel

private theorem box30251_7_gram70_run : box30251_7_gram68_right.bind (run row30251Orientation.signs 3 0x108580636052) = box30251_7_gram70_run0 :=
  box30251_7_gram70_run0_eq

def box30251_7_gram70 : Tree 12 := .close 3 0x108580636052
private theorem box30251_7_gram70_checked : box30251_7_gram70.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram68_right = true :=
  Tree.checkToFrom_close_eq box30251_7_gram70_run (by decide +kernel)

def box30251_7_gram68 : Tree 12 := .split 3 0xa673a073a853 0 5 (159209126137253) box30251_7_gram69 box30251_7_gram70
private theorem box30251_7_gram68_checked : box30251_7_gram68.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram62_right = true :=
  Tree.checkToFrom_split_eq box30251_7_gram68_run box30251_7_gram68_left_eq box30251_7_gram68_right_eq box30251_7_gram69_checked box30251_7_gram70_checked

def box30251_7_gram62 : Tree 12 := .split 3 0x768080536053 3 10 (-67545793703079) box30251_7_gram63 box30251_7_gram68
private theorem box30251_7_gram62_checked : box30251_7_gram62.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram58_right = true :=
  Tree.checkToFrom_split_eq box30251_7_gram62_run box30251_7_gram62_left_eq box30251_7_gram62_right_eq box30251_7_gram63_checked box30251_7_gram68_checked

def box30251_7_gram58 : Tree 12 := .split 1 0x6052 3 5 (-67545793703079) box30251_7_gram59 box30251_7_gram62
private theorem box30251_7_gram58_checked : box30251_7_gram58.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram44_right = true :=
  Tree.checkToFrom_split_eq box30251_7_gram58_run box30251_7_gram58_left_eq box30251_7_gram58_right_eq box30251_7_gram59_checked box30251_7_gram62_checked

def box30251_7_gram44 : Tree 12 := .split 2 0xa673a073 0 5 (113188284582429) box30251_7_gram45 box30251_7_gram58
private theorem box30251_7_gram44_checked : box30251_7_gram44.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram10_right = true :=
  Tree.checkToFrom_split_eq box30251_7_gram44_run box30251_7_gram44_left_eq box30251_7_gram44_right_eq box30251_7_gram45_checked box30251_7_gram58_checked

def box30251_7_gram10 : Tree 12 := .split 0 0x0 3 10 (-113944985933378) box30251_7_gram11 box30251_7_gram44
private theorem box30251_7_gram10_checked : box30251_7_gram10.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box30251_7_gram10_run box30251_7_gram10_left_eq box30251_7_gram10_right_eq box30251_7_gram11_checked box30251_7_gram44_checked

def box30251_7_gram0 : Tree 12 := .split 6 0xa652658276b8826565823180 3 5 (-113944985933378) box30251_7_gram1 box30251_7_gram10
private theorem box30251_7_gram0_checked : box30251_7_gram0.checkToFrom row30251Orientation.signs (fun _ => false) box30251_7_start = true :=
  Tree.checkToFrom_split_eq box30251_7_gram0_run box30251_7_gram0_left_eq box30251_7_gram0_right_eq box30251_7_gram1_checked box30251_7_gram10_checked

def box30251_7 : CoherenceTree 12 := .box box30251_7_gram0

theorem box30251_7_checked : box30251_7.withAngles row30251Pattern row30251Orientation.signs row30251Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30251Pattern) (s := row30251Orientation.signs) (cuts := row30251Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box30251_7_gram0)
    box30251_7_start_eq box30251_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
