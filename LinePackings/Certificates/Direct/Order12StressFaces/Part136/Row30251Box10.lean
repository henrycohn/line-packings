module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30251 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30251_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30251Pattern row30251Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box30251_10_start : Option (Grid 12) := box30251_10_startRows.map Grid.ofRows
private theorem box30251_10_start_eq : (some (angleStart row30251Pattern row30251Cuts (207482242207841, 207851678114774))) = box30251_10_start := by decide +kernel

private def box30251_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_start.bind (run row30251Orientation.signs 5 0xa6528265658276b88265))).map Grid.toRows)
private def box30251_10_gram0_run0 : Option (Grid 12) := box30251_10_gram0_run0Rows.map Grid.ofRows
private theorem box30251_10_gram0_run0_eq : (box30251_10_start.bind (run row30251Orientation.signs 5 0xa6528265658276b88265)) = box30251_10_gram0_run0 := by decide +kernel

private theorem box30251_10_gram0_run : box30251_10_start.bind (run row30251Orientation.signs 5 0xa6528265658276b88265) = box30251_10_gram0_run0 :=
  box30251_10_gram0_run0_eq

private def box30251_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram0_run0 0 0 3 5 (-116128698489512) false).map Grid.toRows)
private def box30251_10_gram0_left : Option (Grid 12) := box30251_10_gram0_leftRows.map Grid.ofRows
private theorem box30251_10_gram0_left_eq : splitChild? row30251Orientation.signs box30251_10_gram0_run0 0 0 3 5 (-116128698489512) false = box30251_10_gram0_left := by decide +kernel

private def box30251_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram0_run0 0 0 3 5 (-116128698489512) true).map Grid.toRows)
private def box30251_10_gram0_right : Option (Grid 12) := box30251_10_gram0_rightRows.map Grid.ofRows
private theorem box30251_10_gram0_right_eq : splitChild? row30251Orientation.signs box30251_10_gram0_run0 0 0 3 5 (-116128698489512) true = box30251_10_gram0_right := by decide +kernel

private def box30251_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram0_left.bind (run row30251Orientation.signs 12 0x31655063a652653161203165605353616120615321536053))).map Grid.toRows)
private def box30251_10_gram1_run0 : Option (Grid 12) := box30251_10_gram1_run0Rows.map Grid.ofRows
private theorem box30251_10_gram1_run0_eq : (box30251_10_gram0_left.bind (run row30251Orientation.signs 12 0x31655063a652653161203165605353616120615321536053)) = box30251_10_gram1_run0 := by decide +kernel

private theorem box30251_10_gram1_run : box30251_10_gram0_left.bind (run row30251Orientation.signs 12 0x31655063a652653161203165605353616120615321536053) = box30251_10_gram1_run0 :=
  box30251_10_gram1_run0_eq

private def box30251_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram1_run0 0 0 3 10 (-116904361506563) false).map Grid.toRows)
private def box30251_10_gram1_left : Option (Grid 12) := box30251_10_gram1_leftRows.map Grid.ofRows
private theorem box30251_10_gram1_left_eq : splitChild? row30251Orientation.signs box30251_10_gram1_run0 0 0 3 10 (-116904361506563) false = box30251_10_gram1_left := by decide +kernel

private def box30251_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram1_run0 0 0 3 10 (-116904361506563) true).map Grid.toRows)
private def box30251_10_gram1_right : Option (Grid 12) := box30251_10_gram1_rightRows.map Grid.ofRows
private theorem box30251_10_gram1_right_eq : splitChild? row30251Orientation.signs box30251_10_gram1_run0 0 0 3 10 (-116904361506563) true = box30251_10_gram1_right := by decide +kernel

private theorem box30251_10_gram2_run : box30251_10_gram1_left.bind (run row30251Orientation.signs 0 0x0) = box30251_10_gram1_left :=
  run_from_zero row30251Orientation.signs 0 box30251_10_gram1_left

private def box30251_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram1_left 0 0 0 5 (80675757148191) false).map Grid.toRows)
private def box30251_10_gram2_left : Option (Grid 12) := box30251_10_gram2_leftRows.map Grid.ofRows
private theorem box30251_10_gram2_left_eq : splitChild? row30251Orientation.signs box30251_10_gram1_left 0 0 0 5 (80675757148191) false = box30251_10_gram2_left := by decide +kernel

private def box30251_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram1_left 0 0 0 5 (80675757148191) true).map Grid.toRows)
private def box30251_10_gram2_right : Option (Grid 12) := box30251_10_gram2_rightRows.map Grid.ofRows
private theorem box30251_10_gram2_right_eq : splitChild? row30251Orientation.signs box30251_10_gram1_left 0 0 0 5 (80675757148191) true = box30251_10_gram2_right := by decide +kernel

private def box30251_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram2_left.bind (run row30251Orientation.signs 14 0x75307130316550212150536165315021215061206053a05250212150))).map Grid.toRows)
private def box30251_10_gram3_run0 : Option (Grid 12) := box30251_10_gram3_run0Rows.map Grid.ofRows
private theorem box30251_10_gram3_run0_eq : (box30251_10_gram2_left.bind (run row30251Orientation.signs 14 0x75307130316550212150536165315021215061206053a05250212150)) = box30251_10_gram3_run0 := by decide +kernel

private theorem box30251_10_gram3_run : box30251_10_gram2_left.bind (run row30251Orientation.signs 14 0x75307130316550212150536165315021215061206053a05250212150) = box30251_10_gram3_run0 :=
  box30251_10_gram3_run0_eq

private def box30251_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram3_run0 0 0 3 10 (-162378019810669) false).map Grid.toRows)
private def box30251_10_gram3_left : Option (Grid 12) := box30251_10_gram3_leftRows.map Grid.ofRows
private theorem box30251_10_gram3_left_eq : splitChild? row30251Orientation.signs box30251_10_gram3_run0 0 0 3 10 (-162378019810669) false = box30251_10_gram3_left := by decide +kernel

private def box30251_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram3_run0 0 0 3 10 (-162378019810669) true).map Grid.toRows)
private def box30251_10_gram3_right : Option (Grid 12) := box30251_10_gram3_rightRows.map Grid.ofRows
private theorem box30251_10_gram3_right_eq : splitChild? row30251Orientation.signs box30251_10_gram3_run0 0 0 3 10 (-162378019810669) true = box30251_10_gram3_right := by decide +kernel

private def box30251_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram3_left.bind (run row30251Orientation.signs 30 0xa065a083a8738073507370638753605360a2a062a651a05187316531803153a7a186a865a6737163a65165317650753053a7a18675a3a873a673a853))).map Grid.toRows)
private def box30251_10_gram4_run0 : Option (Grid 12) := box30251_10_gram4_run0Rows.map Grid.ofRows
private theorem box30251_10_gram4_run0_eq : (box30251_10_gram3_left.bind (run row30251Orientation.signs 30 0xa065a083a8738073507370638753605360a2a062a651a05187316531803153a7a186a865a6737163a65165317650753053a7a18675a3a873a673a853)) = box30251_10_gram4_run0 := by decide +kernel

private theorem box30251_10_gram4_run : box30251_10_gram3_left.bind (run row30251Orientation.signs 30 0xa065a083a8738073507370638753605360a2a062a651a05187316531803153a7a186a865a6737163a65165317650753053a7a18675a3a873a673a853) = box30251_10_gram4_run0 :=
  box30251_10_gram4_run0_eq

def box30251_10_gram4 : Tree 12 := .close 30 0xa065a083a8738073507370638753605360a2a062a651a05187316531803153a7a186a865a6737163a65165317650753053a7a18675a3a873a673a853
private theorem box30251_10_gram4_checked : box30251_10_gram4.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box30251_10_gram4_run (by decide +kernel)

private def box30251_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram3_right.bind (run row30251Orientation.signs 15 0x20a660a5a065a673a0637681a651a18671a5a18587a375a3a673a853a053))).map Grid.toRows)
private def box30251_10_gram5_run0 : Option (Grid 12) := box30251_10_gram5_run0Rows.map Grid.ofRows
private theorem box30251_10_gram5_run0_eq : (box30251_10_gram3_right.bind (run row30251Orientation.signs 15 0x20a660a5a065a673a0637681a651a18671a5a18587a375a3a673a853a053)) = box30251_10_gram5_run0 := by decide +kernel

private theorem box30251_10_gram5_run : box30251_10_gram3_right.bind (run row30251Orientation.signs 15 0x20a660a5a065a673a0637681a651a18671a5a18587a375a3a673a853a053) = box30251_10_gram5_run0 :=
  box30251_10_gram5_run0_eq

def box30251_10_gram5 : Tree 12 := .close 15 0x20a660a5a065a673a0637681a651a18671a5a18587a375a3a673a853a053
private theorem box30251_10_gram5_checked : box30251_10_gram5.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box30251_10_gram5_run (by decide +kernel)

def box30251_10_gram3 : Tree 12 := .split 14 0x75307130316550212150536165315021215061206053a05250212150 3 10 (-162378019810669) box30251_10_gram4 box30251_10_gram5
private theorem box30251_10_gram3_checked : box30251_10_gram3.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box30251_10_gram3_run box30251_10_gram3_left_eq box30251_10_gram3_right_eq box30251_10_gram4_checked box30251_10_gram5_checked

private def box30251_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram2_right.bind (run row30251Orientation.signs 2 0x53a77530))).map Grid.toRows)
private def box30251_10_gram6_run0 : Option (Grid 12) := box30251_10_gram6_run0Rows.map Grid.ofRows
private theorem box30251_10_gram6_run0_eq : (box30251_10_gram2_right.bind (run row30251Orientation.signs 2 0x53a77530)) = box30251_10_gram6_run0 := by decide +kernel

private theorem box30251_10_gram6_run : box30251_10_gram2_right.bind (run row30251Orientation.signs 2 0x53a77530) = box30251_10_gram6_run0 :=
  box30251_10_gram6_run0_eq

def box30251_10_gram6 : Tree 12 := .close 2 0x53a77530
private theorem box30251_10_gram6_checked : box30251_10_gram6.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram2_right = true :=
  Tree.checkToFrom_close_eq box30251_10_gram6_run (by decide +kernel)

def box30251_10_gram2 : Tree 12 := .split 0 0x0 0 5 (80675757148191) box30251_10_gram3 box30251_10_gram6
private theorem box30251_10_gram2_checked : box30251_10_gram2.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box30251_10_gram2_run box30251_10_gram2_left_eq box30251_10_gram2_right_eq box30251_10_gram3_checked box30251_10_gram6_checked

private def box30251_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram1_right.bind (run row30251Orientation.signs 24 0xa6737681a651653171a5a365a1658165316575a3a1638753a653a3525361a651653132606120a186603232a5a853a653))).map Grid.toRows)
private def box30251_10_gram7_run0 : Option (Grid 12) := box30251_10_gram7_run0Rows.map Grid.ofRows
private theorem box30251_10_gram7_run0_eq : (box30251_10_gram1_right.bind (run row30251Orientation.signs 24 0xa6737681a651653171a5a365a1658165316575a3a1638753a653a3525361a651653132606120a186603232a5a853a653)) = box30251_10_gram7_run0 := by decide +kernel

private theorem box30251_10_gram7_run : box30251_10_gram1_right.bind (run row30251Orientation.signs 24 0xa6737681a651653171a5a365a1658165316575a3a1638753a653a3525361a651653132606120a186603232a5a853a653) = box30251_10_gram7_run0 :=
  box30251_10_gram7_run0_eq

def box30251_10_gram7 : Tree 12 := .close 24 0xa6737681a651653171a5a365a1658165316575a3a1638753a653a3525361a651653132606120a186603232a5a853a653
private theorem box30251_10_gram7_checked : box30251_10_gram7.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box30251_10_gram7_run (by decide +kernel)

def box30251_10_gram1 : Tree 12 := .split 12 0x31655063a652653161203165605353616120615321536053 3 10 (-116904361506563) box30251_10_gram2 box30251_10_gram7
private theorem box30251_10_gram1_checked : box30251_10_gram1.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box30251_10_gram1_run box30251_10_gram1_left_eq box30251_10_gram1_right_eq box30251_10_gram2_checked box30251_10_gram7_checked

private theorem box30251_10_gram8_run : box30251_10_gram0_right.bind (run row30251Orientation.signs 0 0x0) = box30251_10_gram0_right :=
  run_from_zero row30251Orientation.signs 0 box30251_10_gram0_right

private def box30251_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram0_right 0 0 3 10 (-116128698489512) false).map Grid.toRows)
private def box30251_10_gram8_left : Option (Grid 12) := box30251_10_gram8_leftRows.map Grid.ofRows
private theorem box30251_10_gram8_left_eq : splitChild? row30251Orientation.signs box30251_10_gram0_right 0 0 3 10 (-116128698489512) false = box30251_10_gram8_left := by decide +kernel

private def box30251_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram0_right 0 0 3 10 (-116128698489512) true).map Grid.toRows)
private def box30251_10_gram8_right : Option (Grid 12) := box30251_10_gram8_rightRows.map Grid.ofRows
private theorem box30251_10_gram8_right_eq : splitChild? row30251Orientation.signs box30251_10_gram0_right 0 0 3 10 (-116128698489512) true = box30251_10_gram8_right := by decide +kernel

private theorem box30251_10_gram9_run : box30251_10_gram8_left.bind (run row30251Orientation.signs 0 0x0) = box30251_10_gram8_left :=
  run_from_zero row30251Orientation.signs 0 box30251_10_gram8_left

private def box30251_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram8_left 0 0 0 5 (113523452323222) false).map Grid.toRows)
private def box30251_10_gram9_left : Option (Grid 12) := box30251_10_gram9_leftRows.map Grid.ofRows
private theorem box30251_10_gram9_left_eq : splitChild? row30251Orientation.signs box30251_10_gram8_left 0 0 0 5 (113523452323222) false = box30251_10_gram9_left := by decide +kernel

private def box30251_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram8_left 0 0 0 5 (113523452323222) true).map Grid.toRows)
private def box30251_10_gram9_right : Option (Grid 12) := box30251_10_gram9_rightRows.map Grid.ofRows
private theorem box30251_10_gram9_right_eq : splitChild? row30251Orientation.signs box30251_10_gram8_left 0 0 0 5 (113523452323222) true = box30251_10_gram9_right := by decide +kernel

private theorem box30251_10_gram10_run : box30251_10_gram9_left.bind (run row30251Orientation.signs 0 0x0) = box30251_10_gram9_left :=
  run_from_zero row30251Orientation.signs 0 box30251_10_gram9_left

private def box30251_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram9_left 0 0 3 5 (-70267208676881) false).map Grid.toRows)
private def box30251_10_gram10_left : Option (Grid 12) := box30251_10_gram10_leftRows.map Grid.ofRows
private theorem box30251_10_gram10_left_eq : splitChild? row30251Orientation.signs box30251_10_gram9_left 0 0 3 5 (-70267208676881) false = box30251_10_gram10_left := by decide +kernel

private def box30251_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram9_left 0 0 3 5 (-70267208676881) true).map Grid.toRows)
private def box30251_10_gram10_right : Option (Grid 12) := box30251_10_gram10_rightRows.map Grid.ofRows
private theorem box30251_10_gram10_right_eq : splitChild? row30251Orientation.signs box30251_10_gram9_left 0 0 3 5 (-70267208676881) true = box30251_10_gram10_right := by decide +kernel

private theorem box30251_10_gram11_run : box30251_10_gram10_left.bind (run row30251Orientation.signs 0 0x0) = box30251_10_gram10_left :=
  run_from_zero row30251Orientation.signs 0 box30251_10_gram10_left

private def box30251_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram10_left 0 0 3 10 (-161990188302143) false).map Grid.toRows)
private def box30251_10_gram11_left : Option (Grid 12) := box30251_10_gram11_leftRows.map Grid.ofRows
private theorem box30251_10_gram11_left_eq : splitChild? row30251Orientation.signs box30251_10_gram10_left 0 0 3 10 (-161990188302143) false = box30251_10_gram11_left := by decide +kernel

private def box30251_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram10_left 0 0 3 10 (-161990188302143) true).map Grid.toRows)
private def box30251_10_gram11_right : Option (Grid 12) := box30251_10_gram11_rightRows.map Grid.ofRows
private theorem box30251_10_gram11_right_eq : splitChild? row30251Orientation.signs box30251_10_gram10_left 0 0 3 10 (-161990188302143) true = box30251_10_gram11_right := by decide +kernel

private def box30251_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram11_left.bind (run row30251Orientation.signs 1 0x75a3))).map Grid.toRows)
private def box30251_10_gram12_run0 : Option (Grid 12) := box30251_10_gram12_run0Rows.map Grid.ofRows
private theorem box30251_10_gram12_run0_eq : (box30251_10_gram11_left.bind (run row30251Orientation.signs 1 0x75a3)) = box30251_10_gram12_run0 := by decide +kernel

private theorem box30251_10_gram12_run : box30251_10_gram11_left.bind (run row30251Orientation.signs 1 0x75a3) = box30251_10_gram12_run0 :=
  box30251_10_gram12_run0_eq

private def box30251_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram12_run0 0 0 0 5 (68964585593736) false).map Grid.toRows)
private def box30251_10_gram12_left : Option (Grid 12) := box30251_10_gram12_leftRows.map Grid.ofRows
private theorem box30251_10_gram12_left_eq : splitChild? row30251Orientation.signs box30251_10_gram12_run0 0 0 0 5 (68964585593736) false = box30251_10_gram12_left := by decide +kernel

private def box30251_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram12_run0 0 0 0 5 (68964585593736) true).map Grid.toRows)
private def box30251_10_gram12_right : Option (Grid 12) := box30251_10_gram12_rightRows.map Grid.ofRows
private theorem box30251_10_gram12_right_eq : splitChild? row30251Orientation.signs box30251_10_gram12_run0 0 0 0 5 (68964585593736) true = box30251_10_gram12_right := by decide +kernel

private def box30251_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram12_left.bind (run row30251Orientation.signs 4 0x2051215050212150))).map Grid.toRows)
private def box30251_10_gram13_run0 : Option (Grid 12) := box30251_10_gram13_run0Rows.map Grid.ofRows
private theorem box30251_10_gram13_run0_eq : (box30251_10_gram12_left.bind (run row30251Orientation.signs 4 0x2051215050212150)) = box30251_10_gram13_run0 := by decide +kernel

private theorem box30251_10_gram13_run : box30251_10_gram12_left.bind (run row30251Orientation.signs 4 0x2051215050212150) = box30251_10_gram13_run0 :=
  box30251_10_gram13_run0_eq

def box30251_10_gram13 : Tree 12 := .close 4 0x2051215050212150
private theorem box30251_10_gram13_checked : box30251_10_gram13.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box30251_10_gram13_run (by decide +kernel)

private def box30251_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram12_right.bind (run row30251Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30251_10_gram14_run0 : Option (Grid 12) := box30251_10_gram14_run0Rows.map Grid.ofRows
private theorem box30251_10_gram14_run0_eq : (box30251_10_gram12_right.bind (run row30251Orientation.signs 1 0x2150)) = box30251_10_gram14_run0 := by decide +kernel

private theorem box30251_10_gram14_run : box30251_10_gram12_right.bind (run row30251Orientation.signs 1 0x2150) = box30251_10_gram14_run0 :=
  box30251_10_gram14_run0_eq

private def box30251_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram14_run0 0 0 3 5 (-93197953583197) false).map Grid.toRows)
private def box30251_10_gram14_left : Option (Grid 12) := box30251_10_gram14_leftRows.map Grid.ofRows
private theorem box30251_10_gram14_left_eq : splitChild? row30251Orientation.signs box30251_10_gram14_run0 0 0 3 5 (-93197953583197) false = box30251_10_gram14_left := by decide +kernel

private def box30251_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram14_run0 0 0 3 5 (-93197953583197) true).map Grid.toRows)
private def box30251_10_gram14_right : Option (Grid 12) := box30251_10_gram14_rightRows.map Grid.ofRows
private theorem box30251_10_gram14_right_eq : splitChild? row30251Orientation.signs box30251_10_gram14_run0 0 0 3 5 (-93197953583197) true = box30251_10_gram14_right := by decide +kernel

private def box30251_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram14_left.bind (run row30251Orientation.signs 2 0x53a77530))).map Grid.toRows)
private def box30251_10_gram15_run0 : Option (Grid 12) := box30251_10_gram15_run0Rows.map Grid.ofRows
private theorem box30251_10_gram15_run0_eq : (box30251_10_gram14_left.bind (run row30251Orientation.signs 2 0x53a77530)) = box30251_10_gram15_run0 := by decide +kernel

private theorem box30251_10_gram15_run : box30251_10_gram14_left.bind (run row30251Orientation.signs 2 0x53a77530) = box30251_10_gram15_run0 :=
  box30251_10_gram15_run0_eq

def box30251_10_gram15 : Tree 12 := .close 2 0x53a77530
private theorem box30251_10_gram15_checked : box30251_10_gram15.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box30251_10_gram15_run (by decide +kernel)

private def box30251_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram14_right.bind (run row30251Orientation.signs 19 0x53a7753070637681612060536052657376817130718387533180612075a38073875380536053))).map Grid.toRows)
private def box30251_10_gram16_run0 : Option (Grid 12) := box30251_10_gram16_run0Rows.map Grid.ofRows
private theorem box30251_10_gram16_run0_eq : (box30251_10_gram14_right.bind (run row30251Orientation.signs 19 0x53a7753070637681612060536052657376817130718387533180612075a38073875380536053)) = box30251_10_gram16_run0 := by decide +kernel

private theorem box30251_10_gram16_run : box30251_10_gram14_right.bind (run row30251Orientation.signs 19 0x53a7753070637681612060536052657376817130718387533180612075a38073875380536053) = box30251_10_gram16_run0 :=
  box30251_10_gram16_run0_eq

def box30251_10_gram16 : Tree 12 := .close 19 0x53a7753070637681612060536052657376817130718387533180612075a38073875380536053
private theorem box30251_10_gram16_checked : box30251_10_gram16.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box30251_10_gram16_run (by decide +kernel)

def box30251_10_gram14 : Tree 12 := .split 1 0x2150 3 5 (-93197953583197) box30251_10_gram15 box30251_10_gram16
private theorem box30251_10_gram14_checked : box30251_10_gram14.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram12_right = true :=
  Tree.checkToFrom_split_eq box30251_10_gram14_run box30251_10_gram14_left_eq box30251_10_gram14_right_eq box30251_10_gram15_checked box30251_10_gram16_checked

def box30251_10_gram12 : Tree 12 := .split 1 0x75a3 0 5 (68964585593736) box30251_10_gram13 box30251_10_gram14
private theorem box30251_10_gram12_checked : box30251_10_gram12.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram11_left = true :=
  Tree.checkToFrom_split_eq box30251_10_gram12_run box30251_10_gram12_left_eq box30251_10_gram12_right_eq box30251_10_gram13_checked box30251_10_gram14_checked

private def box30251_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram11_right.bind (run row30251Orientation.signs 3 0x8073875375a3))).map Grid.toRows)
private def box30251_10_gram17_run0 : Option (Grid 12) := box30251_10_gram17_run0Rows.map Grid.ofRows
private theorem box30251_10_gram17_run0_eq : (box30251_10_gram11_right.bind (run row30251Orientation.signs 3 0x8073875375a3)) = box30251_10_gram17_run0 := by decide +kernel

private theorem box30251_10_gram17_run : box30251_10_gram11_right.bind (run row30251Orientation.signs 3 0x8073875375a3) = box30251_10_gram17_run0 :=
  box30251_10_gram17_run0_eq

private def box30251_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram17_run0 0 0 0 5 (68964585593736) false).map Grid.toRows)
private def box30251_10_gram17_left : Option (Grid 12) := box30251_10_gram17_leftRows.map Grid.ofRows
private theorem box30251_10_gram17_left_eq : splitChild? row30251Orientation.signs box30251_10_gram17_run0 0 0 0 5 (68964585593736) false = box30251_10_gram17_left := by decide +kernel

private def box30251_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram17_run0 0 0 0 5 (68964585593736) true).map Grid.toRows)
private def box30251_10_gram17_right : Option (Grid 12) := box30251_10_gram17_rightRows.map Grid.ofRows
private theorem box30251_10_gram17_right_eq : splitChild? row30251Orientation.signs box30251_10_gram17_run0 0 0 0 5 (68964585593736) true = box30251_10_gram17_right := by decide +kernel

private def box30251_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram17_left.bind (run row30251Orientation.signs 4 0x2051215050212150))).map Grid.toRows)
private def box30251_10_gram18_run0 : Option (Grid 12) := box30251_10_gram18_run0Rows.map Grid.ofRows
private theorem box30251_10_gram18_run0_eq : (box30251_10_gram17_left.bind (run row30251Orientation.signs 4 0x2051215050212150)) = box30251_10_gram18_run0 := by decide +kernel

private theorem box30251_10_gram18_run : box30251_10_gram17_left.bind (run row30251Orientation.signs 4 0x2051215050212150) = box30251_10_gram18_run0 :=
  box30251_10_gram18_run0_eq

def box30251_10_gram18 : Tree 12 := .close 4 0x2051215050212150
private theorem box30251_10_gram18_checked : box30251_10_gram18.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box30251_10_gram18_run (by decide +kernel)

private def box30251_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram17_right.bind (run row30251Orientation.signs 6 0x7130a05131808053a1822150))).map Grid.toRows)
private def box30251_10_gram19_run0 : Option (Grid 12) := box30251_10_gram19_run0Rows.map Grid.ofRows
private theorem box30251_10_gram19_run0_eq : (box30251_10_gram17_right.bind (run row30251Orientation.signs 6 0x7130a05131808053a1822150)) = box30251_10_gram19_run0 := by decide +kernel

private theorem box30251_10_gram19_run : box30251_10_gram17_right.bind (run row30251Orientation.signs 6 0x7130a05131808053a1822150) = box30251_10_gram19_run0 :=
  box30251_10_gram19_run0_eq

private def box30251_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram19_run0 0 0 3 5 (-93197953583197) false).map Grid.toRows)
private def box30251_10_gram19_left : Option (Grid 12) := box30251_10_gram19_leftRows.map Grid.ofRows
private theorem box30251_10_gram19_left_eq : splitChild? row30251Orientation.signs box30251_10_gram19_run0 0 0 3 5 (-93197953583197) false = box30251_10_gram19_left := by decide +kernel

private def box30251_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram19_run0 0 0 3 5 (-93197953583197) true).map Grid.toRows)
private def box30251_10_gram19_right : Option (Grid 12) := box30251_10_gram19_rightRows.map Grid.ofRows
private theorem box30251_10_gram19_right_eq : splitChild? row30251Orientation.signs box30251_10_gram19_run0 0 0 3 5 (-93197953583197) true = box30251_10_gram19_right := by decide +kernel

private def box30251_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram19_left.bind (run row30251Orientation.signs 28 0x86718761873187a0a870715076207120721072a871a580a57285a0517230a1206120a08782a575a3a0837083a85387538053605332507530))).map Grid.toRows)
private def box30251_10_gram20_run0 : Option (Grid 12) := box30251_10_gram20_run0Rows.map Grid.ofRows
private theorem box30251_10_gram20_run0_eq : (box30251_10_gram19_left.bind (run row30251Orientation.signs 28 0x86718761873187a0a870715076207120721072a871a580a57285a0517230a1206120a08782a575a3a0837083a85387538053605332507530)) = box30251_10_gram20_run0 := by decide +kernel

private theorem box30251_10_gram20_run : box30251_10_gram19_left.bind (run row30251Orientation.signs 28 0x86718761873187a0a870715076207120721072a871a580a57285a0517230a1206120a08782a575a3a0837083a85387538053605332507530) = box30251_10_gram20_run0 :=
  box30251_10_gram20_run0_eq

def box30251_10_gram20 : Tree 12 := .close 28 0x86718761873187a0a870715076207120721072a871a580a57285a0517230a1206120a08782a575a3a0837083a85387538053605332507530
private theorem box30251_10_gram20_checked : box30251_10_gram20.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram19_left = true :=
  Tree.checkToFrom_close_eq box30251_10_gram20_run (by decide +kernel)

private def box30251_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram19_right.bind (run row30251Orientation.signs 24 0xa680a62080a3a673a0627681a0517130a1207183a083a6738073875376813180612071a575a38073a853875380536053))).map Grid.toRows)
private def box30251_10_gram21_run0 : Option (Grid 12) := box30251_10_gram21_run0Rows.map Grid.ofRows
private theorem box30251_10_gram21_run0_eq : (box30251_10_gram19_right.bind (run row30251Orientation.signs 24 0xa680a62080a3a673a0627681a0517130a1207183a083a6738073875376813180612071a575a38073a853875380536053)) = box30251_10_gram21_run0 := by decide +kernel

private theorem box30251_10_gram21_run : box30251_10_gram19_right.bind (run row30251Orientation.signs 24 0xa680a62080a3a673a0627681a0517130a1207183a083a6738073875376813180612071a575a38073a853875380536053) = box30251_10_gram21_run0 :=
  box30251_10_gram21_run0_eq

def box30251_10_gram21 : Tree 12 := .close 24 0xa680a62080a3a673a0627681a0517130a1207183a083a6738073875376813180612071a575a38073a853875380536053
private theorem box30251_10_gram21_checked : box30251_10_gram21.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram19_right = true :=
  Tree.checkToFrom_close_eq box30251_10_gram21_run (by decide +kernel)

def box30251_10_gram19 : Tree 12 := .split 6 0x7130a05131808053a1822150 3 5 (-93197953583197) box30251_10_gram20 box30251_10_gram21
private theorem box30251_10_gram19_checked : box30251_10_gram19.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram17_right = true :=
  Tree.checkToFrom_split_eq box30251_10_gram19_run box30251_10_gram19_left_eq box30251_10_gram19_right_eq box30251_10_gram20_checked box30251_10_gram21_checked

def box30251_10_gram17 : Tree 12 := .split 3 0x8073875375a3 0 5 (68964585593736) box30251_10_gram18 box30251_10_gram19
private theorem box30251_10_gram17_checked : box30251_10_gram17.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram11_right = true :=
  Tree.checkToFrom_split_eq box30251_10_gram17_run box30251_10_gram17_left_eq box30251_10_gram17_right_eq box30251_10_gram18_checked box30251_10_gram19_checked

def box30251_10_gram11 : Tree 12 := .split 0 0x0 3 10 (-161990188302143) box30251_10_gram12 box30251_10_gram17
private theorem box30251_10_gram11_checked : box30251_10_gram11.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram10_left = true :=
  Tree.checkToFrom_split_eq box30251_10_gram11_run box30251_10_gram11_left_eq box30251_10_gram11_right_eq box30251_10_gram12_checked box30251_10_gram17_checked

private def box30251_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram10_right.bind (run row30251Orientation.signs 1 0x3180))).map Grid.toRows)
private def box30251_10_gram22_run0 : Option (Grid 12) := box30251_10_gram22_run0Rows.map Grid.ofRows
private theorem box30251_10_gram22_run0_eq : (box30251_10_gram10_right.bind (run row30251Orientation.signs 1 0x3180)) = box30251_10_gram22_run0 := by decide +kernel

private theorem box30251_10_gram22_run : box30251_10_gram10_right.bind (run row30251Orientation.signs 1 0x3180) = box30251_10_gram22_run0 :=
  box30251_10_gram22_run0_eq

private def box30251_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram22_run0 0 0 3 10 (-161990188302143) false).map Grid.toRows)
private def box30251_10_gram22_left : Option (Grid 12) := box30251_10_gram22_leftRows.map Grid.ofRows
private theorem box30251_10_gram22_left_eq : splitChild? row30251Orientation.signs box30251_10_gram22_run0 0 0 3 10 (-161990188302143) false = box30251_10_gram22_left := by decide +kernel

private def box30251_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram22_run0 0 0 3 10 (-161990188302143) true).map Grid.toRows)
private def box30251_10_gram22_right : Option (Grid 12) := box30251_10_gram22_rightRows.map Grid.ofRows
private theorem box30251_10_gram22_right_eq : splitChild? row30251Orientation.signs box30251_10_gram22_run0 0 0 3 10 (-161990188302143) true = box30251_10_gram22_right := by decide +kernel

private def box30251_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram22_left.bind (run row30251Orientation.signs 7 0x8753a1847683807384a587a3a853))).map Grid.toRows)
private def box30251_10_gram23_run0 : Option (Grid 12) := box30251_10_gram23_run0Rows.map Grid.ofRows
private theorem box30251_10_gram23_run0_eq : (box30251_10_gram22_left.bind (run row30251Orientation.signs 7 0x8753a1847683807384a587a3a853)) = box30251_10_gram23_run0 := by decide +kernel

private theorem box30251_10_gram23_run : box30251_10_gram22_left.bind (run row30251Orientation.signs 7 0x8753a1847683807384a587a3a853) = box30251_10_gram23_run0 :=
  box30251_10_gram23_run0_eq

private def box30251_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram23_run0 0 0 0 5 (68964585593736) false).map Grid.toRows)
private def box30251_10_gram23_left : Option (Grid 12) := box30251_10_gram23_leftRows.map Grid.ofRows
private theorem box30251_10_gram23_left_eq : splitChild? row30251Orientation.signs box30251_10_gram23_run0 0 0 0 5 (68964585593736) false = box30251_10_gram23_left := by decide +kernel

private def box30251_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram23_run0 0 0 0 5 (68964585593736) true).map Grid.toRows)
private def box30251_10_gram23_right : Option (Grid 12) := box30251_10_gram23_rightRows.map Grid.ofRows
private theorem box30251_10_gram23_right_eq : splitChild? row30251Orientation.signs box30251_10_gram23_run0 0 0 0 5 (68964585593736) true = box30251_10_gram23_right := by decide +kernel

private def box30251_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram23_left.bind (run row30251Orientation.signs 4 0x2051215050212150))).map Grid.toRows)
private def box30251_10_gram24_run0 : Option (Grid 12) := box30251_10_gram24_run0Rows.map Grid.ofRows
private theorem box30251_10_gram24_run0_eq : (box30251_10_gram23_left.bind (run row30251Orientation.signs 4 0x2051215050212150)) = box30251_10_gram24_run0 := by decide +kernel

private theorem box30251_10_gram24_run : box30251_10_gram23_left.bind (run row30251Orientation.signs 4 0x2051215050212150) = box30251_10_gram24_run0 :=
  box30251_10_gram24_run0_eq

def box30251_10_gram24 : Tree 12 := .close 4 0x2051215050212150
private theorem box30251_10_gram24_checked : box30251_10_gram24.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram23_left = true :=
  Tree.checkToFrom_close_eq box30251_10_gram24_run (by decide +kernel)

private def box30251_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram23_right.bind (run row30251Orientation.signs 4 0x32108053a0512150))).map Grid.toRows)
private def box30251_10_gram25_run0 : Option (Grid 12) := box30251_10_gram25_run0Rows.map Grid.ofRows
private theorem box30251_10_gram25_run0_eq : (box30251_10_gram23_right.bind (run row30251Orientation.signs 4 0x32108053a0512150)) = box30251_10_gram25_run0 := by decide +kernel

private theorem box30251_10_gram25_run : box30251_10_gram23_right.bind (run row30251Orientation.signs 4 0x32108053a0512150) = box30251_10_gram25_run0 :=
  box30251_10_gram25_run0_eq

private def box30251_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram25_run0 0 0 3 10 (-184920933208459) false).map Grid.toRows)
private def box30251_10_gram25_left : Option (Grid 12) := box30251_10_gram25_leftRows.map Grid.ofRows
private theorem box30251_10_gram25_left_eq : splitChild? row30251Orientation.signs box30251_10_gram25_run0 0 0 3 10 (-184920933208459) false = box30251_10_gram25_left := by decide +kernel

private def box30251_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram25_run0 0 0 3 10 (-184920933208459) true).map Grid.toRows)
private def box30251_10_gram25_right : Option (Grid 12) := box30251_10_gram25_rightRows.map Grid.ofRows
private theorem box30251_10_gram25_right_eq : splitChild? row30251Orientation.signs box30251_10_gram25_run0 0 0 3 10 (-184920933208459) true = box30251_10_gram25_right := by decide +kernel

private def box30251_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram25_left.bind (run row30251Orientation.signs 3 0xa084a85353a7))).map Grid.toRows)
private def box30251_10_gram26_run0 : Option (Grid 12) := box30251_10_gram26_run0Rows.map Grid.ofRows
private theorem box30251_10_gram26_run0_eq : (box30251_10_gram25_left.bind (run row30251Orientation.signs 3 0xa084a85353a7)) = box30251_10_gram26_run0 := by decide +kernel

private theorem box30251_10_gram26_run : box30251_10_gram25_left.bind (run row30251Orientation.signs 3 0xa084a85353a7) = box30251_10_gram26_run0 :=
  box30251_10_gram26_run0_eq

def box30251_10_gram26 : Tree 12 := .close 3 0xa084a85353a7
private theorem box30251_10_gram26_checked : box30251_10_gram26.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram25_left = true :=
  Tree.checkToFrom_close_eq box30251_10_gram26_run (by decide +kernel)

private def box30251_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram25_right.bind (run row30251Orientation.signs 32 0xa084a873876176808760613071203120608780a6a08671a56185a67365737263a06360a28062768171a0326075a3a083a673a063805360a261526052768171a0612053a7608771a572856185a18475a37683a083a67365738073a85387538053768171a0612053a7608784a571a5a18487a375a3a083a853))).map Grid.toRows)
private def box30251_10_gram27_run0 : Option (Grid 12) := box30251_10_gram27_run0Rows.map Grid.ofRows
private theorem box30251_10_gram27_run0_eq : (box30251_10_gram25_right.bind (run row30251Orientation.signs 32 0xa084a873876176808760613071203120608780a6a08671a56185a67365737263a06360a28062768171a0326075a3a083a673a063805360a261526052768171a0612053a7608771a572856185a18475a37683a083a67365738073a85387538053768171a0612053a7608784a571a5a18487a375a3a083a853)) = box30251_10_gram27_run0 := by decide +kernel

private def box30251_10_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram27_run0.bind (run row30251Orientation.signs 28 0xa084a873876176808760613071203120608780a6a08671a56185a67365737263a06360a28062768171a0326075a3a083a673a063805360a2))).map Grid.toRows)
private def box30251_10_gram27_run32 : Option (Grid 12) := box30251_10_gram27_run32Rows.map Grid.ofRows
private theorem box30251_10_gram27_run32_eq : (box30251_10_gram27_run0.bind (run row30251Orientation.signs 28 0xa084a873876176808760613071203120608780a6a08671a56185a67365737263a06360a28062768171a0326075a3a083a673a063805360a2)) = box30251_10_gram27_run32 := by decide +kernel

private theorem box30251_10_gram27_run : box30251_10_gram25_right.bind (run row30251Orientation.signs 60 0xa084a873876176808760613071203120608780a6a08671a56185a67365737263a06360a28062768171a0326075a3a083a673a063805360a261526052768171a0612053a7608771a572856185a18475a37683a083a67365738073a85387538053768171a0612053a7608784a571a5a18487a375a3a083a853) = box30251_10_gram27_run32 :=
  run_from_eq row30251Orientation.signs 32 28 0xa084a873876176808760613071203120608780a6a08671a56185a67365737263a06360a28062768171a0326075a3a083a673a063805360a261526052768171a0612053a7608771a572856185a18475a37683a083a67365738073a85387538053768171a0612053a7608784a571a5a18487a375a3a083a853 box30251_10_gram27_run0_eq (box30251_10_gram27_run32_eq)

def box30251_10_gram27 : Tree 12 := .close 60 0xa084a873876176808760613071203120608780a6a08671a56185a67365737263a06360a28062768171a0326075a3a083a673a063805360a261526052768171a0612053a7608771a572856185a18475a37683a083a67365738073a85387538053768171a0612053a7608784a571a5a18487a375a3a083a853
private theorem box30251_10_gram27_checked : box30251_10_gram27.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram25_right = true :=
  Tree.checkToFrom_close_eq box30251_10_gram27_run (by decide +kernel)

def box30251_10_gram25 : Tree 12 := .split 4 0x32108053a0512150 3 10 (-184920933208459) box30251_10_gram26 box30251_10_gram27
private theorem box30251_10_gram25_checked : box30251_10_gram25.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram23_right = true :=
  Tree.checkToFrom_split_eq box30251_10_gram25_run box30251_10_gram25_left_eq box30251_10_gram25_right_eq box30251_10_gram26_checked box30251_10_gram27_checked

def box30251_10_gram23 : Tree 12 := .split 7 0x8753a1847683807384a587a3a853 0 5 (68964585593736) box30251_10_gram24 box30251_10_gram25
private theorem box30251_10_gram23_checked : box30251_10_gram23.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram22_left = true :=
  Tree.checkToFrom_split_eq box30251_10_gram23_run box30251_10_gram23_left_eq box30251_10_gram23_right_eq box30251_10_gram24_checked box30251_10_gram25_checked

private theorem box30251_10_gram28_run : box30251_10_gram22_right.bind (run row30251Orientation.signs 0 0x0) = box30251_10_gram22_right :=
  run_from_zero row30251Orientation.signs 0 box30251_10_gram22_right

private def box30251_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram22_right 0 0 0 5 (68964585593736) false).map Grid.toRows)
private def box30251_10_gram28_left : Option (Grid 12) := box30251_10_gram28_leftRows.map Grid.ofRows
private theorem box30251_10_gram28_left_eq : splitChild? row30251Orientation.signs box30251_10_gram22_right 0 0 0 5 (68964585593736) false = box30251_10_gram28_left := by decide +kernel

private def box30251_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram22_right 0 0 0 5 (68964585593736) true).map Grid.toRows)
private def box30251_10_gram28_right : Option (Grid 12) := box30251_10_gram28_rightRows.map Grid.ofRows
private theorem box30251_10_gram28_right_eq : splitChild? row30251Orientation.signs box30251_10_gram22_right 0 0 0 5 (68964585593736) true = box30251_10_gram28_right := by decide +kernel

private def box30251_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram28_left.bind (run row30251Orientation.signs 4 0x2051215050212150))).map Grid.toRows)
private def box30251_10_gram29_run0 : Option (Grid 12) := box30251_10_gram29_run0Rows.map Grid.ofRows
private theorem box30251_10_gram29_run0_eq : (box30251_10_gram28_left.bind (run row30251Orientation.signs 4 0x2051215050212150)) = box30251_10_gram29_run0 := by decide +kernel

private theorem box30251_10_gram29_run : box30251_10_gram28_left.bind (run row30251Orientation.signs 4 0x2051215050212150) = box30251_10_gram29_run0 :=
  box30251_10_gram29_run0_eq

def box30251_10_gram29 : Tree 12 := .close 4 0x2051215050212150
private theorem box30251_10_gram29_checked : box30251_10_gram29.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram28_left = true :=
  Tree.checkToFrom_close_eq box30251_10_gram29_run (by decide +kernel)

private def box30251_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram28_right.bind (run row30251Orientation.signs 2 0x32102150))).map Grid.toRows)
private def box30251_10_gram30_run0 : Option (Grid 12) := box30251_10_gram30_run0Rows.map Grid.ofRows
private theorem box30251_10_gram30_run0_eq : (box30251_10_gram28_right.bind (run row30251Orientation.signs 2 0x32102150)) = box30251_10_gram30_run0 := by decide +kernel

private theorem box30251_10_gram30_run : box30251_10_gram28_right.bind (run row30251Orientation.signs 2 0x32102150) = box30251_10_gram30_run0 :=
  box30251_10_gram30_run0_eq

private def box30251_10_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram30_run0 0 0 3 5 (-47336463770566) false).map Grid.toRows)
private def box30251_10_gram30_left : Option (Grid 12) := box30251_10_gram30_leftRows.map Grid.ofRows
private theorem box30251_10_gram30_left_eq : splitChild? row30251Orientation.signs box30251_10_gram30_run0 0 0 3 5 (-47336463770566) false = box30251_10_gram30_left := by decide +kernel

private def box30251_10_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram30_run0 0 0 3 5 (-47336463770566) true).map Grid.toRows)
private def box30251_10_gram30_right : Option (Grid 12) := box30251_10_gram30_rightRows.map Grid.ofRows
private theorem box30251_10_gram30_right_eq : splitChild? row30251Orientation.signs box30251_10_gram30_run0 0 0 3 5 (-47336463770566) true = box30251_10_gram30_right := by decide +kernel

private def box30251_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram30_left.bind (run row30251Orientation.signs 12 0xa0517130a120a0513180a0838073875375a3a85380536053))).map Grid.toRows)
private def box30251_10_gram31_run0 : Option (Grid 12) := box30251_10_gram31_run0Rows.map Grid.ofRows
private theorem box30251_10_gram31_run0_eq : (box30251_10_gram30_left.bind (run row30251Orientation.signs 12 0xa0517130a120a0513180a0838073875375a3a85380536053)) = box30251_10_gram31_run0 := by decide +kernel

private theorem box30251_10_gram31_run : box30251_10_gram30_left.bind (run row30251Orientation.signs 12 0xa0517130a120a0513180a0838073875375a3a85380536053) = box30251_10_gram31_run0 :=
  box30251_10_gram31_run0_eq

private def box30251_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram31_run0 0 0 3 10 (-139059443395828) false).map Grid.toRows)
private def box30251_10_gram31_left : Option (Grid 12) := box30251_10_gram31_leftRows.map Grid.ofRows
private theorem box30251_10_gram31_left_eq : splitChild? row30251Orientation.signs box30251_10_gram31_run0 0 0 3 10 (-139059443395828) false = box30251_10_gram31_left := by decide +kernel

private def box30251_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram31_run0 0 0 3 10 (-139059443395828) true).map Grid.toRows)
private def box30251_10_gram31_right : Option (Grid 12) := box30251_10_gram31_rightRows.map Grid.ofRows
private theorem box30251_10_gram31_right_eq : splitChild? row30251Orientation.signs box30251_10_gram31_run0 0 0 3 10 (-139059443395828) true = box30251_10_gram31_right := by decide +kernel

private def box30251_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram31_left.bind (run row30251Orientation.signs 32 0xa62060a5a065a083a67365738063506360a2658260527681a0516130a1207120312061858265a083a673657380737263875332707650725071a5728575a3a853))).map Grid.toRows)
private def box30251_10_gram32_run0 : Option (Grid 12) := box30251_10_gram32_run0Rows.map Grid.ofRows
private theorem box30251_10_gram32_run0_eq : (box30251_10_gram31_left.bind (run row30251Orientation.signs 32 0xa62060a5a065a083a67365738063506360a2658260527681a0516130a1207120312061858265a083a673657380737263875332707650725071a5728575a3a853)) = box30251_10_gram32_run0 := by decide +kernel

private theorem box30251_10_gram32_run : box30251_10_gram31_left.bind (run row30251Orientation.signs 32 0xa62060a5a065a083a67365738063506360a2658260527681a0516130a1207120312061858265a083a673657380737263875332707650725071a5728575a3a853) = box30251_10_gram32_run0 :=
  box30251_10_gram32_run0_eq

def box30251_10_gram32 : Tree 12 := .close 32 0xa62060a5a065a083a67365738063506360a2658260527681a0516130a1207120312061858265a083a673657380737263875332707650725071a5728575a3a853
private theorem box30251_10_gram32_checked : box30251_10_gram32.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram31_left = true :=
  Tree.checkToFrom_close_eq box30251_10_gram32_run (by decide +kernel)

private def box30251_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram31_right.bind (run row30251Orientation.signs 9 0x30626052321031a565737650a12075a3a083))).map Grid.toRows)
private def box30251_10_gram33_run0 : Option (Grid 12) := box30251_10_gram33_run0Rows.map Grid.ofRows
private theorem box30251_10_gram33_run0_eq : (box30251_10_gram31_right.bind (run row30251Orientation.signs 9 0x30626052321031a565737650a12075a3a083)) = box30251_10_gram33_run0 := by decide +kernel

private theorem box30251_10_gram33_run : box30251_10_gram31_right.bind (run row30251Orientation.signs 9 0x30626052321031a565737650a12075a3a083) = box30251_10_gram33_run0 :=
  box30251_10_gram33_run0_eq

def box30251_10_gram33 : Tree 12 := .close 9 0x30626052321031a565737650a12075a3a083
private theorem box30251_10_gram33_checked : box30251_10_gram33.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram31_right = true :=
  Tree.checkToFrom_close_eq box30251_10_gram33_run (by decide +kernel)

def box30251_10_gram31 : Tree 12 := .split 12 0xa0517130a120a0513180a0838073875375a3a85380536053 3 10 (-139059443395828) box30251_10_gram32 box30251_10_gram33
private theorem box30251_10_gram31_checked : box30251_10_gram31.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram30_left = true :=
  Tree.checkToFrom_split_eq box30251_10_gram31_run box30251_10_gram31_left_eq box30251_10_gram31_right_eq box30251_10_gram32_checked box30251_10_gram33_checked

private def box30251_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram30_right.bind (run row30251Orientation.signs 25 0x613031206185657360a232607650a083a673806360a27650a083806360536052a6736573a05176b8a18475a3a85387538053))).map Grid.toRows)
private def box30251_10_gram34_run0 : Option (Grid 12) := box30251_10_gram34_run0Rows.map Grid.ofRows
private theorem box30251_10_gram34_run0_eq : (box30251_10_gram30_right.bind (run row30251Orientation.signs 25 0x613031206185657360a232607650a083a673806360a27650a083806360536052a6736573a05176b8a18475a3a85387538053)) = box30251_10_gram34_run0 := by decide +kernel

private theorem box30251_10_gram34_run : box30251_10_gram30_right.bind (run row30251Orientation.signs 25 0x613031206185657360a232607650a083a673806360a27650a083806360536052a6736573a05176b8a18475a3a85387538053) = box30251_10_gram34_run0 :=
  box30251_10_gram34_run0_eq

def box30251_10_gram34 : Tree 12 := .close 25 0x613031206185657360a232607650a083a673806360a27650a083806360536052a6736573a05176b8a18475a3a85387538053
private theorem box30251_10_gram34_checked : box30251_10_gram34.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram30_right = true :=
  Tree.checkToFrom_close_eq box30251_10_gram34_run (by decide +kernel)

def box30251_10_gram30 : Tree 12 := .split 2 0x32102150 3 5 (-47336463770566) box30251_10_gram31 box30251_10_gram34
private theorem box30251_10_gram30_checked : box30251_10_gram30.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram28_right = true :=
  Tree.checkToFrom_split_eq box30251_10_gram30_run box30251_10_gram30_left_eq box30251_10_gram30_right_eq box30251_10_gram31_checked box30251_10_gram34_checked

def box30251_10_gram28 : Tree 12 := .split 0 0x0 0 5 (68964585593736) box30251_10_gram29 box30251_10_gram30
private theorem box30251_10_gram28_checked : box30251_10_gram28.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram22_right = true :=
  Tree.checkToFrom_split_eq box30251_10_gram28_run box30251_10_gram28_left_eq box30251_10_gram28_right_eq box30251_10_gram29_checked box30251_10_gram30_checked

def box30251_10_gram22 : Tree 12 := .split 1 0x3180 3 10 (-161990188302143) box30251_10_gram23 box30251_10_gram28
private theorem box30251_10_gram22_checked : box30251_10_gram22.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram10_right = true :=
  Tree.checkToFrom_split_eq box30251_10_gram22_run box30251_10_gram22_left_eq box30251_10_gram22_right_eq box30251_10_gram23_checked box30251_10_gram28_checked

def box30251_10_gram10 : Tree 12 := .split 0 0x0 3 5 (-70267208676881) box30251_10_gram11 box30251_10_gram22
private theorem box30251_10_gram10_checked : box30251_10_gram10.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram9_left = true :=
  Tree.checkToFrom_split_eq box30251_10_gram10_run box30251_10_gram10_left_eq box30251_10_gram10_right_eq box30251_10_gram11_checked box30251_10_gram22_checked

private def box30251_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram9_right.bind (run row30251Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30251_10_gram35_run0 : Option (Grid 12) := box30251_10_gram35_run0Rows.map Grid.ofRows
private theorem box30251_10_gram35_run0_eq : (box30251_10_gram9_right.bind (run row30251Orientation.signs 1 0x6052)) = box30251_10_gram35_run0 := by decide +kernel

private theorem box30251_10_gram35_run : box30251_10_gram9_right.bind (run row30251Orientation.signs 1 0x6052) = box30251_10_gram35_run0 :=
  box30251_10_gram35_run0_eq

private def box30251_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram35_run0 0 0 3 5 (-70267208676881) false).map Grid.toRows)
private def box30251_10_gram35_left : Option (Grid 12) := box30251_10_gram35_leftRows.map Grid.ofRows
private theorem box30251_10_gram35_left_eq : splitChild? row30251Orientation.signs box30251_10_gram35_run0 0 0 3 5 (-70267208676881) false = box30251_10_gram35_left := by decide +kernel

private def box30251_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram35_run0 0 0 3 5 (-70267208676881) true).map Grid.toRows)
private def box30251_10_gram35_right : Option (Grid 12) := box30251_10_gram35_rightRows.map Grid.ofRows
private theorem box30251_10_gram35_right_eq : splitChild? row30251Orientation.signs box30251_10_gram35_run0 0 0 3 5 (-70267208676881) true = box30251_10_gram35_right := by decide +kernel

private def box30251_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram35_left.bind (run row30251Orientation.signs 3 0x513053a77530))).map Grid.toRows)
private def box30251_10_gram36_run0 : Option (Grid 12) := box30251_10_gram36_run0Rows.map Grid.ofRows
private theorem box30251_10_gram36_run0_eq : (box30251_10_gram35_left.bind (run row30251Orientation.signs 3 0x513053a77530)) = box30251_10_gram36_run0 := by decide +kernel

private theorem box30251_10_gram36_run : box30251_10_gram35_left.bind (run row30251Orientation.signs 3 0x513053a77530) = box30251_10_gram36_run0 :=
  box30251_10_gram36_run0_eq

def box30251_10_gram36 : Tree 12 := .close 3 0x513053a77530
private theorem box30251_10_gram36_checked : box30251_10_gram36.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram35_left = true :=
  Tree.checkToFrom_close_eq box30251_10_gram36_run (by decide +kernel)

private def box30251_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram35_right.bind (run row30251Orientation.signs 2 0x80536053))).map Grid.toRows)
private def box30251_10_gram37_run0 : Option (Grid 12) := box30251_10_gram37_run0Rows.map Grid.ofRows
private theorem box30251_10_gram37_run0_eq : (box30251_10_gram35_right.bind (run row30251Orientation.signs 2 0x80536053)) = box30251_10_gram37_run0 := by decide +kernel

private theorem box30251_10_gram37_run : box30251_10_gram35_right.bind (run row30251Orientation.signs 2 0x80536053) = box30251_10_gram37_run0 :=
  box30251_10_gram37_run0_eq

private def box30251_10_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram37_run0 0 0 3 10 (-161990188302143) false).map Grid.toRows)
private def box30251_10_gram37_left : Option (Grid 12) := box30251_10_gram37_leftRows.map Grid.ofRows
private theorem box30251_10_gram37_left_eq : splitChild? row30251Orientation.signs box30251_10_gram37_run0 0 0 3 10 (-161990188302143) false = box30251_10_gram37_left := by decide +kernel

private def box30251_10_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram37_run0 0 0 3 10 (-161990188302143) true).map Grid.toRows)
private def box30251_10_gram37_right : Option (Grid 12) := box30251_10_gram37_rightRows.map Grid.ofRows
private theorem box30251_10_gram37_right_eq : splitChild? row30251Orientation.signs box30251_10_gram37_run0 0 0 3 10 (-161990188302143) true = box30251_10_gram37_right := by decide +kernel

private def box30251_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram37_left.bind (run row30251Orientation.signs 4 0x7680807387a3a853))).map Grid.toRows)
private def box30251_10_gram38_run0 : Option (Grid 12) := box30251_10_gram38_run0Rows.map Grid.ofRows
private theorem box30251_10_gram38_run0_eq : (box30251_10_gram37_left.bind (run row30251Orientation.signs 4 0x7680807387a3a853)) = box30251_10_gram38_run0 := by decide +kernel

private theorem box30251_10_gram38_run : box30251_10_gram37_left.bind (run row30251Orientation.signs 4 0x7680807387a3a853) = box30251_10_gram38_run0 :=
  box30251_10_gram38_run0_eq

private def box30251_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram38_run0 0 0 0 5 (148460458350314) false).map Grid.toRows)
private def box30251_10_gram38_left : Option (Grid 12) := box30251_10_gram38_leftRows.map Grid.ofRows
private theorem box30251_10_gram38_left_eq : splitChild? row30251Orientation.signs box30251_10_gram38_run0 0 0 0 5 (148460458350314) false = box30251_10_gram38_left := by decide +kernel

private def box30251_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram38_run0 0 0 0 5 (148460458350314) true).map Grid.toRows)
private def box30251_10_gram38_right : Option (Grid 12) := box30251_10_gram38_rightRows.map Grid.ofRows
private theorem box30251_10_gram38_right_eq : splitChild? row30251Orientation.signs box30251_10_gram38_run0 0 0 0 5 (148460458350314) true = box30251_10_gram38_right := by decide +kernel

private theorem box30251_10_gram39_run : box30251_10_gram38_left.bind (run row30251Orientation.signs 0 0x0) = box30251_10_gram38_left :=
  run_from_zero row30251Orientation.signs 0 box30251_10_gram38_left

private def box30251_10_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram38_left 0 0 3 10 (-184920933208459) false).map Grid.toRows)
private def box30251_10_gram39_left : Option (Grid 12) := box30251_10_gram39_leftRows.map Grid.ofRows
private theorem box30251_10_gram39_left_eq : splitChild? row30251Orientation.signs box30251_10_gram38_left 0 0 3 10 (-184920933208459) false = box30251_10_gram39_left := by decide +kernel

private def box30251_10_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram38_left 0 0 3 10 (-184920933208459) true).map Grid.toRows)
private def box30251_10_gram39_right : Option (Grid 12) := box30251_10_gram39_rightRows.map Grid.ofRows
private theorem box30251_10_gram39_right_eq : splitChild? row30251Orientation.signs box30251_10_gram38_left 0 0 3 10 (-184920933208459) true = box30251_10_gram39_right := by decide +kernel

private def box30251_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram39_left.bind (run row30251Orientation.signs 3 0xa084a85353a7))).map Grid.toRows)
private def box30251_10_gram40_run0 : Option (Grid 12) := box30251_10_gram40_run0Rows.map Grid.ofRows
private theorem box30251_10_gram40_run0_eq : (box30251_10_gram39_left.bind (run row30251Orientation.signs 3 0xa084a85353a7)) = box30251_10_gram40_run0 := by decide +kernel

private theorem box30251_10_gram40_run : box30251_10_gram39_left.bind (run row30251Orientation.signs 3 0xa084a85353a7) = box30251_10_gram40_run0 :=
  box30251_10_gram40_run0_eq

def box30251_10_gram40 : Tree 12 := .close 3 0xa084a85353a7
private theorem box30251_10_gram40_checked : box30251_10_gram40.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram39_left = true :=
  Tree.checkToFrom_close_eq box30251_10_gram40_run (by decide +kernel)

private def box30251_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram39_right.bind (run row30251Orientation.signs 9 0x708680a3708360a2a062608787a3a083a673))).map Grid.toRows)
private def box30251_10_gram41_run0 : Option (Grid 12) := box30251_10_gram41_run0Rows.map Grid.ofRows
private theorem box30251_10_gram41_run0_eq : (box30251_10_gram39_right.bind (run row30251Orientation.signs 9 0x708680a3708360a2a062608787a3a083a673)) = box30251_10_gram41_run0 := by decide +kernel

private theorem box30251_10_gram41_run : box30251_10_gram39_right.bind (run row30251Orientation.signs 9 0x708680a3708360a2a062608787a3a083a673) = box30251_10_gram41_run0 :=
  box30251_10_gram41_run0_eq

def box30251_10_gram41 : Tree 12 := .close 9 0x708680a3708360a2a062608787a3a083a673
private theorem box30251_10_gram41_checked : box30251_10_gram41.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram39_right = true :=
  Tree.checkToFrom_close_eq box30251_10_gram41_run (by decide +kernel)

def box30251_10_gram39 : Tree 12 := .split 0 0x0 3 10 (-184920933208459) box30251_10_gram40 box30251_10_gram41
private theorem box30251_10_gram39_checked : box30251_10_gram39.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram38_left = true :=
  Tree.checkToFrom_split_eq box30251_10_gram39_run box30251_10_gram39_left_eq box30251_10_gram39_right_eq box30251_10_gram40_checked box30251_10_gram41_checked

private def box30251_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram38_right.bind (run row30251Orientation.signs 1 0x8150))).map Grid.toRows)
private def box30251_10_gram42_run0 : Option (Grid 12) := box30251_10_gram42_run0Rows.map Grid.ofRows
private theorem box30251_10_gram42_run0_eq : (box30251_10_gram38_right.bind (run row30251Orientation.signs 1 0x8150)) = box30251_10_gram42_run0 := by decide +kernel

private theorem box30251_10_gram42_run : box30251_10_gram38_right.bind (run row30251Orientation.signs 1 0x8150) = box30251_10_gram42_run0 :=
  box30251_10_gram42_run0_eq

def box30251_10_gram42 : Tree 12 := .close 1 0x8150
private theorem box30251_10_gram42_checked : box30251_10_gram42.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram38_right = true :=
  Tree.checkToFrom_close_eq box30251_10_gram42_run (by decide +kernel)

def box30251_10_gram38 : Tree 12 := .split 4 0x7680807387a3a853 0 5 (148460458350314) box30251_10_gram39 box30251_10_gram42
private theorem box30251_10_gram38_checked : box30251_10_gram38.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram37_left = true :=
  Tree.checkToFrom_split_eq box30251_10_gram38_run box30251_10_gram38_left_eq box30251_10_gram38_right_eq box30251_10_gram39_checked box30251_10_gram42_checked

private def box30251_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram37_right.bind (run row30251Orientation.signs 4 0xa673768087a375a3))).map Grid.toRows)
private def box30251_10_gram43_run0 : Option (Grid 12) := box30251_10_gram43_run0Rows.map Grid.ofRows
private theorem box30251_10_gram43_run0_eq : (box30251_10_gram37_right.bind (run row30251Orientation.signs 4 0xa673768087a375a3)) = box30251_10_gram43_run0 := by decide +kernel

private theorem box30251_10_gram43_run : box30251_10_gram37_right.bind (run row30251Orientation.signs 4 0xa673768087a375a3) = box30251_10_gram43_run0 :=
  box30251_10_gram43_run0_eq

private def box30251_10_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram43_run0 0 0 0 5 (158082319052708) false).map Grid.toRows)
private def box30251_10_gram43_left : Option (Grid 12) := box30251_10_gram43_leftRows.map Grid.ofRows
private theorem box30251_10_gram43_left_eq : splitChild? row30251Orientation.signs box30251_10_gram43_run0 0 0 0 5 (158082319052708) false = box30251_10_gram43_left := by decide +kernel

private def box30251_10_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram43_run0 0 0 0 5 (158082319052708) true).map Grid.toRows)
private def box30251_10_gram43_right : Option (Grid 12) := box30251_10_gram43_rightRows.map Grid.ofRows
private theorem box30251_10_gram43_right_eq : splitChild? row30251Orientation.signs box30251_10_gram43_run0 0 0 0 5 (158082319052708) true = box30251_10_gram43_right := by decide +kernel

private def box30251_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram43_left.bind (run row30251Orientation.signs 3 0xa051a1822150))).map Grid.toRows)
private def box30251_10_gram44_run0 : Option (Grid 12) := box30251_10_gram44_run0Rows.map Grid.ofRows
private theorem box30251_10_gram44_run0_eq : (box30251_10_gram43_left.bind (run row30251Orientation.signs 3 0xa051a1822150)) = box30251_10_gram44_run0 := by decide +kernel

private theorem box30251_10_gram44_run : box30251_10_gram43_left.bind (run row30251Orientation.signs 3 0xa051a1822150) = box30251_10_gram44_run0 :=
  box30251_10_gram44_run0_eq

private def box30251_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram44_run0 0 0 3 5 (-47336463770566) false).map Grid.toRows)
private def box30251_10_gram44_left : Option (Grid 12) := box30251_10_gram44_leftRows.map Grid.ofRows
private theorem box30251_10_gram44_left_eq : splitChild? row30251Orientation.signs box30251_10_gram44_run0 0 0 3 5 (-47336463770566) false = box30251_10_gram44_left := by decide +kernel

private def box30251_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram44_run0 0 0 3 5 (-47336463770566) true).map Grid.toRows)
private def box30251_10_gram44_right : Option (Grid 12) := box30251_10_gram44_rightRows.map Grid.ofRows
private theorem box30251_10_gram44_right_eq : splitChild? row30251Orientation.signs box30251_10_gram44_run0 0 0 3 5 (-47336463770566) true = box30251_10_gram44_right := by decide +kernel

private def box30251_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram44_left.bind (run row30251Orientation.signs 16 0xa086a68580a3a083a67380636053a0626052768065206573a853875380536053))).map Grid.toRows)
private def box30251_10_gram45_run0 : Option (Grid 12) := box30251_10_gram45_run0Rows.map Grid.ofRows
private theorem box30251_10_gram45_run0_eq : (box30251_10_gram44_left.bind (run row30251Orientation.signs 16 0xa086a68580a3a083a67380636053a0626052768065206573a853875380536053)) = box30251_10_gram45_run0 := by decide +kernel

private theorem box30251_10_gram45_run : box30251_10_gram44_left.bind (run row30251Orientation.signs 16 0xa086a68580a3a083a67380636053a0626052768065206573a853875380536053) = box30251_10_gram45_run0 :=
  box30251_10_gram45_run0_eq

def box30251_10_gram45 : Tree 12 := .close 16 0xa086a68580a3a083a67380636053a0626052768065206573a853875380536053
private theorem box30251_10_gram45_checked : box30251_10_gram45.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram44_left = true :=
  Tree.checkToFrom_close_eq box30251_10_gram45_run (by decide +kernel)

private def box30251_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram44_right.bind (run row30251Orientation.signs 14 0xa680a620a083a6738063a0626052a0517680a698a1846573a8538053))).map Grid.toRows)
private def box30251_10_gram46_run0 : Option (Grid 12) := box30251_10_gram46_run0Rows.map Grid.ofRows
private theorem box30251_10_gram46_run0_eq : (box30251_10_gram44_right.bind (run row30251Orientation.signs 14 0xa680a620a083a6738063a0626052a0517680a698a1846573a8538053)) = box30251_10_gram46_run0 := by decide +kernel

private theorem box30251_10_gram46_run : box30251_10_gram44_right.bind (run row30251Orientation.signs 14 0xa680a620a083a6738063a0626052a0517680a698a1846573a8538053) = box30251_10_gram46_run0 :=
  box30251_10_gram46_run0_eq

def box30251_10_gram46 : Tree 12 := .close 14 0xa680a620a083a6738063a0626052a0517680a698a1846573a8538053
private theorem box30251_10_gram46_checked : box30251_10_gram46.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram44_right = true :=
  Tree.checkToFrom_close_eq box30251_10_gram46_run (by decide +kernel)

def box30251_10_gram44 : Tree 12 := .split 3 0xa051a1822150 3 5 (-47336463770566) box30251_10_gram45 box30251_10_gram46
private theorem box30251_10_gram44_checked : box30251_10_gram44.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram43_left = true :=
  Tree.checkToFrom_split_eq box30251_10_gram44_run box30251_10_gram44_left_eq box30251_10_gram44_right_eq box30251_10_gram45_checked box30251_10_gram46_checked

private def box30251_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram43_right.bind (run row30251Orientation.signs 3 0x108580636052))).map Grid.toRows)
private def box30251_10_gram47_run0 : Option (Grid 12) := box30251_10_gram47_run0Rows.map Grid.ofRows
private theorem box30251_10_gram47_run0_eq : (box30251_10_gram43_right.bind (run row30251Orientation.signs 3 0x108580636052)) = box30251_10_gram47_run0 := by decide +kernel

private theorem box30251_10_gram47_run : box30251_10_gram43_right.bind (run row30251Orientation.signs 3 0x108580636052) = box30251_10_gram47_run0 :=
  box30251_10_gram47_run0_eq

def box30251_10_gram47 : Tree 12 := .close 3 0x108580636052
private theorem box30251_10_gram47_checked : box30251_10_gram47.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram43_right = true :=
  Tree.checkToFrom_close_eq box30251_10_gram47_run (by decide +kernel)

def box30251_10_gram43 : Tree 12 := .split 4 0xa673768087a375a3 0 5 (158082319052708) box30251_10_gram44 box30251_10_gram47
private theorem box30251_10_gram43_checked : box30251_10_gram43.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram37_right = true :=
  Tree.checkToFrom_split_eq box30251_10_gram43_run box30251_10_gram43_left_eq box30251_10_gram43_right_eq box30251_10_gram44_checked box30251_10_gram47_checked

def box30251_10_gram37 : Tree 12 := .split 2 0x80536053 3 10 (-161990188302143) box30251_10_gram38 box30251_10_gram43
private theorem box30251_10_gram37_checked : box30251_10_gram37.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram35_right = true :=
  Tree.checkToFrom_split_eq box30251_10_gram37_run box30251_10_gram37_left_eq box30251_10_gram37_right_eq box30251_10_gram38_checked box30251_10_gram43_checked

def box30251_10_gram35 : Tree 12 := .split 1 0x6052 3 5 (-70267208676881) box30251_10_gram36 box30251_10_gram37
private theorem box30251_10_gram35_checked : box30251_10_gram35.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram9_right = true :=
  Tree.checkToFrom_split_eq box30251_10_gram35_run box30251_10_gram35_left_eq box30251_10_gram35_right_eq box30251_10_gram36_checked box30251_10_gram37_checked

def box30251_10_gram9 : Tree 12 := .split 0 0x0 0 5 (113523452323222) box30251_10_gram10 box30251_10_gram35
private theorem box30251_10_gram9_checked : box30251_10_gram9.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram8_left = true :=
  Tree.checkToFrom_split_eq box30251_10_gram9_run box30251_10_gram9_left_eq box30251_10_gram9_right_eq box30251_10_gram10_checked box30251_10_gram35_checked

private theorem box30251_10_gram48_run : box30251_10_gram8_right.bind (run row30251Orientation.signs 0 0x0) = box30251_10_gram8_right :=
  run_from_zero row30251Orientation.signs 0 box30251_10_gram8_right

private def box30251_10_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram8_right 0 0 0 5 (113523452323222) false).map Grid.toRows)
private def box30251_10_gram48_left : Option (Grid 12) := box30251_10_gram48_leftRows.map Grid.ofRows
private theorem box30251_10_gram48_left_eq : splitChild? row30251Orientation.signs box30251_10_gram8_right 0 0 0 5 (113523452323222) false = box30251_10_gram48_left := by decide +kernel

private def box30251_10_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram8_right 0 0 0 5 (113523452323222) true).map Grid.toRows)
private def box30251_10_gram48_right : Option (Grid 12) := box30251_10_gram48_rightRows.map Grid.ofRows
private theorem box30251_10_gram48_right_eq : splitChild? row30251Orientation.signs box30251_10_gram8_right 0 0 0 5 (113523452323222) true = box30251_10_gram48_right := by decide +kernel

private def box30251_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram48_left.bind (run row30251Orientation.signs 2 0xa0522150))).map Grid.toRows)
private def box30251_10_gram49_run0 : Option (Grid 12) := box30251_10_gram49_run0Rows.map Grid.ofRows
private theorem box30251_10_gram49_run0_eq : (box30251_10_gram48_left.bind (run row30251Orientation.signs 2 0xa0522150)) = box30251_10_gram49_run0 := by decide +kernel

private theorem box30251_10_gram49_run : box30251_10_gram48_left.bind (run row30251Orientation.signs 2 0xa0522150) = box30251_10_gram49_run0 :=
  box30251_10_gram49_run0_eq

private def box30251_10_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram49_run0 0 0 3 5 (-70267208676881) false).map Grid.toRows)
private def box30251_10_gram49_left : Option (Grid 12) := box30251_10_gram49_leftRows.map Grid.ofRows
private theorem box30251_10_gram49_left_eq : splitChild? row30251Orientation.signs box30251_10_gram49_run0 0 0 3 5 (-70267208676881) false = box30251_10_gram49_left := by decide +kernel

private def box30251_10_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram49_run0 0 0 3 5 (-70267208676881) true).map Grid.toRows)
private def box30251_10_gram49_right : Option (Grid 12) := box30251_10_gram49_rightRows.map Grid.ofRows
private theorem box30251_10_gram49_right_eq : splitChild? row30251Orientation.signs box30251_10_gram49_run0 0 0 3 5 (-70267208676881) true = box30251_10_gram49_right := by decide +kernel

private def box30251_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram49_left.bind (run row30251Orientation.signs 1 0x6153))).map Grid.toRows)
private def box30251_10_gram50_run0 : Option (Grid 12) := box30251_10_gram50_run0Rows.map Grid.ofRows
private theorem box30251_10_gram50_run0_eq : (box30251_10_gram49_left.bind (run row30251Orientation.signs 1 0x6153)) = box30251_10_gram50_run0 := by decide +kernel

private theorem box30251_10_gram50_run : box30251_10_gram49_left.bind (run row30251Orientation.signs 1 0x6153) = box30251_10_gram50_run0 :=
  box30251_10_gram50_run0_eq

private def box30251_10_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram50_run0 0 0 3 10 (-70267208676881) false).map Grid.toRows)
private def box30251_10_gram50_left : Option (Grid 12) := box30251_10_gram50_leftRows.map Grid.ofRows
private theorem box30251_10_gram50_left_eq : splitChild? row30251Orientation.signs box30251_10_gram50_run0 0 0 3 10 (-70267208676881) false = box30251_10_gram50_left := by decide +kernel

private def box30251_10_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram50_run0 0 0 3 10 (-70267208676881) true).map Grid.toRows)
private def box30251_10_gram50_right : Option (Grid 12) := box30251_10_gram50_rightRows.map Grid.ofRows
private theorem box30251_10_gram50_right_eq : splitChild? row30251Orientation.signs box30251_10_gram50_run0 0 0 3 10 (-70267208676881) true = box30251_10_gram50_right := by decide +kernel

private def box30251_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram50_left.bind (run row30251Orientation.signs 8 0xa852a6528265658282a575a3a673a853))).map Grid.toRows)
private def box30251_10_gram51_run0 : Option (Grid 12) := box30251_10_gram51_run0Rows.map Grid.ofRows
private theorem box30251_10_gram51_run0_eq : (box30251_10_gram50_left.bind (run row30251Orientation.signs 8 0xa852a6528265658282a575a3a673a853)) = box30251_10_gram51_run0 := by decide +kernel

private theorem box30251_10_gram51_run : box30251_10_gram50_left.bind (run row30251Orientation.signs 8 0xa852a6528265658282a575a3a673a853) = box30251_10_gram51_run0 :=
  box30251_10_gram51_run0_eq

private def box30251_10_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram51_run0 0 0 0 5 (68964585593736) false).map Grid.toRows)
private def box30251_10_gram51_left : Option (Grid 12) := box30251_10_gram51_leftRows.map Grid.ofRows
private theorem box30251_10_gram51_left_eq : splitChild? row30251Orientation.signs box30251_10_gram51_run0 0 0 0 5 (68964585593736) false = box30251_10_gram51_left := by decide +kernel

private def box30251_10_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram51_run0 0 0 0 5 (68964585593736) true).map Grid.toRows)
private def box30251_10_gram51_right : Option (Grid 12) := box30251_10_gram51_rightRows.map Grid.ofRows
private theorem box30251_10_gram51_right_eq : splitChild? row30251Orientation.signs box30251_10_gram51_run0 0 0 0 5 (68964585593736) true = box30251_10_gram51_right := by decide +kernel

private def box30251_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram51_left.bind (run row30251Orientation.signs 4 0x2051215050212150))).map Grid.toRows)
private def box30251_10_gram52_run0 : Option (Grid 12) := box30251_10_gram52_run0Rows.map Grid.ofRows
private theorem box30251_10_gram52_run0_eq : (box30251_10_gram51_left.bind (run row30251Orientation.signs 4 0x2051215050212150)) = box30251_10_gram52_run0 := by decide +kernel

private theorem box30251_10_gram52_run : box30251_10_gram51_left.bind (run row30251Orientation.signs 4 0x2051215050212150) = box30251_10_gram52_run0 :=
  box30251_10_gram52_run0_eq

def box30251_10_gram52 : Tree 12 := .close 4 0x2051215050212150
private theorem box30251_10_gram52_checked : box30251_10_gram52.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram51_left = true :=
  Tree.checkToFrom_close_eq box30251_10_gram52_run (by decide +kernel)

private def box30251_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram51_right.bind (run row30251Orientation.signs 8 0xa051a18680a5a05161206053a1822150))).map Grid.toRows)
private def box30251_10_gram53_run0 : Option (Grid 12) := box30251_10_gram53_run0Rows.map Grid.ofRows
private theorem box30251_10_gram53_run0_eq : (box30251_10_gram51_right.bind (run row30251Orientation.signs 8 0xa051a18680a5a05161206053a1822150)) = box30251_10_gram53_run0 := by decide +kernel

private theorem box30251_10_gram53_run : box30251_10_gram51_right.bind (run row30251Orientation.signs 8 0xa051a18680a5a05161206053a1822150) = box30251_10_gram53_run0 :=
  box30251_10_gram53_run0_eq

private def box30251_10_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram53_run0 0 0 3 5 (-93197953583197) false).map Grid.toRows)
private def box30251_10_gram53_left : Option (Grid 12) := box30251_10_gram53_leftRows.map Grid.ofRows
private theorem box30251_10_gram53_left_eq : splitChild? row30251Orientation.signs box30251_10_gram53_run0 0 0 3 5 (-93197953583197) false = box30251_10_gram53_left := by decide +kernel

private def box30251_10_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram53_run0 0 0 3 5 (-93197953583197) true).map Grid.toRows)
private def box30251_10_gram53_right : Option (Grid 12) := box30251_10_gram53_rightRows.map Grid.ofRows
private theorem box30251_10_gram53_right_eq : splitChild? row30251Orientation.signs box30251_10_gram53_run0 0 0 3 5 (-93197953583197) true = box30251_10_gram53_right := by decide +kernel

private def box30251_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram53_left.bind (run row30251Orientation.signs 8 0x807387a0a87080a3a0838073a8538753))).map Grid.toRows)
private def box30251_10_gram54_run0 : Option (Grid 12) := box30251_10_gram54_run0Rows.map Grid.ofRows
private theorem box30251_10_gram54_run0_eq : (box30251_10_gram53_left.bind (run row30251Orientation.signs 8 0x807387a0a87080a3a0838073a8538753)) = box30251_10_gram54_run0 := by decide +kernel

private theorem box30251_10_gram54_run : box30251_10_gram53_left.bind (run row30251Orientation.signs 8 0x807387a0a87080a3a0838073a8538753) = box30251_10_gram54_run0 :=
  box30251_10_gram54_run0_eq

def box30251_10_gram54 : Tree 12 := .close 8 0x807387a0a87080a3a0838073a8538753
private theorem box30251_10_gram54_checked : box30251_10_gram54.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram53_left = true :=
  Tree.checkToFrom_close_eq box30251_10_gram54_run (by decide +kernel)

private def box30251_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram53_right.bind (run row30251Orientation.signs 23 0x86a0a630a620a08780a37083a673807387536032a051768087303210a18631a575a380a3a0838073a85387536153))).map Grid.toRows)
private def box30251_10_gram55_run0 : Option (Grid 12) := box30251_10_gram55_run0Rows.map Grid.ofRows
private theorem box30251_10_gram55_run0_eq : (box30251_10_gram53_right.bind (run row30251Orientation.signs 23 0x86a0a630a620a08780a37083a673807387536032a051768087303210a18631a575a380a3a0838073a85387536153)) = box30251_10_gram55_run0 := by decide +kernel

private theorem box30251_10_gram55_run : box30251_10_gram53_right.bind (run row30251Orientation.signs 23 0x86a0a630a620a08780a37083a673807387536032a051768087303210a18631a575a380a3a0838073a85387536153) = box30251_10_gram55_run0 :=
  box30251_10_gram55_run0_eq

def box30251_10_gram55 : Tree 12 := .close 23 0x86a0a630a620a08780a37083a673807387536032a051768087303210a18631a575a380a3a0838073a85387536153
private theorem box30251_10_gram55_checked : box30251_10_gram55.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram53_right = true :=
  Tree.checkToFrom_close_eq box30251_10_gram55_run (by decide +kernel)

def box30251_10_gram53 : Tree 12 := .split 8 0xa051a18680a5a05161206053a1822150 3 5 (-93197953583197) box30251_10_gram54 box30251_10_gram55
private theorem box30251_10_gram53_checked : box30251_10_gram53.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram51_right = true :=
  Tree.checkToFrom_split_eq box30251_10_gram53_run box30251_10_gram53_left_eq box30251_10_gram53_right_eq box30251_10_gram54_checked box30251_10_gram55_checked

def box30251_10_gram51 : Tree 12 := .split 8 0xa852a6528265658282a575a3a673a853 0 5 (68964585593736) box30251_10_gram52 box30251_10_gram53
private theorem box30251_10_gram51_checked : box30251_10_gram51.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram50_left = true :=
  Tree.checkToFrom_split_eq box30251_10_gram51_run box30251_10_gram51_left_eq box30251_10_gram51_right_eq box30251_10_gram52_checked box30251_10_gram53_checked

private def box30251_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram50_right.bind (run row30251Orientation.signs 11 0xa65260326582a12082a532a5a28575a3a073a853a653))).map Grid.toRows)
private def box30251_10_gram56_run0 : Option (Grid 12) := box30251_10_gram56_run0Rows.map Grid.ofRows
private theorem box30251_10_gram56_run0_eq : (box30251_10_gram50_right.bind (run row30251Orientation.signs 11 0xa65260326582a12082a532a5a28575a3a073a853a653)) = box30251_10_gram56_run0 := by decide +kernel

private theorem box30251_10_gram56_run : box30251_10_gram50_right.bind (run row30251Orientation.signs 11 0xa65260326582a12082a532a5a28575a3a073a853a653) = box30251_10_gram56_run0 :=
  box30251_10_gram56_run0_eq

private def box30251_10_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram56_run0 0 0 0 5 (68964585593736) false).map Grid.toRows)
private def box30251_10_gram56_left : Option (Grid 12) := box30251_10_gram56_leftRows.map Grid.ofRows
private theorem box30251_10_gram56_left_eq : splitChild? row30251Orientation.signs box30251_10_gram56_run0 0 0 0 5 (68964585593736) false = box30251_10_gram56_left := by decide +kernel

private def box30251_10_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram56_run0 0 0 0 5 (68964585593736) true).map Grid.toRows)
private def box30251_10_gram56_right : Option (Grid 12) := box30251_10_gram56_rightRows.map Grid.ofRows
private theorem box30251_10_gram56_right_eq : splitChild? row30251Orientation.signs box30251_10_gram56_run0 0 0 0 5 (68964585593736) true = box30251_10_gram56_right := by decide +kernel

private def box30251_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram56_left.bind (run row30251Orientation.signs 4 0x70a5a05250212150))).map Grid.toRows)
private def box30251_10_gram57_run0 : Option (Grid 12) := box30251_10_gram57_run0Rows.map Grid.ofRows
private theorem box30251_10_gram57_run0_eq : (box30251_10_gram56_left.bind (run row30251Orientation.signs 4 0x70a5a05250212150)) = box30251_10_gram57_run0 := by decide +kernel

private theorem box30251_10_gram57_run : box30251_10_gram56_left.bind (run row30251Orientation.signs 4 0x70a5a05250212150) = box30251_10_gram57_run0 :=
  box30251_10_gram57_run0_eq

def box30251_10_gram57 : Tree 12 := .close 4 0x70a5a05250212150
private theorem box30251_10_gram57_checked : box30251_10_gram57.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram56_left = true :=
  Tree.checkToFrom_close_eq box30251_10_gram57_run (by decide +kernel)

private def box30251_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram56_right.bind (run row30251Orientation.signs 7 0x30a6a365603232a0a630a620a051))).map Grid.toRows)
private def box30251_10_gram58_run0 : Option (Grid 12) := box30251_10_gram58_run0Rows.map Grid.ofRows
private theorem box30251_10_gram58_run0_eq : (box30251_10_gram56_right.bind (run row30251Orientation.signs 7 0x30a6a365603232a0a630a620a051)) = box30251_10_gram58_run0 := by decide +kernel

private theorem box30251_10_gram58_run : box30251_10_gram56_right.bind (run row30251Orientation.signs 7 0x30a6a365603232a0a630a620a051) = box30251_10_gram58_run0 :=
  box30251_10_gram58_run0_eq

def box30251_10_gram58 : Tree 12 := .close 7 0x30a6a365603232a0a630a620a051
private theorem box30251_10_gram58_checked : box30251_10_gram58.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram56_right = true :=
  Tree.checkToFrom_close_eq box30251_10_gram58_run (by decide +kernel)

def box30251_10_gram56 : Tree 12 := .split 11 0xa65260326582a12082a532a5a28575a3a073a853a653 0 5 (68964585593736) box30251_10_gram57 box30251_10_gram58
private theorem box30251_10_gram56_checked : box30251_10_gram56.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram50_right = true :=
  Tree.checkToFrom_split_eq box30251_10_gram56_run box30251_10_gram56_left_eq box30251_10_gram56_right_eq box30251_10_gram57_checked box30251_10_gram58_checked

def box30251_10_gram50 : Tree 12 := .split 1 0x6153 3 10 (-70267208676881) box30251_10_gram51 box30251_10_gram56
private theorem box30251_10_gram50_checked : box30251_10_gram50.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram49_left = true :=
  Tree.checkToFrom_split_eq box30251_10_gram50_run box30251_10_gram50_left_eq box30251_10_gram50_right_eq box30251_10_gram51_checked box30251_10_gram56_checked

private def box30251_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram49_right.bind (run row30251Orientation.signs 1 0x3180))).map Grid.toRows)
private def box30251_10_gram59_run0 : Option (Grid 12) := box30251_10_gram59_run0Rows.map Grid.ofRows
private theorem box30251_10_gram59_run0_eq : (box30251_10_gram49_right.bind (run row30251Orientation.signs 1 0x3180)) = box30251_10_gram59_run0 := by decide +kernel

private theorem box30251_10_gram59_run : box30251_10_gram49_right.bind (run row30251Orientation.signs 1 0x3180) = box30251_10_gram59_run0 :=
  box30251_10_gram59_run0_eq

private def box30251_10_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram59_run0 0 0 3 10 (-70267208676881) false).map Grid.toRows)
private def box30251_10_gram59_left : Option (Grid 12) := box30251_10_gram59_leftRows.map Grid.ofRows
private theorem box30251_10_gram59_left_eq : splitChild? row30251Orientation.signs box30251_10_gram59_run0 0 0 3 10 (-70267208676881) false = box30251_10_gram59_left := by decide +kernel

private def box30251_10_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram59_run0 0 0 3 10 (-70267208676881) true).map Grid.toRows)
private def box30251_10_gram59_right : Option (Grid 12) := box30251_10_gram59_rightRows.map Grid.ofRows
private theorem box30251_10_gram59_right_eq : splitChild? row30251Orientation.signs box30251_10_gram59_run0 0 0 3 10 (-70267208676881) true = box30251_10_gram59_right := by decide +kernel

private theorem box30251_10_gram60_run : box30251_10_gram59_left.bind (run row30251Orientation.signs 0 0x0) = box30251_10_gram59_left :=
  run_from_zero row30251Orientation.signs 0 box30251_10_gram59_left

private def box30251_10_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram59_left 0 0 0 5 (68964585593736) false).map Grid.toRows)
private def box30251_10_gram60_left : Option (Grid 12) := box30251_10_gram60_leftRows.map Grid.ofRows
private theorem box30251_10_gram60_left_eq : splitChild? row30251Orientation.signs box30251_10_gram59_left 0 0 0 5 (68964585593736) false = box30251_10_gram60_left := by decide +kernel

private def box30251_10_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram59_left 0 0 0 5 (68964585593736) true).map Grid.toRows)
private def box30251_10_gram60_right : Option (Grid 12) := box30251_10_gram60_rightRows.map Grid.ofRows
private theorem box30251_10_gram60_right_eq : splitChild? row30251Orientation.signs box30251_10_gram59_left 0 0 0 5 (68964585593736) true = box30251_10_gram60_right := by decide +kernel

private def box30251_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram60_left.bind (run row30251Orientation.signs 4 0x2051215050212150))).map Grid.toRows)
private def box30251_10_gram61_run0 : Option (Grid 12) := box30251_10_gram61_run0Rows.map Grid.ofRows
private theorem box30251_10_gram61_run0_eq : (box30251_10_gram60_left.bind (run row30251Orientation.signs 4 0x2051215050212150)) = box30251_10_gram61_run0 := by decide +kernel

private theorem box30251_10_gram61_run : box30251_10_gram60_left.bind (run row30251Orientation.signs 4 0x2051215050212150) = box30251_10_gram61_run0 :=
  box30251_10_gram61_run0_eq

def box30251_10_gram61 : Tree 12 := .close 4 0x2051215050212150
private theorem box30251_10_gram61_checked : box30251_10_gram61.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram60_left = true :=
  Tree.checkToFrom_close_eq box30251_10_gram61_run (by decide +kernel)

private def box30251_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram60_right.bind (run row30251Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30251_10_gram62_run0 : Option (Grid 12) := box30251_10_gram62_run0Rows.map Grid.ofRows
private theorem box30251_10_gram62_run0_eq : (box30251_10_gram60_right.bind (run row30251Orientation.signs 1 0x2150)) = box30251_10_gram62_run0 := by decide +kernel

private theorem box30251_10_gram62_run : box30251_10_gram60_right.bind (run row30251Orientation.signs 1 0x2150) = box30251_10_gram62_run0 :=
  box30251_10_gram62_run0_eq

private def box30251_10_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram62_run0 0 0 3 5 (-47336463770566) false).map Grid.toRows)
private def box30251_10_gram62_left : Option (Grid 12) := box30251_10_gram62_leftRows.map Grid.ofRows
private theorem box30251_10_gram62_left_eq : splitChild? row30251Orientation.signs box30251_10_gram62_run0 0 0 3 5 (-47336463770566) false = box30251_10_gram62_left := by decide +kernel

private def box30251_10_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram62_run0 0 0 3 5 (-47336463770566) true).map Grid.toRows)
private def box30251_10_gram62_right : Option (Grid 12) := box30251_10_gram62_rightRows.map Grid.ofRows
private theorem box30251_10_gram62_right_eq : splitChild? row30251Orientation.signs box30251_10_gram62_run0 0 0 3 5 (-47336463770566) true = box30251_10_gram62_right := by decide +kernel

private def box30251_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram62_left.bind (run row30251Orientation.signs 17 0x80a780a3a062a673765065206032321031a5a1208753a051a12075a3a083a8538053))).map Grid.toRows)
private def box30251_10_gram63_run0 : Option (Grid 12) := box30251_10_gram63_run0Rows.map Grid.ofRows
private theorem box30251_10_gram63_run0_eq : (box30251_10_gram62_left.bind (run row30251Orientation.signs 17 0x80a780a3a062a673765065206032321031a5a1208753a051a12075a3a083a8538053)) = box30251_10_gram63_run0 := by decide +kernel

private theorem box30251_10_gram63_run : box30251_10_gram62_left.bind (run row30251Orientation.signs 17 0x80a780a3a062a673765065206032321031a5a1208753a051a12075a3a083a8538053) = box30251_10_gram63_run0 :=
  box30251_10_gram63_run0_eq

def box30251_10_gram63 : Tree 12 := .close 17 0x80a780a3a062a673765065206032321031a5a1208753a051a12075a3a083a8538053
private theorem box30251_10_gram63_checked : box30251_10_gram63.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram62_left = true :=
  Tree.checkToFrom_close_eq box30251_10_gram63_run (by decide +kernel)

private def box30251_10_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram62_right.bind (run row30251Orientation.signs 17 0x603232a0a06260526032a051321031a5a6736573a12076b875a3a083a85387538053))).map Grid.toRows)
private def box30251_10_gram64_run0 : Option (Grid 12) := box30251_10_gram64_run0Rows.map Grid.ofRows
private theorem box30251_10_gram64_run0_eq : (box30251_10_gram62_right.bind (run row30251Orientation.signs 17 0x603232a0a06260526032a051321031a5a6736573a12076b875a3a083a85387538053)) = box30251_10_gram64_run0 := by decide +kernel

private theorem box30251_10_gram64_run : box30251_10_gram62_right.bind (run row30251Orientation.signs 17 0x603232a0a06260526032a051321031a5a6736573a12076b875a3a083a85387538053) = box30251_10_gram64_run0 :=
  box30251_10_gram64_run0_eq

def box30251_10_gram64 : Tree 12 := .close 17 0x603232a0a06260526032a051321031a5a6736573a12076b875a3a083a85387538053
private theorem box30251_10_gram64_checked : box30251_10_gram64.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram62_right = true :=
  Tree.checkToFrom_close_eq box30251_10_gram64_run (by decide +kernel)

def box30251_10_gram62 : Tree 12 := .split 1 0x2150 3 5 (-47336463770566) box30251_10_gram63 box30251_10_gram64
private theorem box30251_10_gram62_checked : box30251_10_gram62.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram60_right = true :=
  Tree.checkToFrom_split_eq box30251_10_gram62_run box30251_10_gram62_left_eq box30251_10_gram62_right_eq box30251_10_gram63_checked box30251_10_gram64_checked

def box30251_10_gram60 : Tree 12 := .split 0 0x0 0 5 (68964585593736) box30251_10_gram61 box30251_10_gram62
private theorem box30251_10_gram60_checked : box30251_10_gram60.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram59_left = true :=
  Tree.checkToFrom_split_eq box30251_10_gram60_run box30251_10_gram60_left_eq box30251_10_gram60_right_eq box30251_10_gram61_checked box30251_10_gram62_checked

private def box30251_10_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram59_right.bind (run row30251Orientation.signs 9 0xa052a032503232606032321031a5a120a073))).map Grid.toRows)
private def box30251_10_gram65_run0 : Option (Grid 12) := box30251_10_gram65_run0Rows.map Grid.ofRows
private theorem box30251_10_gram65_run0_eq : (box30251_10_gram59_right.bind (run row30251Orientation.signs 9 0xa052a032503232606032321031a5a120a073)) = box30251_10_gram65_run0 := by decide +kernel

private theorem box30251_10_gram65_run : box30251_10_gram59_right.bind (run row30251Orientation.signs 9 0xa052a032503232606032321031a5a120a073) = box30251_10_gram65_run0 :=
  box30251_10_gram65_run0_eq

def box30251_10_gram65 : Tree 12 := .close 9 0xa052a032503232606032321031a5a120a073
private theorem box30251_10_gram65_checked : box30251_10_gram65.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram59_right = true :=
  Tree.checkToFrom_close_eq box30251_10_gram65_run (by decide +kernel)

def box30251_10_gram59 : Tree 12 := .split 1 0x3180 3 10 (-70267208676881) box30251_10_gram60 box30251_10_gram65
private theorem box30251_10_gram59_checked : box30251_10_gram59.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram49_right = true :=
  Tree.checkToFrom_split_eq box30251_10_gram59_run box30251_10_gram59_left_eq box30251_10_gram59_right_eq box30251_10_gram60_checked box30251_10_gram65_checked

def box30251_10_gram49 : Tree 12 := .split 2 0xa0522150 3 5 (-70267208676881) box30251_10_gram50 box30251_10_gram59
private theorem box30251_10_gram49_checked : box30251_10_gram49.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram48_left = true :=
  Tree.checkToFrom_split_eq box30251_10_gram49_run box30251_10_gram49_left_eq box30251_10_gram49_right_eq box30251_10_gram50_checked box30251_10_gram59_checked

private def box30251_10_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram48_right.bind (run row30251Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30251_10_gram66_run0 : Option (Grid 12) := box30251_10_gram66_run0Rows.map Grid.ofRows
private theorem box30251_10_gram66_run0_eq : (box30251_10_gram48_right.bind (run row30251Orientation.signs 1 0x6052)) = box30251_10_gram66_run0 := by decide +kernel

private theorem box30251_10_gram66_run : box30251_10_gram48_right.bind (run row30251Orientation.signs 1 0x6052) = box30251_10_gram66_run0 :=
  box30251_10_gram66_run0_eq

private def box30251_10_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram66_run0 0 0 3 5 (-70267208676881) false).map Grid.toRows)
private def box30251_10_gram66_left : Option (Grid 12) := box30251_10_gram66_leftRows.map Grid.ofRows
private theorem box30251_10_gram66_left_eq : splitChild? row30251Orientation.signs box30251_10_gram66_run0 0 0 3 5 (-70267208676881) false = box30251_10_gram66_left := by decide +kernel

private def box30251_10_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram66_run0 0 0 3 5 (-70267208676881) true).map Grid.toRows)
private def box30251_10_gram66_right : Option (Grid 12) := box30251_10_gram66_rightRows.map Grid.ofRows
private theorem box30251_10_gram66_right_eq : splitChild? row30251Orientation.signs box30251_10_gram66_run0 0 0 3 5 (-70267208676881) true = box30251_10_gram66_right := by decide +kernel

private def box30251_10_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram66_left.bind (run row30251Orientation.signs 23 0x80a5a063a051a620a063a182a852a051a6208265a182a652a05121506520a1825062326082a5a853a653a0536053))).map Grid.toRows)
private def box30251_10_gram67_run0 : Option (Grid 12) := box30251_10_gram67_run0Rows.map Grid.ofRows
private theorem box30251_10_gram67_run0_eq : (box30251_10_gram66_left.bind (run row30251Orientation.signs 23 0x80a5a063a051a620a063a182a852a051a6208265a182a652a05121506520a1825062326082a5a853a653a0536053)) = box30251_10_gram67_run0 := by decide +kernel

private theorem box30251_10_gram67_run : box30251_10_gram66_left.bind (run row30251Orientation.signs 23 0x80a5a063a051a620a063a182a852a051a6208265a182a652a05121506520a1825062326082a5a853a653a0536053) = box30251_10_gram67_run0 :=
  box30251_10_gram67_run0_eq

private def box30251_10_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram67_run0 0 0 3 10 (-70267208676881) false).map Grid.toRows)
private def box30251_10_gram67_left : Option (Grid 12) := box30251_10_gram67_leftRows.map Grid.ofRows
private theorem box30251_10_gram67_left_eq : splitChild? row30251Orientation.signs box30251_10_gram67_run0 0 0 3 10 (-70267208676881) false = box30251_10_gram67_left := by decide +kernel

private def box30251_10_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram67_run0 0 0 3 10 (-70267208676881) true).map Grid.toRows)
private def box30251_10_gram67_right : Option (Grid 12) := box30251_10_gram67_rightRows.map Grid.ofRows
private theorem box30251_10_gram67_right_eq : splitChild? row30251Orientation.signs box30251_10_gram67_run0 0 0 3 10 (-70267208676881) true = box30251_10_gram67_right := by decide +kernel

private def box30251_10_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram67_left.bind (run row30251Orientation.signs 3 0xa6737680a630))).map Grid.toRows)
private def box30251_10_gram68_run0 : Option (Grid 12) := box30251_10_gram68_run0Rows.map Grid.ofRows
private theorem box30251_10_gram68_run0_eq : (box30251_10_gram67_left.bind (run row30251Orientation.signs 3 0xa6737680a630)) = box30251_10_gram68_run0 := by decide +kernel

private theorem box30251_10_gram68_run : box30251_10_gram67_left.bind (run row30251Orientation.signs 3 0xa6737680a630) = box30251_10_gram68_run0 :=
  box30251_10_gram68_run0_eq

def box30251_10_gram68 : Tree 12 := .close 3 0xa6737680a630
private theorem box30251_10_gram68_checked : box30251_10_gram68.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram67_left = true :=
  Tree.checkToFrom_close_eq box30251_10_gram68_run (by decide +kernel)

private def box30251_10_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram67_right.bind (run row30251Orientation.signs 2 0x603232a0))).map Grid.toRows)
private def box30251_10_gram69_run0 : Option (Grid 12) := box30251_10_gram69_run0Rows.map Grid.ofRows
private theorem box30251_10_gram69_run0_eq : (box30251_10_gram67_right.bind (run row30251Orientation.signs 2 0x603232a0)) = box30251_10_gram69_run0 := by decide +kernel

private theorem box30251_10_gram69_run : box30251_10_gram67_right.bind (run row30251Orientation.signs 2 0x603232a0) = box30251_10_gram69_run0 :=
  box30251_10_gram69_run0_eq

def box30251_10_gram69 : Tree 12 := .close 2 0x603232a0
private theorem box30251_10_gram69_checked : box30251_10_gram69.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram67_right = true :=
  Tree.checkToFrom_close_eq box30251_10_gram69_run (by decide +kernel)

def box30251_10_gram67 : Tree 12 := .split 23 0x80a5a063a051a620a063a182a852a051a6208265a182a652a05121506520a1825062326082a5a853a653a0536053 3 10 (-70267208676881) box30251_10_gram68 box30251_10_gram69
private theorem box30251_10_gram67_checked : box30251_10_gram67.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram66_left = true :=
  Tree.checkToFrom_split_eq box30251_10_gram67_run box30251_10_gram67_left_eq box30251_10_gram67_right_eq box30251_10_gram68_checked box30251_10_gram69_checked

private def box30251_10_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram66_right.bind (run row30251Orientation.signs 5 0x318076b8875380536053))).map Grid.toRows)
private def box30251_10_gram70_run0 : Option (Grid 12) := box30251_10_gram70_run0Rows.map Grid.ofRows
private theorem box30251_10_gram70_run0_eq : (box30251_10_gram66_right.bind (run row30251Orientation.signs 5 0x318076b8875380536053)) = box30251_10_gram70_run0 := by decide +kernel

private theorem box30251_10_gram70_run : box30251_10_gram66_right.bind (run row30251Orientation.signs 5 0x318076b8875380536053) = box30251_10_gram70_run0 :=
  box30251_10_gram70_run0_eq

private def box30251_10_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram70_run0 0 0 3 10 (-70267208676881) false).map Grid.toRows)
private def box30251_10_gram70_left : Option (Grid 12) := box30251_10_gram70_leftRows.map Grid.ofRows
private theorem box30251_10_gram70_left_eq : splitChild? row30251Orientation.signs box30251_10_gram70_run0 0 0 3 10 (-70267208676881) false = box30251_10_gram70_left := by decide +kernel

private def box30251_10_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram70_run0 0 0 3 10 (-70267208676881) true).map Grid.toRows)
private def box30251_10_gram70_right : Option (Grid 12) := box30251_10_gram70_rightRows.map Grid.ofRows
private theorem box30251_10_gram70_right_eq : splitChild? row30251Orientation.signs box30251_10_gram70_run0 0 0 3 10 (-70267208676881) true = box30251_10_gram70_right := by decide +kernel

private def box30251_10_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram70_left.bind (run row30251Orientation.signs 1 0xa673))).map Grid.toRows)
private def box30251_10_gram71_run0 : Option (Grid 12) := box30251_10_gram71_run0Rows.map Grid.ofRows
private theorem box30251_10_gram71_run0_eq : (box30251_10_gram70_left.bind (run row30251Orientation.signs 1 0xa673)) = box30251_10_gram71_run0 := by decide +kernel

private theorem box30251_10_gram71_run : box30251_10_gram70_left.bind (run row30251Orientation.signs 1 0xa673) = box30251_10_gram71_run0 :=
  box30251_10_gram71_run0_eq

private def box30251_10_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram71_run0 0 0 0 5 (158082319052708) false).map Grid.toRows)
private def box30251_10_gram71_left : Option (Grid 12) := box30251_10_gram71_leftRows.map Grid.ofRows
private theorem box30251_10_gram71_left_eq : splitChild? row30251Orientation.signs box30251_10_gram71_run0 0 0 0 5 (158082319052708) false = box30251_10_gram71_left := by decide +kernel

private def box30251_10_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram71_run0 0 0 0 5 (158082319052708) true).map Grid.toRows)
private def box30251_10_gram71_right : Option (Grid 12) := box30251_10_gram71_rightRows.map Grid.ofRows
private theorem box30251_10_gram71_right_eq : splitChild? row30251Orientation.signs box30251_10_gram71_run0 0 0 0 5 (158082319052708) true = box30251_10_gram71_right := by decide +kernel

private def box30251_10_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram71_left.bind (run row30251Orientation.signs 2 0x61202150))).map Grid.toRows)
private def box30251_10_gram72_run0 : Option (Grid 12) := box30251_10_gram72_run0Rows.map Grid.ofRows
private theorem box30251_10_gram72_run0_eq : (box30251_10_gram71_left.bind (run row30251Orientation.signs 2 0x61202150)) = box30251_10_gram72_run0 := by decide +kernel

private theorem box30251_10_gram72_run : box30251_10_gram71_left.bind (run row30251Orientation.signs 2 0x61202150) = box30251_10_gram72_run0 :=
  box30251_10_gram72_run0_eq

private def box30251_10_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram72_run0 0 0 3 5 (-47336463770566) false).map Grid.toRows)
private def box30251_10_gram72_left : Option (Grid 12) := box30251_10_gram72_leftRows.map Grid.ofRows
private theorem box30251_10_gram72_left_eq : splitChild? row30251Orientation.signs box30251_10_gram72_run0 0 0 3 5 (-47336463770566) false = box30251_10_gram72_left := by decide +kernel

private def box30251_10_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram72_run0 0 0 3 5 (-47336463770566) true).map Grid.toRows)
private def box30251_10_gram72_right : Option (Grid 12) := box30251_10_gram72_rightRows.map Grid.ofRows
private theorem box30251_10_gram72_right_eq : splitChild? row30251Orientation.signs box30251_10_gram72_run0 0 0 3 5 (-47336463770566) true = box30251_10_gram72_right := by decide +kernel

private def box30251_10_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram72_left.bind (run row30251Orientation.signs 13 0x813080a731a58753a182a062a051a18675a3a083a85361536053))).map Grid.toRows)
private def box30251_10_gram73_run0 : Option (Grid 12) := box30251_10_gram73_run0Rows.map Grid.ofRows
private theorem box30251_10_gram73_run0_eq : (box30251_10_gram72_left.bind (run row30251Orientation.signs 13 0x813080a731a58753a182a062a051a18675a3a083a85361536053)) = box30251_10_gram73_run0 := by decide +kernel

private theorem box30251_10_gram73_run : box30251_10_gram72_left.bind (run row30251Orientation.signs 13 0x813080a731a58753a182a062a051a18675a3a083a85361536053) = box30251_10_gram73_run0 :=
  box30251_10_gram73_run0_eq

def box30251_10_gram73 : Tree 12 := .close 13 0x813080a731a58753a182a062a051a18675a3a083a85361536053
private theorem box30251_10_gram73_checked : box30251_10_gram73.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram72_left = true :=
  Tree.checkToFrom_close_eq box30251_10_gram73_run (by decide +kernel)

private def box30251_10_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram72_right.bind (run row30251Orientation.signs 15 0xa062a051a083806350636053a1826052a6736573768075a36083a8538053))).map Grid.toRows)
private def box30251_10_gram74_run0 : Option (Grid 12) := box30251_10_gram74_run0Rows.map Grid.ofRows
private theorem box30251_10_gram74_run0_eq : (box30251_10_gram72_right.bind (run row30251Orientation.signs 15 0xa062a051a083806350636053a1826052a6736573768075a36083a8538053)) = box30251_10_gram74_run0 := by decide +kernel

private theorem box30251_10_gram74_run : box30251_10_gram72_right.bind (run row30251Orientation.signs 15 0xa062a051a083806350636053a1826052a6736573768075a36083a8538053) = box30251_10_gram74_run0 :=
  box30251_10_gram74_run0_eq

def box30251_10_gram74 : Tree 12 := .close 15 0xa062a051a083806350636053a1826052a6736573768075a36083a8538053
private theorem box30251_10_gram74_checked : box30251_10_gram74.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram72_right = true :=
  Tree.checkToFrom_close_eq box30251_10_gram74_run (by decide +kernel)

def box30251_10_gram72 : Tree 12 := .split 2 0x61202150 3 5 (-47336463770566) box30251_10_gram73 box30251_10_gram74
private theorem box30251_10_gram72_checked : box30251_10_gram72.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram71_left = true :=
  Tree.checkToFrom_split_eq box30251_10_gram72_run box30251_10_gram72_left_eq box30251_10_gram72_right_eq box30251_10_gram73_checked box30251_10_gram74_checked

private def box30251_10_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram71_right.bind (run row30251Orientation.signs 3 0x108580636052))).map Grid.toRows)
private def box30251_10_gram75_run0 : Option (Grid 12) := box30251_10_gram75_run0Rows.map Grid.ofRows
private theorem box30251_10_gram75_run0_eq : (box30251_10_gram71_right.bind (run row30251Orientation.signs 3 0x108580636052)) = box30251_10_gram75_run0 := by decide +kernel

private theorem box30251_10_gram75_run : box30251_10_gram71_right.bind (run row30251Orientation.signs 3 0x108580636052) = box30251_10_gram75_run0 :=
  box30251_10_gram75_run0_eq

def box30251_10_gram75 : Tree 12 := .close 3 0x108580636052
private theorem box30251_10_gram75_checked : box30251_10_gram75.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram71_right = true :=
  Tree.checkToFrom_close_eq box30251_10_gram75_run (by decide +kernel)

def box30251_10_gram71 : Tree 12 := .split 1 0xa673 0 5 (158082319052708) box30251_10_gram72 box30251_10_gram75
private theorem box30251_10_gram71_checked : box30251_10_gram71.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram70_left = true :=
  Tree.checkToFrom_split_eq box30251_10_gram71_run box30251_10_gram71_left_eq box30251_10_gram71_right_eq box30251_10_gram72_checked box30251_10_gram75_checked

private def box30251_10_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram70_right.bind (run row30251Orientation.signs 3 0xa673a073a853))).map Grid.toRows)
private def box30251_10_gram76_run0 : Option (Grid 12) := box30251_10_gram76_run0Rows.map Grid.ofRows
private theorem box30251_10_gram76_run0_eq : (box30251_10_gram70_right.bind (run row30251Orientation.signs 3 0xa673a073a853)) = box30251_10_gram76_run0 := by decide +kernel

private theorem box30251_10_gram76_run : box30251_10_gram70_right.bind (run row30251Orientation.signs 3 0xa673a073a853) = box30251_10_gram76_run0 :=
  box30251_10_gram76_run0_eq

private def box30251_10_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram76_run0 0 0 0 5 (158082319052708) false).map Grid.toRows)
private def box30251_10_gram76_left : Option (Grid 12) := box30251_10_gram76_leftRows.map Grid.ofRows
private theorem box30251_10_gram76_left_eq : splitChild? row30251Orientation.signs box30251_10_gram76_run0 0 0 0 5 (158082319052708) false = box30251_10_gram76_left := by decide +kernel

private def box30251_10_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_10_gram76_run0 0 0 0 5 (158082319052708) true).map Grid.toRows)
private def box30251_10_gram76_right : Option (Grid 12) := box30251_10_gram76_rightRows.map Grid.ofRows
private theorem box30251_10_gram76_right_eq : splitChild? row30251Orientation.signs box30251_10_gram76_run0 0 0 0 5 (158082319052708) true = box30251_10_gram76_right := by decide +kernel

private def box30251_10_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram76_left.bind (run row30251Orientation.signs 14 0xa063a653a652a05165205062a132603232a0a051321031a5a1822150))).map Grid.toRows)
private def box30251_10_gram77_run0 : Option (Grid 12) := box30251_10_gram77_run0Rows.map Grid.ofRows
private theorem box30251_10_gram77_run0_eq : (box30251_10_gram76_left.bind (run row30251Orientation.signs 14 0xa063a653a652a05165205062a132603232a0a051321031a5a1822150)) = box30251_10_gram77_run0 := by decide +kernel

private theorem box30251_10_gram77_run : box30251_10_gram76_left.bind (run row30251Orientation.signs 14 0xa063a653a652a05165205062a132603232a0a051321031a5a1822150) = box30251_10_gram77_run0 :=
  box30251_10_gram77_run0_eq

def box30251_10_gram77 : Tree 12 := .close 14 0xa063a653a652a05165205062a132603232a0a051321031a5a1822150
private theorem box30251_10_gram77_checked : box30251_10_gram77.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram76_left = true :=
  Tree.checkToFrom_close_eq box30251_10_gram77_run (by decide +kernel)

private def box30251_10_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_10_gram76_right.bind (run row30251Orientation.signs 3 0x108580636052))).map Grid.toRows)
private def box30251_10_gram78_run0 : Option (Grid 12) := box30251_10_gram78_run0Rows.map Grid.ofRows
private theorem box30251_10_gram78_run0_eq : (box30251_10_gram76_right.bind (run row30251Orientation.signs 3 0x108580636052)) = box30251_10_gram78_run0 := by decide +kernel

private theorem box30251_10_gram78_run : box30251_10_gram76_right.bind (run row30251Orientation.signs 3 0x108580636052) = box30251_10_gram78_run0 :=
  box30251_10_gram78_run0_eq

def box30251_10_gram78 : Tree 12 := .close 3 0x108580636052
private theorem box30251_10_gram78_checked : box30251_10_gram78.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram76_right = true :=
  Tree.checkToFrom_close_eq box30251_10_gram78_run (by decide +kernel)

def box30251_10_gram76 : Tree 12 := .split 3 0xa673a073a853 0 5 (158082319052708) box30251_10_gram77 box30251_10_gram78
private theorem box30251_10_gram76_checked : box30251_10_gram76.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram70_right = true :=
  Tree.checkToFrom_split_eq box30251_10_gram76_run box30251_10_gram76_left_eq box30251_10_gram76_right_eq box30251_10_gram77_checked box30251_10_gram78_checked

def box30251_10_gram70 : Tree 12 := .split 5 0x318076b8875380536053 3 10 (-70267208676881) box30251_10_gram71 box30251_10_gram76
private theorem box30251_10_gram70_checked : box30251_10_gram70.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram66_right = true :=
  Tree.checkToFrom_split_eq box30251_10_gram70_run box30251_10_gram70_left_eq box30251_10_gram70_right_eq box30251_10_gram71_checked box30251_10_gram76_checked

def box30251_10_gram66 : Tree 12 := .split 1 0x6052 3 5 (-70267208676881) box30251_10_gram67 box30251_10_gram70
private theorem box30251_10_gram66_checked : box30251_10_gram66.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram48_right = true :=
  Tree.checkToFrom_split_eq box30251_10_gram66_run box30251_10_gram66_left_eq box30251_10_gram66_right_eq box30251_10_gram67_checked box30251_10_gram70_checked

def box30251_10_gram48 : Tree 12 := .split 0 0x0 0 5 (113523452323222) box30251_10_gram49 box30251_10_gram66
private theorem box30251_10_gram48_checked : box30251_10_gram48.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram8_right = true :=
  Tree.checkToFrom_split_eq box30251_10_gram48_run box30251_10_gram48_left_eq box30251_10_gram48_right_eq box30251_10_gram49_checked box30251_10_gram66_checked

def box30251_10_gram8 : Tree 12 := .split 0 0x0 3 10 (-116128698489512) box30251_10_gram9 box30251_10_gram48
private theorem box30251_10_gram8_checked : box30251_10_gram8.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box30251_10_gram8_run box30251_10_gram8_left_eq box30251_10_gram8_right_eq box30251_10_gram9_checked box30251_10_gram48_checked

def box30251_10_gram0 : Tree 12 := .split 5 0xa6528265658276b88265 3 5 (-116128698489512) box30251_10_gram1 box30251_10_gram8
private theorem box30251_10_gram0_checked : box30251_10_gram0.checkToFrom row30251Orientation.signs (fun _ => false) box30251_10_start = true :=
  Tree.checkToFrom_split_eq box30251_10_gram0_run box30251_10_gram0_left_eq box30251_10_gram0_right_eq box30251_10_gram1_checked box30251_10_gram8_checked

def box30251_10 : CoherenceTree 12 := .box box30251_10_gram0

theorem box30251_10_checked : box30251_10.withAngles row30251Pattern row30251Orientation.signs row30251Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30251Pattern) (s := row30251Orientation.signs) (cuts := row30251Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box30251_10_gram0)
    box30251_10_start_eq box30251_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
