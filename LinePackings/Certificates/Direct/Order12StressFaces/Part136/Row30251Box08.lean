module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30251 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30251_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30251Pattern row30251Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box30251_8_start : Option (Grid 12) := box30251_8_startRows.map Grid.ofRows
private theorem box30251_8_start_eq : (some (angleStart row30251Pattern row30251Cuts (206743370393976, 207112806300908))) = box30251_8_start := by decide +kernel

private def box30251_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_start.bind (run row30251Orientation.signs 6 0xa652318065828265658276b8))).map Grid.toRows)
private def box30251_8_gram0_run0 : Option (Grid 12) := box30251_8_gram0_run0Rows.map Grid.ofRows
private theorem box30251_8_gram0_run0_eq : (box30251_8_start.bind (run row30251Orientation.signs 6 0xa652318065828265658276b8)) = box30251_8_gram0_run0 := by decide +kernel

private theorem box30251_8_gram0_run : box30251_8_start.bind (run row30251Orientation.signs 6 0xa652318065828265658276b8) = box30251_8_gram0_run0 :=
  box30251_8_gram0_run0_eq

private def box30251_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram0_run0 0 0 3 5 (-114671920349500) false).map Grid.toRows)
private def box30251_8_gram0_left : Option (Grid 12) := box30251_8_gram0_leftRows.map Grid.ofRows
private theorem box30251_8_gram0_left_eq : splitChild? row30251Orientation.signs box30251_8_gram0_run0 0 0 3 5 (-114671920349500) false = box30251_8_gram0_left := by decide +kernel

private def box30251_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram0_run0 0 0 3 5 (-114671920349500) true).map Grid.toRows)
private def box30251_8_gram0_right : Option (Grid 12) := box30251_8_gram0_rightRows.map Grid.ofRows
private theorem box30251_8_gram0_right_eq : splitChild? row30251Orientation.signs box30251_8_gram0_run0 0 0 3 5 (-114671920349500) true = box30251_8_gram0_right := by decide +kernel

private def box30251_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram0_left.bind (run row30251Orientation.signs 16 0x8265536161203165605353616531612031656053536165316120615321536053))).map Grid.toRows)
private def box30251_8_gram1_run0 : Option (Grid 12) := box30251_8_gram1_run0Rows.map Grid.ofRows
private theorem box30251_8_gram1_run0_eq : (box30251_8_gram0_left.bind (run row30251Orientation.signs 16 0x8265536161203165605353616531612031656053536165316120615321536053)) = box30251_8_gram1_run0 := by decide +kernel

private theorem box30251_8_gram1_run : box30251_8_gram0_left.bind (run row30251Orientation.signs 16 0x8265536161203165605353616531612031656053536165316120615321536053) = box30251_8_gram1_run0 :=
  box30251_8_gram1_run0_eq

private def box30251_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram1_run0 0 0 3 10 (-114671920349500) false).map Grid.toRows)
private def box30251_8_gram1_left : Option (Grid 12) := box30251_8_gram1_leftRows.map Grid.ofRows
private theorem box30251_8_gram1_left_eq : splitChild? row30251Orientation.signs box30251_8_gram1_run0 0 0 3 10 (-114671920349500) false = box30251_8_gram1_left := by decide +kernel

private def box30251_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram1_run0 0 0 3 10 (-114671920349500) true).map Grid.toRows)
private def box30251_8_gram1_right : Option (Grid 12) := box30251_8_gram1_rightRows.map Grid.ofRows
private theorem box30251_8_gram1_right_eq : splitChild? row30251Orientation.signs box30251_8_gram1_run0 0 0 3 10 (-114671920349500) true = box30251_8_gram1_right := by decide +kernel

private def box30251_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram1_left.bind (run row30251Orientation.signs 5 0x71303165a852a6526531))).map Grid.toRows)
private def box30251_8_gram2_run0 : Option (Grid 12) := box30251_8_gram2_run0Rows.map Grid.ofRows
private theorem box30251_8_gram2_run0_eq : (box30251_8_gram1_left.bind (run row30251Orientation.signs 5 0x71303165a852a6526531)) = box30251_8_gram2_run0 := by decide +kernel

private theorem box30251_8_gram2_run : box30251_8_gram1_left.bind (run row30251Orientation.signs 5 0x71303165a852a6526531) = box30251_8_gram2_run0 :=
  box30251_8_gram2_run0_eq

private def box30251_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram2_run0 0 0 0 5 (86288110721452) false).map Grid.toRows)
private def box30251_8_gram2_left : Option (Grid 12) := box30251_8_gram2_leftRows.map Grid.ofRows
private theorem box30251_8_gram2_left_eq : splitChild? row30251Orientation.signs box30251_8_gram2_run0 0 0 0 5 (86288110721452) false = box30251_8_gram2_left := by decide +kernel

private def box30251_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram2_run0 0 0 0 5 (86288110721452) true).map Grid.toRows)
private def box30251_8_gram2_right : Option (Grid 12) := box30251_8_gram2_rightRows.map Grid.ofRows
private theorem box30251_8_gram2_right_eq : splitChild? row30251Orientation.signs box30251_8_gram2_run0 0 0 0 5 (86288110721452) true = box30251_8_gram2_right := by decide +kernel

private def box30251_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram2_left.bind (run row30251Orientation.signs 3 0xa05221507530))).map Grid.toRows)
private def box30251_8_gram3_run0 : Option (Grid 12) := box30251_8_gram3_run0Rows.map Grid.ofRows
private theorem box30251_8_gram3_run0_eq : (box30251_8_gram2_left.bind (run row30251Orientation.signs 3 0xa05221507530)) = box30251_8_gram3_run0 := by decide +kernel

private theorem box30251_8_gram3_run : box30251_8_gram2_left.bind (run row30251Orientation.signs 3 0xa05221507530) = box30251_8_gram3_run0 :=
  box30251_8_gram3_run0_eq

private def box30251_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram3_run0 0 0 3 10 (-160892363325204) false).map Grid.toRows)
private def box30251_8_gram3_left : Option (Grid 12) := box30251_8_gram3_leftRows.map Grid.ofRows
private theorem box30251_8_gram3_left_eq : splitChild? row30251Orientation.signs box30251_8_gram3_run0 0 0 3 10 (-160892363325204) false = box30251_8_gram3_left := by decide +kernel

private def box30251_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram3_run0 0 0 3 10 (-160892363325204) true).map Grid.toRows)
private def box30251_8_gram3_right : Option (Grid 12) := box30251_8_gram3_rightRows.map Grid.ofRows
private theorem box30251_8_gram3_right_eq : splitChild? row30251Orientation.signs box30251_8_gram3_run0 0 0 3 10 (-160892363325204) true = box30251_8_gram3_right := by decide +kernel

private def box30251_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram3_left.bind (run row30251Orientation.signs 9 0xa6737163768171a5a186a6738753765075a3))).map Grid.toRows)
private def box30251_8_gram4_run0 : Option (Grid 12) := box30251_8_gram4_run0Rows.map Grid.ofRows
private theorem box30251_8_gram4_run0_eq : (box30251_8_gram3_left.bind (run row30251Orientation.signs 9 0xa6737163768171a5a186a6738753765075a3)) = box30251_8_gram4_run0 := by decide +kernel

private theorem box30251_8_gram4_run : box30251_8_gram3_left.bind (run row30251Orientation.signs 9 0xa6737163768171a5a186a6738753765075a3) = box30251_8_gram4_run0 :=
  box30251_8_gram4_run0_eq

private def box30251_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram4_run0 0 0 0 5 (54259572559772) false).map Grid.toRows)
private def box30251_8_gram4_left : Option (Grid 12) := box30251_8_gram4_leftRows.map Grid.ofRows
private theorem box30251_8_gram4_left_eq : splitChild? row30251Orientation.signs box30251_8_gram4_run0 0 0 0 5 (54259572559772) false = box30251_8_gram4_left := by decide +kernel

private def box30251_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram4_run0 0 0 0 5 (54259572559772) true).map Grid.toRows)
private def box30251_8_gram4_right : Option (Grid 12) := box30251_8_gram4_rightRows.map Grid.ofRows
private theorem box30251_8_gram4_right_eq : splitChild? row30251Orientation.signs box30251_8_gram4_run0 0 0 0 5 (54259572559772) true = box30251_8_gram4_right := by decide +kernel

private def box30251_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram4_left.bind (run row30251Orientation.signs 1 0x5210))).map Grid.toRows)
private def box30251_8_gram5_run0 : Option (Grid 12) := box30251_8_gram5_run0Rows.map Grid.ofRows
private theorem box30251_8_gram5_run0_eq : (box30251_8_gram4_left.bind (run row30251Orientation.signs 1 0x5210)) = box30251_8_gram5_run0 := by decide +kernel

private theorem box30251_8_gram5_run : box30251_8_gram4_left.bind (run row30251Orientation.signs 1 0x5210) = box30251_8_gram5_run0 :=
  box30251_8_gram5_run0_eq

def box30251_8_gram5 : Tree 12 := .close 1 0x5210
private theorem box30251_8_gram5_checked : box30251_8_gram5.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box30251_8_gram5_run (by decide +kernel)

private def box30251_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram4_right.bind (run row30251Orientation.signs 14 0x10a7a087a18687a571a580a5a875a8738753a0626032873132507530))).map Grid.toRows)
private def box30251_8_gram6_run0 : Option (Grid 12) := box30251_8_gram6_run0Rows.map Grid.ofRows
private theorem box30251_8_gram6_run0_eq : (box30251_8_gram4_right.bind (run row30251Orientation.signs 14 0x10a7a087a18687a571a580a5a875a8738753a0626032873132507530)) = box30251_8_gram6_run0 := by decide +kernel

private theorem box30251_8_gram6_run : box30251_8_gram4_right.bind (run row30251Orientation.signs 14 0x10a7a087a18687a571a580a5a875a8738753a0626032873132507530) = box30251_8_gram6_run0 :=
  box30251_8_gram6_run0_eq

def box30251_8_gram6 : Tree 12 := .close 14 0x10a7a087a18687a571a580a5a875a8738753a0626032873132507530
private theorem box30251_8_gram6_checked : box30251_8_gram6.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box30251_8_gram6_run (by decide +kernel)

def box30251_8_gram4 : Tree 12 := .split 9 0xa6737163768171a5a186a6738753765075a3 0 5 (54259572559772) box30251_8_gram5 box30251_8_gram6
private theorem box30251_8_gram4_checked : box30251_8_gram4.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box30251_8_gram4_run box30251_8_gram4_left_eq box30251_8_gram4_right_eq box30251_8_gram5_checked box30251_8_gram6_checked

private def box30251_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram3_right.bind (run row30251Orientation.signs 20 0xa062603232a6a673a0637681a651a1867183a083a6738073a6517650a18632a587a375a3a673a853))).map Grid.toRows)
private def box30251_8_gram7_run0 : Option (Grid 12) := box30251_8_gram7_run0Rows.map Grid.ofRows
private theorem box30251_8_gram7_run0_eq : (box30251_8_gram3_right.bind (run row30251Orientation.signs 20 0xa062603232a6a673a0637681a651a1867183a083a6738073a6517650a18632a587a375a3a673a853)) = box30251_8_gram7_run0 := by decide +kernel

private theorem box30251_8_gram7_run : box30251_8_gram3_right.bind (run row30251Orientation.signs 20 0xa062603232a6a673a0637681a651a1867183a083a6738073a6517650a18632a587a375a3a673a853) = box30251_8_gram7_run0 :=
  box30251_8_gram7_run0_eq

def box30251_8_gram7 : Tree 12 := .close 20 0xa062603232a6a673a0637681a651a1867183a083a6738073a6517650a18632a587a375a3a673a853
private theorem box30251_8_gram7_checked : box30251_8_gram7.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box30251_8_gram7_run (by decide +kernel)

def box30251_8_gram3 : Tree 12 := .split 3 0xa05221507530 3 10 (-160892363325204) box30251_8_gram4 box30251_8_gram7
private theorem box30251_8_gram3_checked : box30251_8_gram3.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box30251_8_gram3_run box30251_8_gram3_left_eq box30251_8_gram3_right_eq box30251_8_gram4_checked box30251_8_gram7_checked

private def box30251_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram2_right.bind (run row30251Orientation.signs 1 0x6053))).map Grid.toRows)
private def box30251_8_gram8_run0 : Option (Grid 12) := box30251_8_gram8_run0Rows.map Grid.ofRows
private theorem box30251_8_gram8_run0_eq : (box30251_8_gram2_right.bind (run row30251Orientation.signs 1 0x6053)) = box30251_8_gram8_run0 := by decide +kernel

private theorem box30251_8_gram8_run : box30251_8_gram2_right.bind (run row30251Orientation.signs 1 0x6053) = box30251_8_gram8_run0 :=
  box30251_8_gram8_run0_eq

def box30251_8_gram8 : Tree 12 := .close 1 0x6053
private theorem box30251_8_gram8_checked : box30251_8_gram8.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box30251_8_gram8_run (by decide +kernel)

def box30251_8_gram2 : Tree 12 := .split 5 0x71303165a852a6526531 0 5 (86288110721452) box30251_8_gram3 box30251_8_gram8
private theorem box30251_8_gram2_checked : box30251_8_gram2.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box30251_8_gram2_run box30251_8_gram2_left_eq box30251_8_gram2_right_eq box30251_8_gram3_checked box30251_8_gram8_checked

private def box30251_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram1_right.bind (run row30251Orientation.signs 30 0xa165a67376a8a865a365a6737681a65165317130a18671a5316575a3a8538753a653a3525361653132606120a186a853a852a352603232a5a653a652))).map Grid.toRows)
private def box30251_8_gram9_run0 : Option (Grid 12) := box30251_8_gram9_run0Rows.map Grid.ofRows
private theorem box30251_8_gram9_run0_eq : (box30251_8_gram1_right.bind (run row30251Orientation.signs 30 0xa165a67376a8a865a365a6737681a65165317130a18671a5316575a3a8538753a653a3525361653132606120a186a853a852a352603232a5a653a652)) = box30251_8_gram9_run0 := by decide +kernel

private theorem box30251_8_gram9_run : box30251_8_gram1_right.bind (run row30251Orientation.signs 30 0xa165a67376a8a865a365a6737681a65165317130a18671a5316575a3a8538753a653a3525361653132606120a186a853a852a352603232a5a653a652) = box30251_8_gram9_run0 :=
  box30251_8_gram9_run0_eq

def box30251_8_gram9 : Tree 12 := .close 30 0xa165a67376a8a865a365a6737681a65165317130a18671a5316575a3a8538753a653a3525361653132606120a186a853a852a352603232a5a653a652
private theorem box30251_8_gram9_checked : box30251_8_gram9.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box30251_8_gram9_run (by decide +kernel)

def box30251_8_gram1 : Tree 12 := .split 16 0x8265536161203165605353616531612031656053536165316120615321536053 3 10 (-114671920349500) box30251_8_gram2 box30251_8_gram9
private theorem box30251_8_gram1_checked : box30251_8_gram1.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box30251_8_gram1_run box30251_8_gram1_left_eq box30251_8_gram1_right_eq box30251_8_gram2_checked box30251_8_gram9_checked

private theorem box30251_8_gram10_run : box30251_8_gram0_right.bind (run row30251Orientation.signs 0 0x0) = box30251_8_gram0_right :=
  run_from_zero row30251Orientation.signs 0 box30251_8_gram0_right

private def box30251_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram0_right 0 0 3 10 (-114671920349500) false).map Grid.toRows)
private def box30251_8_gram10_left : Option (Grid 12) := box30251_8_gram10_leftRows.map Grid.ofRows
private theorem box30251_8_gram10_left_eq : splitChild? row30251Orientation.signs box30251_8_gram0_right 0 0 3 10 (-114671920349500) false = box30251_8_gram10_left := by decide +kernel

private def box30251_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram0_right 0 0 3 10 (-114671920349500) true).map Grid.toRows)
private def box30251_8_gram10_right : Option (Grid 12) := box30251_8_gram10_rightRows.map Grid.ofRows
private theorem box30251_8_gram10_right_eq : splitChild? row30251Orientation.signs box30251_8_gram0_right 0 0 3 10 (-114671920349500) true = box30251_8_gram10_right := by decide +kernel

private theorem box30251_8_gram11_run : box30251_8_gram10_left.bind (run row30251Orientation.signs 0 0x0) = box30251_8_gram10_left :=
  run_from_zero row30251Orientation.signs 0 box30251_8_gram10_left

private def box30251_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram10_left 0 0 0 5 (113305408813951) false).map Grid.toRows)
private def box30251_8_gram11_left : Option (Grid 12) := box30251_8_gram11_leftRows.map Grid.ofRows
private theorem box30251_8_gram11_left_eq : splitChild? row30251Orientation.signs box30251_8_gram10_left 0 0 0 5 (113305408813951) false = box30251_8_gram11_left := by decide +kernel

private def box30251_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram10_left 0 0 0 5 (113305408813951) true).map Grid.toRows)
private def box30251_8_gram11_right : Option (Grid 12) := box30251_8_gram11_rightRows.map Grid.ofRows
private theorem box30251_8_gram11_right_eq : splitChild? row30251Orientation.signs box30251_8_gram10_left 0 0 0 5 (113305408813951) true = box30251_8_gram11_right := by decide +kernel

private theorem box30251_8_gram12_run : box30251_8_gram11_left.bind (run row30251Orientation.signs 0 0x0) = box30251_8_gram11_left :=
  run_from_zero row30251Orientation.signs 0 box30251_8_gram11_left

private def box30251_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram11_left 0 0 3 5 (-68451477373796) false).map Grid.toRows)
private def box30251_8_gram12_left : Option (Grid 12) := box30251_8_gram12_leftRows.map Grid.ofRows
private theorem box30251_8_gram12_left_eq : splitChild? row30251Orientation.signs box30251_8_gram11_left 0 0 3 5 (-68451477373796) false = box30251_8_gram12_left := by decide +kernel

private def box30251_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram11_left 0 0 3 5 (-68451477373796) true).map Grid.toRows)
private def box30251_8_gram12_right : Option (Grid 12) := box30251_8_gram12_rightRows.map Grid.ofRows
private theorem box30251_8_gram12_right_eq : splitChild? row30251Orientation.signs box30251_8_gram11_left 0 0 3 5 (-68451477373796) true = box30251_8_gram12_right := by decide +kernel

private theorem box30251_8_gram13_run : box30251_8_gram12_left.bind (run row30251Orientation.signs 0 0x0) = box30251_8_gram12_left :=
  run_from_zero row30251Orientation.signs 0 box30251_8_gram12_left

private def box30251_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram12_left 0 0 3 10 (-160892363325204) false).map Grid.toRows)
private def box30251_8_gram13_left : Option (Grid 12) := box30251_8_gram13_leftRows.map Grid.ofRows
private theorem box30251_8_gram13_left_eq : splitChild? row30251Orientation.signs box30251_8_gram12_left 0 0 3 10 (-160892363325204) false = box30251_8_gram13_left := by decide +kernel

private def box30251_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram12_left 0 0 3 10 (-160892363325204) true).map Grid.toRows)
private def box30251_8_gram13_right : Option (Grid 12) := box30251_8_gram13_rightRows.map Grid.ofRows
private theorem box30251_8_gram13_right_eq : splitChild? row30251Orientation.signs box30251_8_gram12_left 0 0 3 10 (-160892363325204) true = box30251_8_gram13_right := by decide +kernel

private def box30251_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram13_left.bind (run row30251Orientation.signs 4 0x807387a375a3a853))).map Grid.toRows)
private def box30251_8_gram14_run0 : Option (Grid 12) := box30251_8_gram14_run0Rows.map Grid.ofRows
private theorem box30251_8_gram14_run0_eq : (box30251_8_gram13_left.bind (run row30251Orientation.signs 4 0x807387a375a3a853)) = box30251_8_gram14_run0 := by decide +kernel

private theorem box30251_8_gram14_run : box30251_8_gram13_left.bind (run row30251Orientation.signs 4 0x807387a375a3a853) = box30251_8_gram14_run0 :=
  box30251_8_gram14_run0_eq

private def box30251_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram14_run0 0 0 0 5 (67768221606021) false).map Grid.toRows)
private def box30251_8_gram14_left : Option (Grid 12) := box30251_8_gram14_leftRows.map Grid.ofRows
private theorem box30251_8_gram14_left_eq : splitChild? row30251Orientation.signs box30251_8_gram14_run0 0 0 0 5 (67768221606021) false = box30251_8_gram14_left := by decide +kernel

private def box30251_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram14_run0 0 0 0 5 (67768221606021) true).map Grid.toRows)
private def box30251_8_gram14_right : Option (Grid 12) := box30251_8_gram14_rightRows.map Grid.ofRows
private theorem box30251_8_gram14_right_eq : splitChild? row30251Orientation.signs box30251_8_gram14_run0 0 0 0 5 (67768221606021) true = box30251_8_gram14_right := by decide +kernel

private def box30251_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram14_left.bind (run row30251Orientation.signs 7 0x2150502121505021215050212150))).map Grid.toRows)
private def box30251_8_gram15_run0 : Option (Grid 12) := box30251_8_gram15_run0Rows.map Grid.ofRows
private theorem box30251_8_gram15_run0_eq : (box30251_8_gram14_left.bind (run row30251Orientation.signs 7 0x2150502121505021215050212150)) = box30251_8_gram15_run0 := by decide +kernel

private theorem box30251_8_gram15_run : box30251_8_gram14_left.bind (run row30251Orientation.signs 7 0x2150502121505021215050212150) = box30251_8_gram15_run0 :=
  box30251_8_gram15_run0_eq

def box30251_8_gram15 : Tree 12 := .close 7 0x2150502121505021215050212150
private theorem box30251_8_gram15_checked : box30251_8_gram15.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram14_left = true :=
  Tree.checkToFrom_close_eq box30251_8_gram15_run (by decide +kernel)

private def box30251_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram14_right.bind (run row30251Orientation.signs 4 0x7130318080532150))).map Grid.toRows)
private def box30251_8_gram16_run0 : Option (Grid 12) := box30251_8_gram16_run0Rows.map Grid.ofRows
private theorem box30251_8_gram16_run0_eq : (box30251_8_gram14_right.bind (run row30251Orientation.signs 4 0x7130318080532150)) = box30251_8_gram16_run0 := by decide +kernel

private theorem box30251_8_gram16_run : box30251_8_gram14_right.bind (run row30251Orientation.signs 4 0x7130318080532150) = box30251_8_gram16_run0 :=
  box30251_8_gram16_run0_eq

private def box30251_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram16_run0 0 0 3 5 (-91561698861648) false).map Grid.toRows)
private def box30251_8_gram16_left : Option (Grid 12) := box30251_8_gram16_leftRows.map Grid.ofRows
private theorem box30251_8_gram16_left_eq : splitChild? row30251Orientation.signs box30251_8_gram16_run0 0 0 3 5 (-91561698861648) false = box30251_8_gram16_left := by decide +kernel

private def box30251_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram16_run0 0 0 3 5 (-91561698861648) true).map Grid.toRows)
private def box30251_8_gram16_right : Option (Grid 12) := box30251_8_gram16_rightRows.map Grid.ofRows
private theorem box30251_8_gram16_right_eq : splitChild? row30251Orientation.signs box30251_8_gram16_run0 0 0 3 5 (-91561698861648) true = box30251_8_gram16_right := by decide +kernel

private def box30251_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram16_left.bind (run row30251Orientation.signs 4 0x53a7a37575a37530))).map Grid.toRows)
private def box30251_8_gram17_run0 : Option (Grid 12) := box30251_8_gram17_run0Rows.map Grid.ofRows
private theorem box30251_8_gram17_run0_eq : (box30251_8_gram16_left.bind (run row30251Orientation.signs 4 0x53a7a37575a37530)) = box30251_8_gram17_run0 := by decide +kernel

private theorem box30251_8_gram17_run : box30251_8_gram16_left.bind (run row30251Orientation.signs 4 0x53a7a37575a37530) = box30251_8_gram17_run0 :=
  box30251_8_gram17_run0_eq

def box30251_8_gram17 : Tree 12 := .close 4 0x53a7a37575a37530
private theorem box30251_8_gram17_checked : box30251_8_gram17.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram16_left = true :=
  Tree.checkToFrom_close_eq box30251_8_gram17_run (by decide +kernel)

private def box30251_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram16_right.bind (run row30251Orientation.signs 32 0xa87587a075a0a8607530a62080a6a086a083a6738073706350636053a0626052768187606120a083a6736573605360527681612065736053605276817130718365738073875376813180612071a575a3a853875380536053))).map Grid.toRows)
private def box30251_8_gram18_run0 : Option (Grid 12) := box30251_8_gram18_run0Rows.map Grid.ofRows
private theorem box30251_8_gram18_run0_eq : (box30251_8_gram16_right.bind (run row30251Orientation.signs 32 0xa87587a075a0a8607530a62080a6a086a083a6738073706350636053a0626052768187606120a083a6736573605360527681612065736053605276817130718365738073875376813180612071a575a3a853875380536053)) = box30251_8_gram18_run0 := by decide +kernel

private def box30251_8_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram18_run0.bind (run row30251Orientation.signs 12 0xa87587a075a0a8607530a62080a6a086a083a67380737063))).map Grid.toRows)
private def box30251_8_gram18_run32 : Option (Grid 12) := box30251_8_gram18_run32Rows.map Grid.ofRows
private theorem box30251_8_gram18_run32_eq : (box30251_8_gram18_run0.bind (run row30251Orientation.signs 12 0xa87587a075a0a8607530a62080a6a086a083a67380737063)) = box30251_8_gram18_run32 := by decide +kernel

private theorem box30251_8_gram18_run : box30251_8_gram16_right.bind (run row30251Orientation.signs 44 0xa87587a075a0a8607530a62080a6a086a083a6738073706350636053a0626052768187606120a083a6736573605360527681612065736053605276817130718365738073875376813180612071a575a3a853875380536053) = box30251_8_gram18_run32 :=
  run_from_eq row30251Orientation.signs 32 12 0xa87587a075a0a8607530a62080a6a086a083a6738073706350636053a0626052768187606120a083a6736573605360527681612065736053605276817130718365738073875376813180612071a575a3a853875380536053 box30251_8_gram18_run0_eq (box30251_8_gram18_run32_eq)

def box30251_8_gram18 : Tree 12 := .close 44 0xa87587a075a0a8607530a62080a6a086a083a6738073706350636053a0626052768187606120a083a6736573605360527681612065736053605276817130718365738073875376813180612071a575a3a853875380536053
private theorem box30251_8_gram18_checked : box30251_8_gram18.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram16_right = true :=
  Tree.checkToFrom_close_eq box30251_8_gram18_run (by decide +kernel)

def box30251_8_gram16 : Tree 12 := .split 4 0x7130318080532150 3 5 (-91561698861648) box30251_8_gram17 box30251_8_gram18
private theorem box30251_8_gram16_checked : box30251_8_gram16.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram14_right = true :=
  Tree.checkToFrom_split_eq box30251_8_gram16_run box30251_8_gram16_left_eq box30251_8_gram16_right_eq box30251_8_gram17_checked box30251_8_gram18_checked

def box30251_8_gram14 : Tree 12 := .split 4 0x807387a375a3a853 0 5 (67768221606021) box30251_8_gram15 box30251_8_gram16
private theorem box30251_8_gram14_checked : box30251_8_gram14.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram13_left = true :=
  Tree.checkToFrom_split_eq box30251_8_gram14_run box30251_8_gram14_left_eq box30251_8_gram14_right_eq box30251_8_gram15_checked box30251_8_gram16_checked

private def box30251_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram13_right.bind (run row30251Orientation.signs 4 0x76838073875375a3))).map Grid.toRows)
private def box30251_8_gram19_run0 : Option (Grid 12) := box30251_8_gram19_run0Rows.map Grid.ofRows
private theorem box30251_8_gram19_run0_eq : (box30251_8_gram13_right.bind (run row30251Orientation.signs 4 0x76838073875375a3)) = box30251_8_gram19_run0 := by decide +kernel

private theorem box30251_8_gram19_run : box30251_8_gram13_right.bind (run row30251Orientation.signs 4 0x76838073875375a3) = box30251_8_gram19_run0 :=
  box30251_8_gram19_run0_eq

private def box30251_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram19_run0 0 0 0 5 (67768221606021) false).map Grid.toRows)
private def box30251_8_gram19_left : Option (Grid 12) := box30251_8_gram19_leftRows.map Grid.ofRows
private theorem box30251_8_gram19_left_eq : splitChild? row30251Orientation.signs box30251_8_gram19_run0 0 0 0 5 (67768221606021) false = box30251_8_gram19_left := by decide +kernel

private def box30251_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram19_run0 0 0 0 5 (67768221606021) true).map Grid.toRows)
private def box30251_8_gram19_right : Option (Grid 12) := box30251_8_gram19_rightRows.map Grid.ofRows
private theorem box30251_8_gram19_right_eq : splitChild? row30251Orientation.signs box30251_8_gram19_run0 0 0 0 5 (67768221606021) true = box30251_8_gram19_right := by decide +kernel

private def box30251_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram19_left.bind (run row30251Orientation.signs 7 0x2150502121505021215050212150))).map Grid.toRows)
private def box30251_8_gram20_run0 : Option (Grid 12) := box30251_8_gram20_run0Rows.map Grid.ofRows
private theorem box30251_8_gram20_run0_eq : (box30251_8_gram19_left.bind (run row30251Orientation.signs 7 0x2150502121505021215050212150)) = box30251_8_gram20_run0 := by decide +kernel

private theorem box30251_8_gram20_run : box30251_8_gram19_left.bind (run row30251Orientation.signs 7 0x2150502121505021215050212150) = box30251_8_gram20_run0 :=
  box30251_8_gram20_run0_eq

def box30251_8_gram20 : Tree 12 := .close 7 0x2150502121505021215050212150
private theorem box30251_8_gram20_checked : box30251_8_gram20.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram19_left = true :=
  Tree.checkToFrom_close_eq box30251_8_gram20_run (by decide +kernel)

private def box30251_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram19_right.bind (run row30251Orientation.signs 6 0xa6737130a051318080532150))).map Grid.toRows)
private def box30251_8_gram21_run0 : Option (Grid 12) := box30251_8_gram21_run0Rows.map Grid.ofRows
private theorem box30251_8_gram21_run0_eq : (box30251_8_gram19_right.bind (run row30251Orientation.signs 6 0xa6737130a051318080532150)) = box30251_8_gram21_run0 := by decide +kernel

private theorem box30251_8_gram21_run : box30251_8_gram19_right.bind (run row30251Orientation.signs 6 0xa6737130a051318080532150) = box30251_8_gram21_run0 :=
  box30251_8_gram21_run0_eq

private def box30251_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram21_run0 0 0 3 5 (-91561698861648) false).map Grid.toRows)
private def box30251_8_gram21_left : Option (Grid 12) := box30251_8_gram21_leftRows.map Grid.ofRows
private theorem box30251_8_gram21_left_eq : splitChild? row30251Orientation.signs box30251_8_gram21_run0 0 0 3 5 (-91561698861648) false = box30251_8_gram21_left := by decide +kernel

private def box30251_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram21_run0 0 0 3 5 (-91561698861648) true).map Grid.toRows)
private def box30251_8_gram21_right : Option (Grid 12) := box30251_8_gram21_rightRows.map Grid.ofRows
private theorem box30251_8_gram21_right_eq : splitChild? row30251Orientation.signs box30251_8_gram21_run0 0 0 3 5 (-91561698861648) true = box30251_8_gram21_right := by decide +kernel

private def box30251_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram21_left.bind (run row30251Orientation.signs 19 0xa08680a3a673a062a6527681a05165313180a120612071a5a185a0838073a853875360537530))).map Grid.toRows)
private def box30251_8_gram22_run0 : Option (Grid 12) := box30251_8_gram22_run0Rows.map Grid.ofRows
private theorem box30251_8_gram22_run0_eq : (box30251_8_gram21_left.bind (run row30251Orientation.signs 19 0xa08680a3a673a062a6527681a05165313180a120612071a5a185a0838073a853875360537530)) = box30251_8_gram22_run0 := by decide +kernel

private theorem box30251_8_gram22_run : box30251_8_gram21_left.bind (run row30251Orientation.signs 19 0xa08680a3a673a062a6527681a05165313180a120612071a5a185a0838073a853875360537530) = box30251_8_gram22_run0 :=
  box30251_8_gram22_run0_eq

def box30251_8_gram22 : Tree 12 := .close 19 0xa08680a3a673a062a6527681a05165313180a120612071a5a185a0838073a853875360537530
private theorem box30251_8_gram22_checked : box30251_8_gram22.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram21_left = true :=
  Tree.checkToFrom_close_eq box30251_8_gram22_run (by decide +kernel)

private def box30251_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram21_right.bind (run row30251Orientation.signs 22 0xa08680a3a67360a2a06260527681a051a120a083a6736573807387537681612071a575a3a853875380536053))).map Grid.toRows)
private def box30251_8_gram23_run0 : Option (Grid 12) := box30251_8_gram23_run0Rows.map Grid.ofRows
private theorem box30251_8_gram23_run0_eq : (box30251_8_gram21_right.bind (run row30251Orientation.signs 22 0xa08680a3a67360a2a06260527681a051a120a083a6736573807387537681612071a575a3a853875380536053)) = box30251_8_gram23_run0 := by decide +kernel

private theorem box30251_8_gram23_run : box30251_8_gram21_right.bind (run row30251Orientation.signs 22 0xa08680a3a67360a2a06260527681a051a120a083a6736573807387537681612071a575a3a853875380536053) = box30251_8_gram23_run0 :=
  box30251_8_gram23_run0_eq

def box30251_8_gram23 : Tree 12 := .close 22 0xa08680a3a67360a2a06260527681a051a120a083a6736573807387537681612071a575a3a853875380536053
private theorem box30251_8_gram23_checked : box30251_8_gram23.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram21_right = true :=
  Tree.checkToFrom_close_eq box30251_8_gram23_run (by decide +kernel)

def box30251_8_gram21 : Tree 12 := .split 6 0xa6737130a051318080532150 3 5 (-91561698861648) box30251_8_gram22 box30251_8_gram23
private theorem box30251_8_gram21_checked : box30251_8_gram21.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram19_right = true :=
  Tree.checkToFrom_split_eq box30251_8_gram21_run box30251_8_gram21_left_eq box30251_8_gram21_right_eq box30251_8_gram22_checked box30251_8_gram23_checked

def box30251_8_gram19 : Tree 12 := .split 4 0x76838073875375a3 0 5 (67768221606021) box30251_8_gram20 box30251_8_gram21
private theorem box30251_8_gram19_checked : box30251_8_gram19.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram13_right = true :=
  Tree.checkToFrom_split_eq box30251_8_gram19_run box30251_8_gram19_left_eq box30251_8_gram19_right_eq box30251_8_gram20_checked box30251_8_gram21_checked

def box30251_8_gram13 : Tree 12 := .split 0 0x0 3 10 (-160892363325204) box30251_8_gram14 box30251_8_gram19
private theorem box30251_8_gram13_checked : box30251_8_gram13.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram12_left = true :=
  Tree.checkToFrom_split_eq box30251_8_gram13_run box30251_8_gram13_left_eq box30251_8_gram13_right_eq box30251_8_gram14_checked box30251_8_gram19_checked

private theorem box30251_8_gram24_run : box30251_8_gram12_right.bind (run row30251Orientation.signs 0 0x0) = box30251_8_gram12_right :=
  run_from_zero row30251Orientation.signs 0 box30251_8_gram12_right

private def box30251_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram12_right 0 0 3 10 (-160892363325204) false).map Grid.toRows)
private def box30251_8_gram24_left : Option (Grid 12) := box30251_8_gram24_leftRows.map Grid.ofRows
private theorem box30251_8_gram24_left_eq : splitChild? row30251Orientation.signs box30251_8_gram12_right 0 0 3 10 (-160892363325204) false = box30251_8_gram24_left := by decide +kernel

private def box30251_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram12_right 0 0 3 10 (-160892363325204) true).map Grid.toRows)
private def box30251_8_gram24_right : Option (Grid 12) := box30251_8_gram24_rightRows.map Grid.ofRows
private theorem box30251_8_gram24_right_eq : splitChild? row30251Orientation.signs box30251_8_gram12_right 0 0 3 10 (-160892363325204) true = box30251_8_gram24_right := by decide +kernel

private def box30251_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram24_left.bind (run row30251Orientation.signs 5 0x87537583807387a3a853))).map Grid.toRows)
private def box30251_8_gram25_run0 : Option (Grid 12) := box30251_8_gram25_run0Rows.map Grid.ofRows
private theorem box30251_8_gram25_run0_eq : (box30251_8_gram24_left.bind (run row30251Orientation.signs 5 0x87537583807387a3a853)) = box30251_8_gram25_run0 := by decide +kernel

private theorem box30251_8_gram25_run : box30251_8_gram24_left.bind (run row30251Orientation.signs 5 0x87537583807387a3a853) = box30251_8_gram25_run0 :=
  box30251_8_gram25_run0_eq

private def box30251_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram25_run0 0 0 0 5 (67768221606021) false).map Grid.toRows)
private def box30251_8_gram25_left : Option (Grid 12) := box30251_8_gram25_leftRows.map Grid.ofRows
private theorem box30251_8_gram25_left_eq : splitChild? row30251Orientation.signs box30251_8_gram25_run0 0 0 0 5 (67768221606021) false = box30251_8_gram25_left := by decide +kernel

private def box30251_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram25_run0 0 0 0 5 (67768221606021) true).map Grid.toRows)
private def box30251_8_gram25_right : Option (Grid 12) := box30251_8_gram25_rightRows.map Grid.ofRows
private theorem box30251_8_gram25_right_eq : splitChild? row30251Orientation.signs box30251_8_gram25_run0 0 0 0 5 (67768221606021) true = box30251_8_gram25_right := by decide +kernel

private def box30251_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram25_left.bind (run row30251Orientation.signs 7 0x2150502121505021215050212150))).map Grid.toRows)
private def box30251_8_gram26_run0 : Option (Grid 12) := box30251_8_gram26_run0Rows.map Grid.ofRows
private theorem box30251_8_gram26_run0_eq : (box30251_8_gram25_left.bind (run row30251Orientation.signs 7 0x2150502121505021215050212150)) = box30251_8_gram26_run0 := by decide +kernel

private theorem box30251_8_gram26_run : box30251_8_gram25_left.bind (run row30251Orientation.signs 7 0x2150502121505021215050212150) = box30251_8_gram26_run0 :=
  box30251_8_gram26_run0_eq

def box30251_8_gram26 : Tree 12 := .close 7 0x2150502121505021215050212150
private theorem box30251_8_gram26_checked : box30251_8_gram26.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram25_left = true :=
  Tree.checkToFrom_close_eq box30251_8_gram26_run (by decide +kernel)

private def box30251_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram25_right.bind (run row30251Orientation.signs 5 0x71303180321080532150))).map Grid.toRows)
private def box30251_8_gram27_run0 : Option (Grid 12) := box30251_8_gram27_run0Rows.map Grid.ofRows
private theorem box30251_8_gram27_run0_eq : (box30251_8_gram25_right.bind (run row30251Orientation.signs 5 0x71303180321080532150)) = box30251_8_gram27_run0 := by decide +kernel

private theorem box30251_8_gram27_run : box30251_8_gram25_right.bind (run row30251Orientation.signs 5 0x71303180321080532150) = box30251_8_gram27_run0 :=
  box30251_8_gram27_run0_eq

private def box30251_8_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram27_run0 0 0 3 10 (-184002584813056) false).map Grid.toRows)
private def box30251_8_gram27_left : Option (Grid 12) := box30251_8_gram27_leftRows.map Grid.ofRows
private theorem box30251_8_gram27_left_eq : splitChild? row30251Orientation.signs box30251_8_gram27_run0 0 0 3 10 (-184002584813056) false = box30251_8_gram27_left := by decide +kernel

private def box30251_8_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram27_run0 0 0 3 10 (-184002584813056) true).map Grid.toRows)
private def box30251_8_gram27_right : Option (Grid 12) := box30251_8_gram27_rightRows.map Grid.ofRows
private theorem box30251_8_gram27_right_eq : splitChild? row30251Orientation.signs box30251_8_gram27_run0 0 0 3 10 (-184002584813056) true = box30251_8_gram27_right := by decide +kernel

private def box30251_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram27_left.bind (run row30251Orientation.signs 5 0xa084a85353a775a353a7))).map Grid.toRows)
private def box30251_8_gram28_run0 : Option (Grid 12) := box30251_8_gram28_run0Rows.map Grid.ofRows
private theorem box30251_8_gram28_run0_eq : (box30251_8_gram27_left.bind (run row30251Orientation.signs 5 0xa084a85353a775a353a7)) = box30251_8_gram28_run0 := by decide +kernel

private theorem box30251_8_gram28_run : box30251_8_gram27_left.bind (run row30251Orientation.signs 5 0xa084a85353a775a353a7) = box30251_8_gram28_run0 :=
  box30251_8_gram28_run0_eq

def box30251_8_gram28 : Tree 12 := .close 5 0xa084a85353a775a353a7
private theorem box30251_8_gram28_checked : box30251_8_gram28.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram27_left = true :=
  Tree.checkToFrom_close_eq box30251_8_gram28_run (by decide +kernel)

private def box30251_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram27_right.bind (run row30251Orientation.signs 32 0x8651863165a0813061303120608780a6a0866185a673657360a2a0628062768171a08760326061206087a184a673a85360a2a062605276816120608784a571a5618575a3a083a6736573807380537681a051612053a7608771a5a18487a375a3))).map Grid.toRows)
private def box30251_8_gram29_run0 : Option (Grid 12) := box30251_8_gram29_run0Rows.map Grid.ofRows
private theorem box30251_8_gram29_run0_eq : (box30251_8_gram27_right.bind (run row30251Orientation.signs 32 0x8651863165a0813061303120608780a6a0866185a673657360a2a0628062768171a08760326061206087a184a673a85360a2a062605276816120608784a571a5618575a3a083a6736573807380537681a051612053a7608771a5a18487a375a3)) = box30251_8_gram29_run0 := by decide +kernel

private def box30251_8_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram29_run0.bind (run row30251Orientation.signs 16 0x8651863165a0813061303120608780a6a0866185a673657360a2a06280627681))).map Grid.toRows)
private def box30251_8_gram29_run32 : Option (Grid 12) := box30251_8_gram29_run32Rows.map Grid.ofRows
private theorem box30251_8_gram29_run32_eq : (box30251_8_gram29_run0.bind (run row30251Orientation.signs 16 0x8651863165a0813061303120608780a6a0866185a673657360a2a06280627681)) = box30251_8_gram29_run32 := by decide +kernel

private theorem box30251_8_gram29_run : box30251_8_gram27_right.bind (run row30251Orientation.signs 48 0x8651863165a0813061303120608780a6a0866185a673657360a2a0628062768171a08760326061206087a184a673a85360a2a062605276816120608784a571a5618575a3a083a6736573807380537681a051612053a7608771a5a18487a375a3) = box30251_8_gram29_run32 :=
  run_from_eq row30251Orientation.signs 32 16 0x8651863165a0813061303120608780a6a0866185a673657360a2a0628062768171a08760326061206087a184a673a85360a2a062605276816120608784a571a5618575a3a083a6736573807380537681a051612053a7608771a5a18487a375a3 box30251_8_gram29_run0_eq (box30251_8_gram29_run32_eq)

def box30251_8_gram29 : Tree 12 := .close 48 0x8651863165a0813061303120608780a6a0866185a673657360a2a0628062768171a08760326061206087a184a673a85360a2a062605276816120608784a571a5618575a3a083a6736573807380537681a051612053a7608771a5a18487a375a3
private theorem box30251_8_gram29_checked : box30251_8_gram29.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram27_right = true :=
  Tree.checkToFrom_close_eq box30251_8_gram29_run (by decide +kernel)

def box30251_8_gram27 : Tree 12 := .split 5 0x71303180321080532150 3 10 (-184002584813056) box30251_8_gram28 box30251_8_gram29
private theorem box30251_8_gram27_checked : box30251_8_gram27.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram25_right = true :=
  Tree.checkToFrom_split_eq box30251_8_gram27_run box30251_8_gram27_left_eq box30251_8_gram27_right_eq box30251_8_gram28_checked box30251_8_gram29_checked

def box30251_8_gram25 : Tree 12 := .split 5 0x87537583807387a3a853 0 5 (67768221606021) box30251_8_gram26 box30251_8_gram27
private theorem box30251_8_gram25_checked : box30251_8_gram25.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram24_left = true :=
  Tree.checkToFrom_split_eq box30251_8_gram25_run box30251_8_gram25_left_eq box30251_8_gram25_right_eq box30251_8_gram26_checked box30251_8_gram27_checked

private theorem box30251_8_gram30_run : box30251_8_gram24_right.bind (run row30251Orientation.signs 0 0x0) = box30251_8_gram24_right :=
  run_from_zero row30251Orientation.signs 0 box30251_8_gram24_right

private def box30251_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram24_right 0 0 0 5 (67768221606021) false).map Grid.toRows)
private def box30251_8_gram30_left : Option (Grid 12) := box30251_8_gram30_leftRows.map Grid.ofRows
private theorem box30251_8_gram30_left_eq : splitChild? row30251Orientation.signs box30251_8_gram24_right 0 0 0 5 (67768221606021) false = box30251_8_gram30_left := by decide +kernel

private def box30251_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram24_right 0 0 0 5 (67768221606021) true).map Grid.toRows)
private def box30251_8_gram30_right : Option (Grid 12) := box30251_8_gram30_rightRows.map Grid.ofRows
private theorem box30251_8_gram30_right_eq : splitChild? row30251Orientation.signs box30251_8_gram24_right 0 0 0 5 (67768221606021) true = box30251_8_gram30_right := by decide +kernel

private def box30251_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram30_left.bind (run row30251Orientation.signs 7 0x2150502121505021215050212150))).map Grid.toRows)
private def box30251_8_gram31_run0 : Option (Grid 12) := box30251_8_gram31_run0Rows.map Grid.ofRows
private theorem box30251_8_gram31_run0_eq : (box30251_8_gram30_left.bind (run row30251Orientation.signs 7 0x2150502121505021215050212150)) = box30251_8_gram31_run0 := by decide +kernel

private theorem box30251_8_gram31_run : box30251_8_gram30_left.bind (run row30251Orientation.signs 7 0x2150502121505021215050212150) = box30251_8_gram31_run0 :=
  box30251_8_gram31_run0_eq

def box30251_8_gram31 : Tree 12 := .close 7 0x2150502121505021215050212150
private theorem box30251_8_gram31_checked : box30251_8_gram31.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram30_left = true :=
  Tree.checkToFrom_close_eq box30251_8_gram31_run (by decide +kernel)

private def box30251_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram30_right.bind (run row30251Orientation.signs 2 0x32102150))).map Grid.toRows)
private def box30251_8_gram32_run0 : Option (Grid 12) := box30251_8_gram32_run0Rows.map Grid.ofRows
private theorem box30251_8_gram32_run0_eq : (box30251_8_gram30_right.bind (run row30251Orientation.signs 2 0x32102150)) = box30251_8_gram32_run0 := by decide +kernel

private theorem box30251_8_gram32_run : box30251_8_gram30_right.bind (run row30251Orientation.signs 2 0x32102150) = box30251_8_gram32_run0 :=
  box30251_8_gram32_run0_eq

private def box30251_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram32_run0 0 0 3 5 (-45341255885944) false).map Grid.toRows)
private def box30251_8_gram32_left : Option (Grid 12) := box30251_8_gram32_leftRows.map Grid.ofRows
private theorem box30251_8_gram32_left_eq : splitChild? row30251Orientation.signs box30251_8_gram32_run0 0 0 3 5 (-45341255885944) false = box30251_8_gram32_left := by decide +kernel

private def box30251_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram32_run0 0 0 3 5 (-45341255885944) true).map Grid.toRows)
private def box30251_8_gram32_right : Option (Grid 12) := box30251_8_gram32_rightRows.map Grid.ofRows
private theorem box30251_8_gram32_right_eq : splitChild? row30251Orientation.signs box30251_8_gram32_run0 0 0 3 5 (-45341255885944) true = box30251_8_gram32_right := by decide +kernel

private def box30251_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram32_left.bind (run row30251Orientation.signs 8 0xa051713031808073875375a380536053))).map Grid.toRows)
private def box30251_8_gram33_run0 : Option (Grid 12) := box30251_8_gram33_run0Rows.map Grid.ofRows
private theorem box30251_8_gram33_run0_eq : (box30251_8_gram32_left.bind (run row30251Orientation.signs 8 0xa051713031808073875375a380536053)) = box30251_8_gram33_run0 := by decide +kernel

private theorem box30251_8_gram33_run : box30251_8_gram32_left.bind (run row30251Orientation.signs 8 0xa051713031808073875375a380536053) = box30251_8_gram33_run0 :=
  box30251_8_gram33_run0_eq

private def box30251_8_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram33_run0 0 0 3 10 (-137782141837352) false).map Grid.toRows)
private def box30251_8_gram33_left : Option (Grid 12) := box30251_8_gram33_leftRows.map Grid.ofRows
private theorem box30251_8_gram33_left_eq : splitChild? row30251Orientation.signs box30251_8_gram33_run0 0 0 3 10 (-137782141837352) false = box30251_8_gram33_left := by decide +kernel

private def box30251_8_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram33_run0 0 0 3 10 (-137782141837352) true).map Grid.toRows)
private def box30251_8_gram33_right : Option (Grid 12) := box30251_8_gram33_rightRows.map Grid.ofRows
private theorem box30251_8_gram33_right_eq : splitChild? row30251Orientation.signs box30251_8_gram33_run0 0 0 3 10 (-137782141837352) true = box30251_8_gram33_right := by decide +kernel

private def box30251_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram33_left.bind (run row30251Orientation.signs 26 0x60a5a065a6736573506360a27681712061206087a083a6736573807372638753a051327076507250a12071a5728575a3a083a853))).map Grid.toRows)
private def box30251_8_gram34_run0 : Option (Grid 12) := box30251_8_gram34_run0Rows.map Grid.ofRows
private theorem box30251_8_gram34_run0_eq : (box30251_8_gram33_left.bind (run row30251Orientation.signs 26 0x60a5a065a6736573506360a27681712061206087a083a6736573807372638753a051327076507250a12071a5728575a3a083a853)) = box30251_8_gram34_run0 := by decide +kernel

private theorem box30251_8_gram34_run : box30251_8_gram33_left.bind (run row30251Orientation.signs 26 0x60a5a065a6736573506360a27681712061206087a083a6736573807372638753a051327076507250a12071a5728575a3a083a853) = box30251_8_gram34_run0 :=
  box30251_8_gram34_run0_eq

def box30251_8_gram34 : Tree 12 := .close 26 0x60a5a065a6736573506360a27681712061206087a083a6736573807372638753a051327076507250a12071a5728575a3a083a853
private theorem box30251_8_gram34_checked : box30251_8_gram34.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram33_left = true :=
  Tree.checkToFrom_close_eq box30251_8_gram34_run (by decide +kernel)

private def box30251_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram33_right.bind (run row30251Orientation.signs 14 0x60526032321031a56573327076507250a120728587a375a3a083a853))).map Grid.toRows)
private def box30251_8_gram35_run0 : Option (Grid 12) := box30251_8_gram35_run0Rows.map Grid.ofRows
private theorem box30251_8_gram35_run0_eq : (box30251_8_gram33_right.bind (run row30251Orientation.signs 14 0x60526032321031a56573327076507250a120728587a375a3a083a853)) = box30251_8_gram35_run0 := by decide +kernel

private theorem box30251_8_gram35_run : box30251_8_gram33_right.bind (run row30251Orientation.signs 14 0x60526032321031a56573327076507250a120728587a375a3a083a853) = box30251_8_gram35_run0 :=
  box30251_8_gram35_run0_eq

def box30251_8_gram35 : Tree 12 := .close 14 0x60526032321031a56573327076507250a120728587a375a3a083a853
private theorem box30251_8_gram35_checked : box30251_8_gram35.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram33_right = true :=
  Tree.checkToFrom_close_eq box30251_8_gram35_run (by decide +kernel)

def box30251_8_gram33 : Tree 12 := .split 8 0xa051713031808073875375a380536053 3 10 (-137782141837352) box30251_8_gram34 box30251_8_gram35
private theorem box30251_8_gram33_checked : box30251_8_gram33.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram32_left = true :=
  Tree.checkToFrom_split_eq box30251_8_gram33_run box30251_8_gram33_left_eq box30251_8_gram33_right_eq box30251_8_gram34_checked box30251_8_gram35_checked

private def box30251_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram32_right.bind (run row30251Orientation.signs 32 0x862082a680a6a065a67365735063605360a26582a0628652a65076508265a083a6736573806360a27650a083806360536052a051a184a673657376b8a69884a575a3a85387538053))).map Grid.toRows)
private def box30251_8_gram36_run0 : Option (Grid 12) := box30251_8_gram36_run0Rows.map Grid.ofRows
private theorem box30251_8_gram36_run0_eq : (box30251_8_gram32_right.bind (run row30251Orientation.signs 32 0x862082a680a6a065a67365735063605360a26582a0628652a65076508265a083a6736573806360a27650a083806360536052a051a184a673657376b8a69884a575a3a85387538053)) = box30251_8_gram36_run0 := by decide +kernel

private def box30251_8_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram36_run0.bind (run row30251Orientation.signs 4 0x862082a680a6a065))).map Grid.toRows)
private def box30251_8_gram36_run32 : Option (Grid 12) := box30251_8_gram36_run32Rows.map Grid.ofRows
private theorem box30251_8_gram36_run32_eq : (box30251_8_gram36_run0.bind (run row30251Orientation.signs 4 0x862082a680a6a065)) = box30251_8_gram36_run32 := by decide +kernel

private theorem box30251_8_gram36_run : box30251_8_gram32_right.bind (run row30251Orientation.signs 36 0x862082a680a6a065a67365735063605360a26582a0628652a65076508265a083a6736573806360a27650a083806360536052a051a184a673657376b8a69884a575a3a85387538053) = box30251_8_gram36_run32 :=
  run_from_eq row30251Orientation.signs 32 4 0x862082a680a6a065a67365735063605360a26582a0628652a65076508265a083a6736573806360a27650a083806360536052a051a184a673657376b8a69884a575a3a85387538053 box30251_8_gram36_run0_eq (box30251_8_gram36_run32_eq)

def box30251_8_gram36 : Tree 12 := .close 36 0x862082a680a6a065a67365735063605360a26582a0628652a65076508265a083a6736573806360a27650a083806360536052a051a184a673657376b8a69884a575a3a85387538053
private theorem box30251_8_gram36_checked : box30251_8_gram36.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram32_right = true :=
  Tree.checkToFrom_close_eq box30251_8_gram36_run (by decide +kernel)

def box30251_8_gram32 : Tree 12 := .split 2 0x32102150 3 5 (-45341255885944) box30251_8_gram33 box30251_8_gram36
private theorem box30251_8_gram32_checked : box30251_8_gram32.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram30_right = true :=
  Tree.checkToFrom_split_eq box30251_8_gram32_run box30251_8_gram32_left_eq box30251_8_gram32_right_eq box30251_8_gram33_checked box30251_8_gram36_checked

def box30251_8_gram30 : Tree 12 := .split 0 0x0 0 5 (67768221606021) box30251_8_gram31 box30251_8_gram32
private theorem box30251_8_gram30_checked : box30251_8_gram30.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram24_right = true :=
  Tree.checkToFrom_split_eq box30251_8_gram30_run box30251_8_gram30_left_eq box30251_8_gram30_right_eq box30251_8_gram31_checked box30251_8_gram32_checked

def box30251_8_gram24 : Tree 12 := .split 0 0x0 3 10 (-160892363325204) box30251_8_gram25 box30251_8_gram30
private theorem box30251_8_gram24_checked : box30251_8_gram24.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box30251_8_gram24_run box30251_8_gram24_left_eq box30251_8_gram24_right_eq box30251_8_gram25_checked box30251_8_gram30_checked

def box30251_8_gram12 : Tree 12 := .split 0 0x0 3 5 (-68451477373796) box30251_8_gram13 box30251_8_gram24
private theorem box30251_8_gram12_checked : box30251_8_gram12.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram11_left = true :=
  Tree.checkToFrom_split_eq box30251_8_gram12_run box30251_8_gram12_left_eq box30251_8_gram12_right_eq box30251_8_gram13_checked box30251_8_gram24_checked

private def box30251_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram11_right.bind (run row30251Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30251_8_gram37_run0 : Option (Grid 12) := box30251_8_gram37_run0Rows.map Grid.ofRows
private theorem box30251_8_gram37_run0_eq : (box30251_8_gram11_right.bind (run row30251Orientation.signs 1 0x6052)) = box30251_8_gram37_run0 := by decide +kernel

private theorem box30251_8_gram37_run : box30251_8_gram11_right.bind (run row30251Orientation.signs 1 0x6052) = box30251_8_gram37_run0 :=
  box30251_8_gram37_run0_eq

private def box30251_8_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram37_run0 0 0 3 5 (-68451477373796) false).map Grid.toRows)
private def box30251_8_gram37_left : Option (Grid 12) := box30251_8_gram37_leftRows.map Grid.ofRows
private theorem box30251_8_gram37_left_eq : splitChild? row30251Orientation.signs box30251_8_gram37_run0 0 0 3 5 (-68451477373796) false = box30251_8_gram37_left := by decide +kernel

private def box30251_8_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram37_run0 0 0 3 5 (-68451477373796) true).map Grid.toRows)
private def box30251_8_gram37_right : Option (Grid 12) := box30251_8_gram37_rightRows.map Grid.ofRows
private theorem box30251_8_gram37_right_eq : splitChild? row30251Orientation.signs box30251_8_gram37_run0 0 0 3 5 (-68451477373796) true = box30251_8_gram37_right := by decide +kernel

private def box30251_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram37_left.bind (run row30251Orientation.signs 4 0x53a7753053a77530))).map Grid.toRows)
private def box30251_8_gram38_run0 : Option (Grid 12) := box30251_8_gram38_run0Rows.map Grid.ofRows
private theorem box30251_8_gram38_run0_eq : (box30251_8_gram37_left.bind (run row30251Orientation.signs 4 0x53a7753053a77530)) = box30251_8_gram38_run0 := by decide +kernel

private theorem box30251_8_gram38_run : box30251_8_gram37_left.bind (run row30251Orientation.signs 4 0x53a7753053a77530) = box30251_8_gram38_run0 :=
  box30251_8_gram38_run0_eq

def box30251_8_gram38 : Tree 12 := .close 4 0x53a7753053a77530
private theorem box30251_8_gram38_checked : box30251_8_gram38.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram37_left = true :=
  Tree.checkToFrom_close_eq box30251_8_gram38_run (by decide +kernel)

private def box30251_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram37_right.bind (run row30251Orientation.signs 3 0x875380536053))).map Grid.toRows)
private def box30251_8_gram39_run0 : Option (Grid 12) := box30251_8_gram39_run0Rows.map Grid.ofRows
private theorem box30251_8_gram39_run0_eq : (box30251_8_gram37_right.bind (run row30251Orientation.signs 3 0x875380536053)) = box30251_8_gram39_run0 := by decide +kernel

private theorem box30251_8_gram39_run : box30251_8_gram37_right.bind (run row30251Orientation.signs 3 0x875380536053) = box30251_8_gram39_run0 :=
  box30251_8_gram39_run0_eq

private def box30251_8_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram39_run0 0 0 3 10 (-160892363325204) false).map Grid.toRows)
private def box30251_8_gram39_left : Option (Grid 12) := box30251_8_gram39_leftRows.map Grid.ofRows
private theorem box30251_8_gram39_left_eq : splitChild? row30251Orientation.signs box30251_8_gram39_run0 0 0 3 10 (-160892363325204) false = box30251_8_gram39_left := by decide +kernel

private def box30251_8_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram39_run0 0 0 3 10 (-160892363325204) true).map Grid.toRows)
private def box30251_8_gram39_right : Option (Grid 12) := box30251_8_gram39_rightRows.map Grid.ofRows
private theorem box30251_8_gram39_right_eq : splitChild? row30251Orientation.signs box30251_8_gram39_run0 0 0 3 10 (-160892363325204) true = box30251_8_gram39_right := by decide +kernel

private def box30251_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram39_left.bind (run row30251Orientation.signs 11 0x713061538053318053a7758371837083807387a3a853))).map Grid.toRows)
private def box30251_8_gram40_run0 : Option (Grid 12) := box30251_8_gram40_run0Rows.map Grid.ofRows
private theorem box30251_8_gram40_run0_eq : (box30251_8_gram39_left.bind (run row30251Orientation.signs 11 0x713061538053318053a7758371837083807387a3a853)) = box30251_8_gram40_run0 := by decide +kernel

private theorem box30251_8_gram40_run : box30251_8_gram39_left.bind (run row30251Orientation.signs 11 0x713061538053318053a7758371837083807387a3a853) = box30251_8_gram40_run0 :=
  box30251_8_gram40_run0_eq

private def box30251_8_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram40_run0 0 0 0 5 (149101947555192) false).map Grid.toRows)
private def box30251_8_gram40_left : Option (Grid 12) := box30251_8_gram40_leftRows.map Grid.ofRows
private theorem box30251_8_gram40_left_eq : splitChild? row30251Orientation.signs box30251_8_gram40_run0 0 0 0 5 (149101947555192) false = box30251_8_gram40_left := by decide +kernel

private def box30251_8_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram40_run0 0 0 0 5 (149101947555192) true).map Grid.toRows)
private def box30251_8_gram40_right : Option (Grid 12) := box30251_8_gram40_rightRows.map Grid.ofRows
private theorem box30251_8_gram40_right_eq : splitChild? row30251Orientation.signs box30251_8_gram40_run0 0 0 0 5 (149101947555192) true = box30251_8_gram40_right := by decide +kernel

private def box30251_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram40_left.bind (run row30251Orientation.signs 3 0x768161202150))).map Grid.toRows)
private def box30251_8_gram41_run0 : Option (Grid 12) := box30251_8_gram41_run0Rows.map Grid.ofRows
private theorem box30251_8_gram41_run0_eq : (box30251_8_gram40_left.bind (run row30251Orientation.signs 3 0x768161202150)) = box30251_8_gram41_run0 := by decide +kernel

private theorem box30251_8_gram41_run : box30251_8_gram40_left.bind (run row30251Orientation.signs 3 0x768161202150) = box30251_8_gram41_run0 :=
  box30251_8_gram41_run0_eq

private def box30251_8_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram41_run0 0 0 3 10 (-184002584813056) false).map Grid.toRows)
private def box30251_8_gram41_left : Option (Grid 12) := box30251_8_gram41_leftRows.map Grid.ofRows
private theorem box30251_8_gram41_left_eq : splitChild? row30251Orientation.signs box30251_8_gram41_run0 0 0 3 10 (-184002584813056) false = box30251_8_gram41_left := by decide +kernel

private def box30251_8_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram41_run0 0 0 3 10 (-184002584813056) true).map Grid.toRows)
private def box30251_8_gram41_right : Option (Grid 12) := box30251_8_gram41_rightRows.map Grid.ofRows
private theorem box30251_8_gram41_right_eq : splitChild? row30251Orientation.signs box30251_8_gram41_run0 0 0 3 10 (-184002584813056) true = box30251_8_gram41_right := by decide +kernel

private def box30251_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram41_left.bind (run row30251Orientation.signs 17 0x80a3807370637653805360a2a0627681a051652075a853a76087a18487a3a673a853))).map Grid.toRows)
private def box30251_8_gram42_run0 : Option (Grid 12) := box30251_8_gram42_run0Rows.map Grid.ofRows
private theorem box30251_8_gram42_run0_eq : (box30251_8_gram41_left.bind (run row30251Orientation.signs 17 0x80a3807370637653805360a2a0627681a051652075a853a76087a18487a3a673a853)) = box30251_8_gram42_run0 := by decide +kernel

private theorem box30251_8_gram42_run : box30251_8_gram41_left.bind (run row30251Orientation.signs 17 0x80a3807370637653805360a2a0627681a051652075a853a76087a18487a3a673a853) = box30251_8_gram42_run0 :=
  box30251_8_gram42_run0_eq

def box30251_8_gram42 : Tree 12 := .close 17 0x80a3807370637653805360a2a0627681a051652075a853a76087a18487a3a673a853
private theorem box30251_8_gram42_checked : box30251_8_gram42.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram41_left = true :=
  Tree.checkToFrom_close_eq box30251_8_gram42_run (by decide +kernel)

private def box30251_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram41_right.bind (run row30251Orientation.signs 15 0x80a380737063765360a2a062768165206120608771a587a375a3a083a673))).map Grid.toRows)
private def box30251_8_gram43_run0 : Option (Grid 12) := box30251_8_gram43_run0Rows.map Grid.ofRows
private theorem box30251_8_gram43_run0_eq : (box30251_8_gram41_right.bind (run row30251Orientation.signs 15 0x80a380737063765360a2a062768165206120608771a587a375a3a083a673)) = box30251_8_gram43_run0 := by decide +kernel

private theorem box30251_8_gram43_run : box30251_8_gram41_right.bind (run row30251Orientation.signs 15 0x80a380737063765360a2a062768165206120608771a587a375a3a083a673) = box30251_8_gram43_run0 :=
  box30251_8_gram43_run0_eq

def box30251_8_gram43 : Tree 12 := .close 15 0x80a380737063765360a2a062768165206120608771a587a375a3a083a673
private theorem box30251_8_gram43_checked : box30251_8_gram43.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram41_right = true :=
  Tree.checkToFrom_close_eq box30251_8_gram43_run (by decide +kernel)

def box30251_8_gram41 : Tree 12 := .split 3 0x768161202150 3 10 (-184002584813056) box30251_8_gram42 box30251_8_gram43
private theorem box30251_8_gram41_checked : box30251_8_gram41.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram40_left = true :=
  Tree.checkToFrom_split_eq box30251_8_gram41_run box30251_8_gram41_left_eq box30251_8_gram41_right_eq box30251_8_gram42_checked box30251_8_gram43_checked

private def box30251_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram40_right.bind (run row30251Orientation.signs 1 0x8150))).map Grid.toRows)
private def box30251_8_gram44_run0 : Option (Grid 12) := box30251_8_gram44_run0Rows.map Grid.ofRows
private theorem box30251_8_gram44_run0_eq : (box30251_8_gram40_right.bind (run row30251Orientation.signs 1 0x8150)) = box30251_8_gram44_run0 := by decide +kernel

private theorem box30251_8_gram44_run : box30251_8_gram40_right.bind (run row30251Orientation.signs 1 0x8150) = box30251_8_gram44_run0 :=
  box30251_8_gram44_run0_eq

def box30251_8_gram44 : Tree 12 := .close 1 0x8150
private theorem box30251_8_gram44_checked : box30251_8_gram44.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram40_right = true :=
  Tree.checkToFrom_close_eq box30251_8_gram44_run (by decide +kernel)

def box30251_8_gram40 : Tree 12 := .split 11 0x713061538053318053a7758371837083807387a3a853 0 5 (149101947555192) box30251_8_gram41 box30251_8_gram44
private theorem box30251_8_gram40_checked : box30251_8_gram40.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram39_left = true :=
  Tree.checkToFrom_split_eq box30251_8_gram40_run box30251_8_gram40_left_eq box30251_8_gram40_right_eq box30251_8_gram41_checked box30251_8_gram44_checked

private def box30251_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram39_right.bind (run row30251Orientation.signs 32 0xa620a08680a5a083a673806350636053a0626052a0517680a1866185a67365738063506360a27680612021858265a083a063806360536052a6736573768087a375a3a853))).map Grid.toRows)
private def box30251_8_gram45_run0 : Option (Grid 12) := box30251_8_gram45_run0Rows.map Grid.ofRows
private theorem box30251_8_gram45_run0_eq : (box30251_8_gram39_right.bind (run row30251Orientation.signs 32 0xa620a08680a5a083a673806350636053a0626052a0517680a1866185a67365738063506360a27680612021858265a083a063806360536052a6736573768087a375a3a853)) = box30251_8_gram45_run0 := by decide +kernel

private def box30251_8_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram45_run0.bind (run row30251Orientation.signs 2 0xa620a086))).map Grid.toRows)
private def box30251_8_gram45_run32 : Option (Grid 12) := box30251_8_gram45_run32Rows.map Grid.ofRows
private theorem box30251_8_gram45_run32_eq : (box30251_8_gram45_run0.bind (run row30251Orientation.signs 2 0xa620a086)) = box30251_8_gram45_run32 := by decide +kernel

private theorem box30251_8_gram45_run : box30251_8_gram39_right.bind (run row30251Orientation.signs 34 0xa620a08680a5a083a673806350636053a0626052a0517680a1866185a67365738063506360a27680612021858265a083a063806360536052a6736573768087a375a3a853) = box30251_8_gram45_run32 :=
  run_from_eq row30251Orientation.signs 32 2 0xa620a08680a5a083a673806350636053a0626052a0517680a1866185a67365738063506360a27680612021858265a083a063806360536052a6736573768087a375a3a853 box30251_8_gram45_run0_eq (box30251_8_gram45_run32_eq)

def box30251_8_gram45 : Tree 12 := .close 34 0xa620a08680a5a083a673806350636053a0626052a0517680a1866185a67365738063506360a27680612021858265a083a063806360536052a6736573768087a375a3a853
private theorem box30251_8_gram45_checked : box30251_8_gram45.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram39_right = true :=
  Tree.checkToFrom_close_eq box30251_8_gram45_run (by decide +kernel)

def box30251_8_gram39 : Tree 12 := .split 3 0x875380536053 3 10 (-160892363325204) box30251_8_gram40 box30251_8_gram45
private theorem box30251_8_gram39_checked : box30251_8_gram39.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram37_right = true :=
  Tree.checkToFrom_split_eq box30251_8_gram39_run box30251_8_gram39_left_eq box30251_8_gram39_right_eq box30251_8_gram40_checked box30251_8_gram45_checked

def box30251_8_gram37 : Tree 12 := .split 1 0x6052 3 5 (-68451477373796) box30251_8_gram38 box30251_8_gram39
private theorem box30251_8_gram37_checked : box30251_8_gram37.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram11_right = true :=
  Tree.checkToFrom_split_eq box30251_8_gram37_run box30251_8_gram37_left_eq box30251_8_gram37_right_eq box30251_8_gram38_checked box30251_8_gram39_checked

def box30251_8_gram11 : Tree 12 := .split 0 0x0 0 5 (113305408813951) box30251_8_gram12 box30251_8_gram37
private theorem box30251_8_gram11_checked : box30251_8_gram11.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram10_left = true :=
  Tree.checkToFrom_split_eq box30251_8_gram11_run box30251_8_gram11_left_eq box30251_8_gram11_right_eq box30251_8_gram12_checked box30251_8_gram37_checked

private def box30251_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram10_right.bind (run row30251Orientation.signs 2 0xa673a073))).map Grid.toRows)
private def box30251_8_gram46_run0 : Option (Grid 12) := box30251_8_gram46_run0Rows.map Grid.ofRows
private theorem box30251_8_gram46_run0_eq : (box30251_8_gram10_right.bind (run row30251Orientation.signs 2 0xa673a073)) = box30251_8_gram46_run0 := by decide +kernel

private theorem box30251_8_gram46_run : box30251_8_gram10_right.bind (run row30251Orientation.signs 2 0xa673a073) = box30251_8_gram46_run0 :=
  box30251_8_gram46_run0_eq

private def box30251_8_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram46_run0 0 0 0 5 (113305408813951) false).map Grid.toRows)
private def box30251_8_gram46_left : Option (Grid 12) := box30251_8_gram46_leftRows.map Grid.ofRows
private theorem box30251_8_gram46_left_eq : splitChild? row30251Orientation.signs box30251_8_gram46_run0 0 0 0 5 (113305408813951) false = box30251_8_gram46_left := by decide +kernel

private def box30251_8_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram46_run0 0 0 0 5 (113305408813951) true).map Grid.toRows)
private def box30251_8_gram46_right : Option (Grid 12) := box30251_8_gram46_rightRows.map Grid.ofRows
private theorem box30251_8_gram46_right_eq : splitChild? row30251Orientation.signs box30251_8_gram46_run0 0 0 0 5 (113305408813951) true = box30251_8_gram46_right := by decide +kernel

private def box30251_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram46_left.bind (run row30251Orientation.signs 2 0xa0522150))).map Grid.toRows)
private def box30251_8_gram47_run0 : Option (Grid 12) := box30251_8_gram47_run0Rows.map Grid.ofRows
private theorem box30251_8_gram47_run0_eq : (box30251_8_gram46_left.bind (run row30251Orientation.signs 2 0xa0522150)) = box30251_8_gram47_run0 := by decide +kernel

private theorem box30251_8_gram47_run : box30251_8_gram46_left.bind (run row30251Orientation.signs 2 0xa0522150) = box30251_8_gram47_run0 :=
  box30251_8_gram47_run0_eq

private def box30251_8_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram47_run0 0 0 3 5 (-68451477373796) false).map Grid.toRows)
private def box30251_8_gram47_left : Option (Grid 12) := box30251_8_gram47_leftRows.map Grid.ofRows
private theorem box30251_8_gram47_left_eq : splitChild? row30251Orientation.signs box30251_8_gram47_run0 0 0 3 5 (-68451477373796) false = box30251_8_gram47_left := by decide +kernel

private def box30251_8_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram47_run0 0 0 3 5 (-68451477373796) true).map Grid.toRows)
private def box30251_8_gram47_right : Option (Grid 12) := box30251_8_gram47_rightRows.map Grid.ofRows
private theorem box30251_8_gram47_right_eq : splitChild? row30251Orientation.signs box30251_8_gram47_run0 0 0 3 5 (-68451477373796) true = box30251_8_gram47_right := by decide +kernel

private theorem box30251_8_gram48_run : box30251_8_gram47_left.bind (run row30251Orientation.signs 0 0x0) = box30251_8_gram47_left :=
  run_from_zero row30251Orientation.signs 0 box30251_8_gram47_left

private def box30251_8_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram47_left 0 0 3 10 (-68451477373796) false).map Grid.toRows)
private def box30251_8_gram48_left : Option (Grid 12) := box30251_8_gram48_leftRows.map Grid.ofRows
private theorem box30251_8_gram48_left_eq : splitChild? row30251Orientation.signs box30251_8_gram47_left 0 0 3 10 (-68451477373796) false = box30251_8_gram48_left := by decide +kernel

private def box30251_8_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram47_left 0 0 3 10 (-68451477373796) true).map Grid.toRows)
private def box30251_8_gram48_right : Option (Grid 12) := box30251_8_gram48_rightRows.map Grid.ofRows
private theorem box30251_8_gram48_right_eq : splitChild? row30251Orientation.signs box30251_8_gram47_left 0 0 3 10 (-68451477373796) true = box30251_8_gram48_right := by decide +kernel

private def box30251_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram48_left.bind (run row30251Orientation.signs 4 0x82a575a3a673a853))).map Grid.toRows)
private def box30251_8_gram49_run0 : Option (Grid 12) := box30251_8_gram49_run0Rows.map Grid.ofRows
private theorem box30251_8_gram49_run0_eq : (box30251_8_gram48_left.bind (run row30251Orientation.signs 4 0x82a575a3a673a853)) = box30251_8_gram49_run0 := by decide +kernel

private theorem box30251_8_gram49_run : box30251_8_gram48_left.bind (run row30251Orientation.signs 4 0x82a575a3a673a853) = box30251_8_gram49_run0 :=
  box30251_8_gram49_run0_eq

private def box30251_8_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram49_run0 0 0 0 5 (67768221606021) false).map Grid.toRows)
private def box30251_8_gram49_left : Option (Grid 12) := box30251_8_gram49_leftRows.map Grid.ofRows
private theorem box30251_8_gram49_left_eq : splitChild? row30251Orientation.signs box30251_8_gram49_run0 0 0 0 5 (67768221606021) false = box30251_8_gram49_left := by decide +kernel

private def box30251_8_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram49_run0 0 0 0 5 (67768221606021) true).map Grid.toRows)
private def box30251_8_gram49_right : Option (Grid 12) := box30251_8_gram49_rightRows.map Grid.ofRows
private theorem box30251_8_gram49_right_eq : splitChild? row30251Orientation.signs box30251_8_gram49_run0 0 0 0 5 (67768221606021) true = box30251_8_gram49_right := by decide +kernel

private def box30251_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram49_left.bind (run row30251Orientation.signs 15 0xa0757583a083a8738073875387a075a0873080a3a053a052802150212150))).map Grid.toRows)
private def box30251_8_gram50_run0 : Option (Grid 12) := box30251_8_gram50_run0Rows.map Grid.ofRows
private theorem box30251_8_gram50_run0_eq : (box30251_8_gram49_left.bind (run row30251Orientation.signs 15 0xa0757583a083a8738073875387a075a0873080a3a053a052802150212150)) = box30251_8_gram50_run0 := by decide +kernel

private theorem box30251_8_gram50_run : box30251_8_gram49_left.bind (run row30251Orientation.signs 15 0xa0757583a083a8738073875387a075a0873080a3a053a052802150212150) = box30251_8_gram50_run0 :=
  box30251_8_gram50_run0_eq

def box30251_8_gram50 : Tree 12 := .close 15 0xa0757583a083a8738073875387a075a0873080a3a053a052802150212150
private theorem box30251_8_gram50_checked : box30251_8_gram50.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram49_left = true :=
  Tree.checkToFrom_close_eq box30251_8_gram50_run (by decide +kernel)

private def box30251_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram49_right.bind (run row30251Orientation.signs 6 0x80a5a051a186612060532150))).map Grid.toRows)
private def box30251_8_gram51_run0 : Option (Grid 12) := box30251_8_gram51_run0Rows.map Grid.ofRows
private theorem box30251_8_gram51_run0_eq : (box30251_8_gram49_right.bind (run row30251Orientation.signs 6 0x80a5a051a186612060532150)) = box30251_8_gram51_run0 := by decide +kernel

private theorem box30251_8_gram51_run : box30251_8_gram49_right.bind (run row30251Orientation.signs 6 0x80a5a051a186612060532150) = box30251_8_gram51_run0 :=
  box30251_8_gram51_run0_eq

private def box30251_8_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram51_run0 0 0 3 5 (-91561698861648) false).map Grid.toRows)
private def box30251_8_gram51_left : Option (Grid 12) := box30251_8_gram51_leftRows.map Grid.ofRows
private theorem box30251_8_gram51_left_eq : splitChild? row30251Orientation.signs box30251_8_gram51_run0 0 0 3 5 (-91561698861648) false = box30251_8_gram51_left := by decide +kernel

private def box30251_8_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram51_run0 0 0 3 5 (-91561698861648) true).map Grid.toRows)
private def box30251_8_gram51_right : Option (Grid 12) := box30251_8_gram51_rightRows.map Grid.ofRows
private theorem box30251_8_gram51_right_eq : splitChild? row30251Orientation.signs box30251_8_gram51_run0 0 0 3 5 (-91561698861648) true = box30251_8_gram51_right := by decide +kernel

private def box30251_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram51_left.bind (run row30251Orientation.signs 8 0x87a0a870873080a3a0838073a8538753))).map Grid.toRows)
private def box30251_8_gram52_run0 : Option (Grid 12) := box30251_8_gram52_run0Rows.map Grid.ofRows
private theorem box30251_8_gram52_run0_eq : (box30251_8_gram51_left.bind (run row30251Orientation.signs 8 0x87a0a870873080a3a0838073a8538753)) = box30251_8_gram52_run0 := by decide +kernel

private theorem box30251_8_gram52_run : box30251_8_gram51_left.bind (run row30251Orientation.signs 8 0x87a0a870873080a3a0838073a8538753) = box30251_8_gram52_run0 :=
  box30251_8_gram52_run0_eq

def box30251_8_gram52 : Tree 12 := .close 8 0x87a0a870873080a3a0838073a8538753
private theorem box30251_8_gram52_checked : box30251_8_gram52.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram51_left = true :=
  Tree.checkToFrom_close_eq box30251_8_gram52_run (by decide +kernel)

private def box30251_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram51_right.bind (run row30251Orientation.signs 15 0x80a780a38753a05175a0a8708730a120a08787a380a3a0838073a8538753))).map Grid.toRows)
private def box30251_8_gram53_run0 : Option (Grid 12) := box30251_8_gram53_run0Rows.map Grid.ofRows
private theorem box30251_8_gram53_run0_eq : (box30251_8_gram51_right.bind (run row30251Orientation.signs 15 0x80a780a38753a05175a0a8708730a120a08787a380a3a0838073a8538753)) = box30251_8_gram53_run0 := by decide +kernel

private theorem box30251_8_gram53_run : box30251_8_gram51_right.bind (run row30251Orientation.signs 15 0x80a780a38753a05175a0a8708730a120a08787a380a3a0838073a8538753) = box30251_8_gram53_run0 :=
  box30251_8_gram53_run0_eq

def box30251_8_gram53 : Tree 12 := .close 15 0x80a780a38753a05175a0a8708730a120a08787a380a3a0838073a8538753
private theorem box30251_8_gram53_checked : box30251_8_gram53.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram51_right = true :=
  Tree.checkToFrom_close_eq box30251_8_gram53_run (by decide +kernel)

def box30251_8_gram51 : Tree 12 := .split 6 0x80a5a051a186612060532150 3 5 (-91561698861648) box30251_8_gram52 box30251_8_gram53
private theorem box30251_8_gram51_checked : box30251_8_gram51.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram49_right = true :=
  Tree.checkToFrom_split_eq box30251_8_gram51_run box30251_8_gram51_left_eq box30251_8_gram51_right_eq box30251_8_gram52_checked box30251_8_gram53_checked

def box30251_8_gram49 : Tree 12 := .split 4 0x82a575a3a673a853 0 5 (67768221606021) box30251_8_gram50 box30251_8_gram51
private theorem box30251_8_gram49_checked : box30251_8_gram49.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram48_left = true :=
  Tree.checkToFrom_split_eq box30251_8_gram49_run box30251_8_gram49_left_eq box30251_8_gram49_right_eq box30251_8_gram50_checked box30251_8_gram51_checked

private def box30251_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram48_right.bind (run row30251Orientation.signs 32 0x70a550a1a051a12050a750a2a051a06350a2a620a2858265a063a6526531613031a53180a1868031613031a53180a186a852a6526130612031a5826580a265826032a12082a532a5a28575a3a073a853a653))).map Grid.toRows)
private def box30251_8_gram54_run0 : Option (Grid 12) := box30251_8_gram54_run0Rows.map Grid.ofRows
private theorem box30251_8_gram54_run0_eq : (box30251_8_gram48_right.bind (run row30251Orientation.signs 32 0x70a550a1a051a12050a750a2a051a06350a2a620a2858265a063a6526531613031a53180a1868031613031a53180a186a852a6526130612031a5826580a265826032a12082a532a5a28575a3a073a853a653)) = box30251_8_gram54_run0 := by decide +kernel

private def box30251_8_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram54_run0.bind (run row30251Orientation.signs 9 0x70a550a1a051a12050a750a2a051a06350a2))).map Grid.toRows)
private def box30251_8_gram54_run32 : Option (Grid 12) := box30251_8_gram54_run32Rows.map Grid.ofRows
private theorem box30251_8_gram54_run32_eq : (box30251_8_gram54_run0.bind (run row30251Orientation.signs 9 0x70a550a1a051a12050a750a2a051a06350a2)) = box30251_8_gram54_run32 := by decide +kernel

private theorem box30251_8_gram54_run : box30251_8_gram48_right.bind (run row30251Orientation.signs 41 0x70a550a1a051a12050a750a2a051a06350a2a620a2858265a063a6526531613031a53180a1868031613031a53180a186a852a6526130612031a5826580a265826032a12082a532a5a28575a3a073a853a653) = box30251_8_gram54_run32 :=
  run_from_eq row30251Orientation.signs 32 9 0x70a550a1a051a12050a750a2a051a06350a2a620a2858265a063a6526531613031a53180a1868031613031a53180a186a852a6526130612031a5826580a265826032a12082a532a5a28575a3a073a853a653 box30251_8_gram54_run0_eq (box30251_8_gram54_run32_eq)

def box30251_8_gram54 : Tree 12 := .close 41 0x70a550a1a051a12050a750a2a051a06350a2a620a2858265a063a6526531613031a53180a1868031613031a53180a186a852a6526130612031a5826580a265826032a12082a532a5a28575a3a073a853a653
private theorem box30251_8_gram54_checked : box30251_8_gram54.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram48_right = true :=
  Tree.checkToFrom_close_eq box30251_8_gram54_run (by decide +kernel)

def box30251_8_gram48 : Tree 12 := .split 0 0x0 3 10 (-68451477373796) box30251_8_gram49 box30251_8_gram54
private theorem box30251_8_gram48_checked : box30251_8_gram48.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram47_left = true :=
  Tree.checkToFrom_split_eq box30251_8_gram48_run box30251_8_gram48_left_eq box30251_8_gram48_right_eq box30251_8_gram49_checked box30251_8_gram54_checked

private theorem box30251_8_gram55_run : box30251_8_gram47_right.bind (run row30251Orientation.signs 0 0x0) = box30251_8_gram47_right :=
  run_from_zero row30251Orientation.signs 0 box30251_8_gram47_right

private def box30251_8_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram47_right 0 0 3 10 (-68451477373796) false).map Grid.toRows)
private def box30251_8_gram55_left : Option (Grid 12) := box30251_8_gram55_leftRows.map Grid.ofRows
private theorem box30251_8_gram55_left_eq : splitChild? row30251Orientation.signs box30251_8_gram47_right 0 0 3 10 (-68451477373796) false = box30251_8_gram55_left := by decide +kernel

private def box30251_8_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram47_right 0 0 3 10 (-68451477373796) true).map Grid.toRows)
private def box30251_8_gram55_right : Option (Grid 12) := box30251_8_gram55_rightRows.map Grid.ofRows
private theorem box30251_8_gram55_right_eq : splitChild? row30251Orientation.signs box30251_8_gram47_right 0 0 3 10 (-68451477373796) true = box30251_8_gram55_right := by decide +kernel

private def box30251_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram55_left.bind (run row30251Orientation.signs 1 0xa853))).map Grid.toRows)
private def box30251_8_gram56_run0 : Option (Grid 12) := box30251_8_gram56_run0Rows.map Grid.ofRows
private theorem box30251_8_gram56_run0_eq : (box30251_8_gram55_left.bind (run row30251Orientation.signs 1 0xa853)) = box30251_8_gram56_run0 := by decide +kernel

private theorem box30251_8_gram56_run : box30251_8_gram55_left.bind (run row30251Orientation.signs 1 0xa853) = box30251_8_gram56_run0 :=
  box30251_8_gram56_run0_eq

private def box30251_8_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram56_run0 0 0 0 5 (67768221606021) false).map Grid.toRows)
private def box30251_8_gram56_left : Option (Grid 12) := box30251_8_gram56_leftRows.map Grid.ofRows
private theorem box30251_8_gram56_left_eq : splitChild? row30251Orientation.signs box30251_8_gram56_run0 0 0 0 5 (67768221606021) false = box30251_8_gram56_left := by decide +kernel

private def box30251_8_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram56_run0 0 0 0 5 (67768221606021) true).map Grid.toRows)
private def box30251_8_gram56_right : Option (Grid 12) := box30251_8_gram56_rightRows.map Grid.ofRows
private theorem box30251_8_gram56_right_eq : splitChild? row30251Orientation.signs box30251_8_gram56_run0 0 0 0 5 (67768221606021) true = box30251_8_gram56_right := by decide +kernel

private def box30251_8_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram56_left.bind (run row30251Orientation.signs 13 0x653065206032502132a021503210a083a0538053a05250212150))).map Grid.toRows)
private def box30251_8_gram57_run0 : Option (Grid 12) := box30251_8_gram57_run0Rows.map Grid.ofRows
private theorem box30251_8_gram57_run0_eq : (box30251_8_gram56_left.bind (run row30251Orientation.signs 13 0x653065206032502132a021503210a083a0538053a05250212150)) = box30251_8_gram57_run0 := by decide +kernel

private theorem box30251_8_gram57_run : box30251_8_gram56_left.bind (run row30251Orientation.signs 13 0x653065206032502132a021503210a083a0538053a05250212150) = box30251_8_gram57_run0 :=
  box30251_8_gram57_run0_eq

def box30251_8_gram57 : Tree 12 := .close 13 0x653065206032502132a021503210a083a0538053a05250212150
private theorem box30251_8_gram57_checked : box30251_8_gram57.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram56_left = true :=
  Tree.checkToFrom_close_eq box30251_8_gram57_run (by decide +kernel)

private def box30251_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram56_right.bind (run row30251Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30251_8_gram58_run0 : Option (Grid 12) := box30251_8_gram58_run0Rows.map Grid.ofRows
private theorem box30251_8_gram58_run0_eq : (box30251_8_gram56_right.bind (run row30251Orientation.signs 1 0x2150)) = box30251_8_gram58_run0 := by decide +kernel

private theorem box30251_8_gram58_run : box30251_8_gram56_right.bind (run row30251Orientation.signs 1 0x2150) = box30251_8_gram58_run0 :=
  box30251_8_gram58_run0_eq

private def box30251_8_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram58_run0 0 0 3 5 (-45341255885944) false).map Grid.toRows)
private def box30251_8_gram58_left : Option (Grid 12) := box30251_8_gram58_leftRows.map Grid.ofRows
private theorem box30251_8_gram58_left_eq : splitChild? row30251Orientation.signs box30251_8_gram58_run0 0 0 3 5 (-45341255885944) false = box30251_8_gram58_left := by decide +kernel

private def box30251_8_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram58_run0 0 0 3 5 (-45341255885944) true).map Grid.toRows)
private def box30251_8_gram58_right : Option (Grid 12) := box30251_8_gram58_rightRows.map Grid.ofRows
private theorem box30251_8_gram58_right_eq : splitChild? row30251Orientation.signs box30251_8_gram58_run0 0 0 3 5 (-45341255885944) true = box30251_8_gram58_right := by decide +kernel

private def box30251_8_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram58_left.bind (run row30251Orientation.signs 15 0xa0626052a6736573a652765065206032321031a5a12075a3a083a8538053))).map Grid.toRows)
private def box30251_8_gram59_run0 : Option (Grid 12) := box30251_8_gram59_run0Rows.map Grid.ofRows
private theorem box30251_8_gram59_run0_eq : (box30251_8_gram58_left.bind (run row30251Orientation.signs 15 0xa0626052a6736573a652765065206032321031a5a12075a3a083a8538053)) = box30251_8_gram59_run0 := by decide +kernel

private theorem box30251_8_gram59_run : box30251_8_gram58_left.bind (run row30251Orientation.signs 15 0xa0626052a6736573a652765065206032321031a5a12075a3a083a8538053) = box30251_8_gram59_run0 :=
  box30251_8_gram59_run0_eq

def box30251_8_gram59 : Tree 12 := .close 15 0xa0626052a6736573a652765065206032321031a5a12075a3a083a8538053
private theorem box30251_8_gram59_checked : box30251_8_gram59.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram58_left = true :=
  Tree.checkToFrom_close_eq box30251_8_gram59_run (by decide +kernel)

private def box30251_8_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram58_right.bind (run row30251Orientation.signs 21 0x62a0a670a2607650a6306520a062506260526032321031a5a6736573a12076b875a3a083a85387538053))).map Grid.toRows)
private def box30251_8_gram60_run0 : Option (Grid 12) := box30251_8_gram60_run0Rows.map Grid.ofRows
private theorem box30251_8_gram60_run0_eq : (box30251_8_gram58_right.bind (run row30251Orientation.signs 21 0x62a0a670a2607650a6306520a062506260526032321031a5a6736573a12076b875a3a083a85387538053)) = box30251_8_gram60_run0 := by decide +kernel

private theorem box30251_8_gram60_run : box30251_8_gram58_right.bind (run row30251Orientation.signs 21 0x62a0a670a2607650a6306520a062506260526032321031a5a6736573a12076b875a3a083a85387538053) = box30251_8_gram60_run0 :=
  box30251_8_gram60_run0_eq

def box30251_8_gram60 : Tree 12 := .close 21 0x62a0a670a2607650a6306520a062506260526032321031a5a6736573a12076b875a3a083a85387538053
private theorem box30251_8_gram60_checked : box30251_8_gram60.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram58_right = true :=
  Tree.checkToFrom_close_eq box30251_8_gram60_run (by decide +kernel)

def box30251_8_gram58 : Tree 12 := .split 1 0x2150 3 5 (-45341255885944) box30251_8_gram59 box30251_8_gram60
private theorem box30251_8_gram58_checked : box30251_8_gram58.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram56_right = true :=
  Tree.checkToFrom_split_eq box30251_8_gram58_run box30251_8_gram58_left_eq box30251_8_gram58_right_eq box30251_8_gram59_checked box30251_8_gram60_checked

def box30251_8_gram56 : Tree 12 := .split 1 0xa853 0 5 (67768221606021) box30251_8_gram57 box30251_8_gram58
private theorem box30251_8_gram56_checked : box30251_8_gram56.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram55_left = true :=
  Tree.checkToFrom_split_eq box30251_8_gram56_run box30251_8_gram56_left_eq box30251_8_gram56_right_eq box30251_8_gram57_checked box30251_8_gram58_checked

private def box30251_8_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram55_right.bind (run row30251Orientation.signs 6 0x63206032321031a5a120a073))).map Grid.toRows)
private def box30251_8_gram61_run0 : Option (Grid 12) := box30251_8_gram61_run0Rows.map Grid.ofRows
private theorem box30251_8_gram61_run0_eq : (box30251_8_gram55_right.bind (run row30251Orientation.signs 6 0x63206032321031a5a120a073)) = box30251_8_gram61_run0 := by decide +kernel

private theorem box30251_8_gram61_run : box30251_8_gram55_right.bind (run row30251Orientation.signs 6 0x63206032321031a5a120a073) = box30251_8_gram61_run0 :=
  box30251_8_gram61_run0_eq

def box30251_8_gram61 : Tree 12 := .close 6 0x63206032321031a5a120a073
private theorem box30251_8_gram61_checked : box30251_8_gram61.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram55_right = true :=
  Tree.checkToFrom_close_eq box30251_8_gram61_run (by decide +kernel)

def box30251_8_gram55 : Tree 12 := .split 0 0x0 3 10 (-68451477373796) box30251_8_gram56 box30251_8_gram61
private theorem box30251_8_gram55_checked : box30251_8_gram55.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram47_right = true :=
  Tree.checkToFrom_split_eq box30251_8_gram55_run box30251_8_gram55_left_eq box30251_8_gram55_right_eq box30251_8_gram56_checked box30251_8_gram61_checked

def box30251_8_gram47 : Tree 12 := .split 2 0xa0522150 3 5 (-68451477373796) box30251_8_gram48 box30251_8_gram55
private theorem box30251_8_gram47_checked : box30251_8_gram47.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram46_left = true :=
  Tree.checkToFrom_split_eq box30251_8_gram47_run box30251_8_gram47_left_eq box30251_8_gram47_right_eq box30251_8_gram48_checked box30251_8_gram55_checked

private def box30251_8_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram46_right.bind (run row30251Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30251_8_gram62_run0 : Option (Grid 12) := box30251_8_gram62_run0Rows.map Grid.ofRows
private theorem box30251_8_gram62_run0_eq : (box30251_8_gram46_right.bind (run row30251Orientation.signs 1 0x6052)) = box30251_8_gram62_run0 := by decide +kernel

private theorem box30251_8_gram62_run : box30251_8_gram46_right.bind (run row30251Orientation.signs 1 0x6052) = box30251_8_gram62_run0 :=
  box30251_8_gram62_run0_eq

private def box30251_8_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram62_run0 0 0 3 5 (-68451477373796) false).map Grid.toRows)
private def box30251_8_gram62_left : Option (Grid 12) := box30251_8_gram62_leftRows.map Grid.ofRows
private theorem box30251_8_gram62_left_eq : splitChild? row30251Orientation.signs box30251_8_gram62_run0 0 0 3 5 (-68451477373796) false = box30251_8_gram62_left := by decide +kernel

private def box30251_8_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram62_run0 0 0 3 5 (-68451477373796) true).map Grid.toRows)
private def box30251_8_gram62_right : Option (Grid 12) := box30251_8_gram62_rightRows.map Grid.ofRows
private theorem box30251_8_gram62_right_eq : splitChild? row30251Orientation.signs box30251_8_gram62_run0 0 0 3 5 (-68451477373796) true = box30251_8_gram62_right := by decide +kernel

private def box30251_8_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram62_left.bind (run row30251Orientation.signs 17 0xa62080a5a063a051a620a182a0518265a182a65221506520506282a5a853a0536053))).map Grid.toRows)
private def box30251_8_gram63_run0 : Option (Grid 12) := box30251_8_gram63_run0Rows.map Grid.ofRows
private theorem box30251_8_gram63_run0_eq : (box30251_8_gram62_left.bind (run row30251Orientation.signs 17 0xa62080a5a063a051a620a182a0518265a182a65221506520506282a5a853a0536053)) = box30251_8_gram63_run0 := by decide +kernel

private theorem box30251_8_gram63_run : box30251_8_gram62_left.bind (run row30251Orientation.signs 17 0xa62080a5a063a051a620a182a0518265a182a65221506520506282a5a853a0536053) = box30251_8_gram63_run0 :=
  box30251_8_gram63_run0_eq

private def box30251_8_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram63_run0 0 0 3 10 (-68451477373796) false).map Grid.toRows)
private def box30251_8_gram63_left : Option (Grid 12) := box30251_8_gram63_leftRows.map Grid.ofRows
private theorem box30251_8_gram63_left_eq : splitChild? row30251Orientation.signs box30251_8_gram63_run0 0 0 3 10 (-68451477373796) false = box30251_8_gram63_left := by decide +kernel

private def box30251_8_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram63_run0 0 0 3 10 (-68451477373796) true).map Grid.toRows)
private def box30251_8_gram63_right : Option (Grid 12) := box30251_8_gram63_rightRows.map Grid.ofRows
private theorem box30251_8_gram63_right_eq : splitChild? row30251Orientation.signs box30251_8_gram63_run0 0 0 3 10 (-68451477373796) true = box30251_8_gram63_right := by decide +kernel

private def box30251_8_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram63_left.bind (run row30251Orientation.signs 3 0x60a3a6737680))).map Grid.toRows)
private def box30251_8_gram64_run0 : Option (Grid 12) := box30251_8_gram64_run0Rows.map Grid.ofRows
private theorem box30251_8_gram64_run0_eq : (box30251_8_gram63_left.bind (run row30251Orientation.signs 3 0x60a3a6737680)) = box30251_8_gram64_run0 := by decide +kernel

private theorem box30251_8_gram64_run : box30251_8_gram63_left.bind (run row30251Orientation.signs 3 0x60a3a6737680) = box30251_8_gram64_run0 :=
  box30251_8_gram64_run0_eq

def box30251_8_gram64 : Tree 12 := .close 3 0x60a3a6737680
private theorem box30251_8_gram64_checked : box30251_8_gram64.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram63_left = true :=
  Tree.checkToFrom_close_eq box30251_8_gram64_run (by decide +kernel)

private def box30251_8_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram63_right.bind (run row30251Orientation.signs 6 0xa630a36565a3a063a653a630))).map Grid.toRows)
private def box30251_8_gram65_run0 : Option (Grid 12) := box30251_8_gram65_run0Rows.map Grid.ofRows
private theorem box30251_8_gram65_run0_eq : (box30251_8_gram63_right.bind (run row30251Orientation.signs 6 0xa630a36565a3a063a653a630)) = box30251_8_gram65_run0 := by decide +kernel

private theorem box30251_8_gram65_run : box30251_8_gram63_right.bind (run row30251Orientation.signs 6 0xa630a36565a3a063a653a630) = box30251_8_gram65_run0 :=
  box30251_8_gram65_run0_eq

def box30251_8_gram65 : Tree 12 := .close 6 0xa630a36565a3a063a653a630
private theorem box30251_8_gram65_checked : box30251_8_gram65.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram63_right = true :=
  Tree.checkToFrom_close_eq box30251_8_gram65_run (by decide +kernel)

def box30251_8_gram63 : Tree 12 := .split 17 0xa62080a5a063a051a620a182a0518265a182a65221506520506282a5a853a0536053 3 10 (-68451477373796) box30251_8_gram64 box30251_8_gram65
private theorem box30251_8_gram63_checked : box30251_8_gram63.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram62_left = true :=
  Tree.checkToFrom_split_eq box30251_8_gram63_run box30251_8_gram63_left_eq box30251_8_gram63_right_eq box30251_8_gram64_checked box30251_8_gram65_checked

private def box30251_8_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram62_right.bind (run row30251Orientation.signs 3 0x768080536053))).map Grid.toRows)
private def box30251_8_gram66_run0 : Option (Grid 12) := box30251_8_gram66_run0Rows.map Grid.ofRows
private theorem box30251_8_gram66_run0_eq : (box30251_8_gram62_right.bind (run row30251Orientation.signs 3 0x768080536053)) = box30251_8_gram66_run0 := by decide +kernel

private theorem box30251_8_gram66_run : box30251_8_gram62_right.bind (run row30251Orientation.signs 3 0x768080536053) = box30251_8_gram66_run0 :=
  box30251_8_gram66_run0_eq

private def box30251_8_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram66_run0 0 0 3 10 (-68451477373796) false).map Grid.toRows)
private def box30251_8_gram66_left : Option (Grid 12) := box30251_8_gram66_leftRows.map Grid.ofRows
private theorem box30251_8_gram66_left_eq : splitChild? row30251Orientation.signs box30251_8_gram66_run0 0 0 3 10 (-68451477373796) false = box30251_8_gram66_left := by decide +kernel

private def box30251_8_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram66_run0 0 0 3 10 (-68451477373796) true).map Grid.toRows)
private def box30251_8_gram66_right : Option (Grid 12) := box30251_8_gram66_rightRows.map Grid.ofRows
private theorem box30251_8_gram66_right_eq : splitChild? row30251Orientation.signs box30251_8_gram66_run0 0 0 3 10 (-68451477373796) true = box30251_8_gram66_right := by decide +kernel

private def box30251_8_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram66_left.bind (run row30251Orientation.signs 1 0xa673))).map Grid.toRows)
private def box30251_8_gram67_run0 : Option (Grid 12) := box30251_8_gram67_run0Rows.map Grid.ofRows
private theorem box30251_8_gram67_run0_eq : (box30251_8_gram66_left.bind (run row30251Orientation.signs 1 0xa673)) = box30251_8_gram67_run0 := by decide +kernel

private theorem box30251_8_gram67_run : box30251_8_gram66_left.bind (run row30251Orientation.signs 1 0xa673) = box30251_8_gram67_run0 :=
  box30251_8_gram67_run0_eq

private def box30251_8_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram67_run0 0 0 0 5 (158842596021880) false).map Grid.toRows)
private def box30251_8_gram67_left : Option (Grid 12) := box30251_8_gram67_leftRows.map Grid.ofRows
private theorem box30251_8_gram67_left_eq : splitChild? row30251Orientation.signs box30251_8_gram67_run0 0 0 0 5 (158842596021880) false = box30251_8_gram67_left := by decide +kernel

private def box30251_8_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram67_run0 0 0 0 5 (158842596021880) true).map Grid.toRows)
private def box30251_8_gram67_right : Option (Grid 12) := box30251_8_gram67_rightRows.map Grid.ofRows
private theorem box30251_8_gram67_right_eq : splitChild? row30251Orientation.signs box30251_8_gram67_run0 0 0 0 5 (158842596021880) true = box30251_8_gram67_right := by decide +kernel

private def box30251_8_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram67_left.bind (run row30251Orientation.signs 2 0x61202150))).map Grid.toRows)
private def box30251_8_gram68_run0 : Option (Grid 12) := box30251_8_gram68_run0Rows.map Grid.ofRows
private theorem box30251_8_gram68_run0_eq : (box30251_8_gram67_left.bind (run row30251Orientation.signs 2 0x61202150)) = box30251_8_gram68_run0 := by decide +kernel

private theorem box30251_8_gram68_run : box30251_8_gram67_left.bind (run row30251Orientation.signs 2 0x61202150) = box30251_8_gram68_run0 :=
  box30251_8_gram68_run0_eq

private def box30251_8_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram68_run0 0 0 3 5 (-45341255885944) false).map Grid.toRows)
private def box30251_8_gram68_left : Option (Grid 12) := box30251_8_gram68_leftRows.map Grid.ofRows
private theorem box30251_8_gram68_left_eq : splitChild? row30251Orientation.signs box30251_8_gram68_run0 0 0 3 5 (-45341255885944) false = box30251_8_gram68_left := by decide +kernel

private def box30251_8_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram68_run0 0 0 3 5 (-45341255885944) true).map Grid.toRows)
private def box30251_8_gram68_right : Option (Grid 12) := box30251_8_gram68_rightRows.map Grid.ofRows
private theorem box30251_8_gram68_right_eq : splitChild? row30251Orientation.signs box30251_8_gram68_run0 0 0 3 5 (-45341255885944) true = box30251_8_gram68_right := by decide +kernel

private def box30251_8_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram68_left.bind (run row30251Orientation.signs 12 0x813080a731a58753a182a062a051a18675a3a85361536053))).map Grid.toRows)
private def box30251_8_gram69_run0 : Option (Grid 12) := box30251_8_gram69_run0Rows.map Grid.ofRows
private theorem box30251_8_gram69_run0_eq : (box30251_8_gram68_left.bind (run row30251Orientation.signs 12 0x813080a731a58753a182a062a051a18675a3a85361536053)) = box30251_8_gram69_run0 := by decide +kernel

private theorem box30251_8_gram69_run : box30251_8_gram68_left.bind (run row30251Orientation.signs 12 0x813080a731a58753a182a062a051a18675a3a85361536053) = box30251_8_gram69_run0 :=
  box30251_8_gram69_run0_eq

def box30251_8_gram69 : Tree 12 := .close 12 0x813080a731a58753a182a062a051a18675a3a85361536053
private theorem box30251_8_gram69_checked : box30251_8_gram69.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram68_left = true :=
  Tree.checkToFrom_close_eq box30251_8_gram69_run (by decide +kernel)

private def box30251_8_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram68_right.bind (run row30251Orientation.signs 12 0x813031a58063a182605282656573768075a3608387538053))).map Grid.toRows)
private def box30251_8_gram70_run0 : Option (Grid 12) := box30251_8_gram70_run0Rows.map Grid.ofRows
private theorem box30251_8_gram70_run0_eq : (box30251_8_gram68_right.bind (run row30251Orientation.signs 12 0x813031a58063a182605282656573768075a3608387538053)) = box30251_8_gram70_run0 := by decide +kernel

private theorem box30251_8_gram70_run : box30251_8_gram68_right.bind (run row30251Orientation.signs 12 0x813031a58063a182605282656573768075a3608387538053) = box30251_8_gram70_run0 :=
  box30251_8_gram70_run0_eq

def box30251_8_gram70 : Tree 12 := .close 12 0x813031a58063a182605282656573768075a3608387538053
private theorem box30251_8_gram70_checked : box30251_8_gram70.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram68_right = true :=
  Tree.checkToFrom_close_eq box30251_8_gram70_run (by decide +kernel)

def box30251_8_gram68 : Tree 12 := .split 2 0x61202150 3 5 (-45341255885944) box30251_8_gram69 box30251_8_gram70
private theorem box30251_8_gram68_checked : box30251_8_gram68.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram67_left = true :=
  Tree.checkToFrom_split_eq box30251_8_gram68_run box30251_8_gram68_left_eq box30251_8_gram68_right_eq box30251_8_gram69_checked box30251_8_gram70_checked

private def box30251_8_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram67_right.bind (run row30251Orientation.signs 3 0x108580636052))).map Grid.toRows)
private def box30251_8_gram71_run0 : Option (Grid 12) := box30251_8_gram71_run0Rows.map Grid.ofRows
private theorem box30251_8_gram71_run0_eq : (box30251_8_gram67_right.bind (run row30251Orientation.signs 3 0x108580636052)) = box30251_8_gram71_run0 := by decide +kernel

private theorem box30251_8_gram71_run : box30251_8_gram67_right.bind (run row30251Orientation.signs 3 0x108580636052) = box30251_8_gram71_run0 :=
  box30251_8_gram71_run0_eq

def box30251_8_gram71 : Tree 12 := .close 3 0x108580636052
private theorem box30251_8_gram71_checked : box30251_8_gram71.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram67_right = true :=
  Tree.checkToFrom_close_eq box30251_8_gram71_run (by decide +kernel)

def box30251_8_gram67 : Tree 12 := .split 1 0xa673 0 5 (158842596021880) box30251_8_gram68 box30251_8_gram71
private theorem box30251_8_gram67_checked : box30251_8_gram67.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram66_left = true :=
  Tree.checkToFrom_split_eq box30251_8_gram67_run box30251_8_gram67_left_eq box30251_8_gram67_right_eq box30251_8_gram68_checked box30251_8_gram71_checked

private def box30251_8_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram66_right.bind (run row30251Orientation.signs 3 0xa673a073a853))).map Grid.toRows)
private def box30251_8_gram72_run0 : Option (Grid 12) := box30251_8_gram72_run0Rows.map Grid.ofRows
private theorem box30251_8_gram72_run0_eq : (box30251_8_gram66_right.bind (run row30251Orientation.signs 3 0xa673a073a853)) = box30251_8_gram72_run0 := by decide +kernel

private theorem box30251_8_gram72_run : box30251_8_gram66_right.bind (run row30251Orientation.signs 3 0xa673a073a853) = box30251_8_gram72_run0 :=
  box30251_8_gram72_run0_eq

private def box30251_8_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram72_run0 0 0 0 5 (158842596021880) false).map Grid.toRows)
private def box30251_8_gram72_left : Option (Grid 12) := box30251_8_gram72_leftRows.map Grid.ofRows
private theorem box30251_8_gram72_left_eq : splitChild? row30251Orientation.signs box30251_8_gram72_run0 0 0 0 5 (158842596021880) false = box30251_8_gram72_left := by decide +kernel

private def box30251_8_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_8_gram72_run0 0 0 0 5 (158842596021880) true).map Grid.toRows)
private def box30251_8_gram72_right : Option (Grid 12) := box30251_8_gram72_rightRows.map Grid.ofRows
private theorem box30251_8_gram72_right_eq : splitChild? row30251Orientation.signs box30251_8_gram72_run0 0 0 0 5 (158842596021880) true = box30251_8_gram72_right := by decide +kernel

private def box30251_8_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram72_left.bind (run row30251Orientation.signs 13 0xa063a653a652a0516520a132603232a0a051321031a5a1822150))).map Grid.toRows)
private def box30251_8_gram73_run0 : Option (Grid 12) := box30251_8_gram73_run0Rows.map Grid.ofRows
private theorem box30251_8_gram73_run0_eq : (box30251_8_gram72_left.bind (run row30251Orientation.signs 13 0xa063a653a652a0516520a132603232a0a051321031a5a1822150)) = box30251_8_gram73_run0 := by decide +kernel

private theorem box30251_8_gram73_run : box30251_8_gram72_left.bind (run row30251Orientation.signs 13 0xa063a653a652a0516520a132603232a0a051321031a5a1822150) = box30251_8_gram73_run0 :=
  box30251_8_gram73_run0_eq

def box30251_8_gram73 : Tree 12 := .close 13 0xa063a653a652a0516520a132603232a0a051321031a5a1822150
private theorem box30251_8_gram73_checked : box30251_8_gram73.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram72_left = true :=
  Tree.checkToFrom_close_eq box30251_8_gram73_run (by decide +kernel)

private def box30251_8_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_8_gram72_right.bind (run row30251Orientation.signs 3 0x108580636052))).map Grid.toRows)
private def box30251_8_gram74_run0 : Option (Grid 12) := box30251_8_gram74_run0Rows.map Grid.ofRows
private theorem box30251_8_gram74_run0_eq : (box30251_8_gram72_right.bind (run row30251Orientation.signs 3 0x108580636052)) = box30251_8_gram74_run0 := by decide +kernel

private theorem box30251_8_gram74_run : box30251_8_gram72_right.bind (run row30251Orientation.signs 3 0x108580636052) = box30251_8_gram74_run0 :=
  box30251_8_gram74_run0_eq

def box30251_8_gram74 : Tree 12 := .close 3 0x108580636052
private theorem box30251_8_gram74_checked : box30251_8_gram74.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram72_right = true :=
  Tree.checkToFrom_close_eq box30251_8_gram74_run (by decide +kernel)

def box30251_8_gram72 : Tree 12 := .split 3 0xa673a073a853 0 5 (158842596021880) box30251_8_gram73 box30251_8_gram74
private theorem box30251_8_gram72_checked : box30251_8_gram72.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram66_right = true :=
  Tree.checkToFrom_split_eq box30251_8_gram72_run box30251_8_gram72_left_eq box30251_8_gram72_right_eq box30251_8_gram73_checked box30251_8_gram74_checked

def box30251_8_gram66 : Tree 12 := .split 3 0x768080536053 3 10 (-68451477373796) box30251_8_gram67 box30251_8_gram72
private theorem box30251_8_gram66_checked : box30251_8_gram66.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram62_right = true :=
  Tree.checkToFrom_split_eq box30251_8_gram66_run box30251_8_gram66_left_eq box30251_8_gram66_right_eq box30251_8_gram67_checked box30251_8_gram72_checked

def box30251_8_gram62 : Tree 12 := .split 1 0x6052 3 5 (-68451477373796) box30251_8_gram63 box30251_8_gram66
private theorem box30251_8_gram62_checked : box30251_8_gram62.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram46_right = true :=
  Tree.checkToFrom_split_eq box30251_8_gram62_run box30251_8_gram62_left_eq box30251_8_gram62_right_eq box30251_8_gram63_checked box30251_8_gram66_checked

def box30251_8_gram46 : Tree 12 := .split 2 0xa673a073 0 5 (113305408813951) box30251_8_gram47 box30251_8_gram62
private theorem box30251_8_gram46_checked : box30251_8_gram46.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram10_right = true :=
  Tree.checkToFrom_split_eq box30251_8_gram46_run box30251_8_gram46_left_eq box30251_8_gram46_right_eq box30251_8_gram47_checked box30251_8_gram62_checked

def box30251_8_gram10 : Tree 12 := .split 0 0x0 3 10 (-114671920349500) box30251_8_gram11 box30251_8_gram46
private theorem box30251_8_gram10_checked : box30251_8_gram10.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box30251_8_gram10_run box30251_8_gram10_left_eq box30251_8_gram10_right_eq box30251_8_gram11_checked box30251_8_gram46_checked

def box30251_8_gram0 : Tree 12 := .split 6 0xa652318065828265658276b8 3 5 (-114671920349500) box30251_8_gram1 box30251_8_gram10
private theorem box30251_8_gram0_checked : box30251_8_gram0.checkToFrom row30251Orientation.signs (fun _ => false) box30251_8_start = true :=
  Tree.checkToFrom_split_eq box30251_8_gram0_run box30251_8_gram0_left_eq box30251_8_gram0_right_eq box30251_8_gram1_checked box30251_8_gram10_checked

def box30251_8 : CoherenceTree 12 := .box box30251_8_gram0

theorem box30251_8_checked : box30251_8.withAngles row30251Pattern row30251Orientation.signs row30251Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30251Pattern) (s := row30251Orientation.signs) (cuts := row30251Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box30251_8_gram0)
    box30251_8_start_eq box30251_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
