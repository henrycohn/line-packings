module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12129Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12129Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12129 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12129_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12129Pattern row12129Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box12129_10_start : Option (Grid 12) := box12129_10_startRows.map Grid.ofRows
private theorem box12129_10_start_eq : (some (angleStart row12129Pattern row12129Cuts (207482242207841, 207851678114774))) = box12129_10_start := by decide +kernel

private def box12129_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_10_start.bind (run row12129Orientation.signs 4 0x21303210a6b74296))).map Grid.toRows)
private def box12129_10_gram0_run0 : Option (Grid 12) := box12129_10_gram0_run0Rows.map Grid.ofRows
private theorem box12129_10_gram0_run0_eq : (box12129_10_start.bind (run row12129Orientation.signs 4 0x21303210a6b74296)) = box12129_10_gram0_run0 := by decide +kernel

private theorem box12129_10_gram0_run : box12129_10_start.bind (run row12129Orientation.signs 4 0x21303210a6b74296) = box12129_10_gram0_run0 :=
  box12129_10_gram0_run0_eq

private def box12129_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_10_gram0_run0 0 0 3 10 (-116128698489512) false).map Grid.toRows)
private def box12129_10_gram0_left : Option (Grid 12) := box12129_10_gram0_leftRows.map Grid.ofRows
private theorem box12129_10_gram0_left_eq : splitChild? row12129Orientation.signs box12129_10_gram0_run0 0 0 3 10 (-116128698489512) false = box12129_10_gram0_left := by decide +kernel

private def box12129_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_10_gram0_run0 0 0 3 10 (-116128698489512) true).map Grid.toRows)
private def box12129_10_gram0_right : Option (Grid 12) := box12129_10_gram0_rightRows.map Grid.ofRows
private theorem box12129_10_gram0_right_eq : splitChild? row12129Orientation.signs box12129_10_gram0_run0 0 0 3 10 (-116128698489512) true = box12129_10_gram0_right := by decide +kernel

private def box12129_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_10_gram0_left.bind (run row12129Orientation.signs 4 0xb083b3a763a743a7))).map Grid.toRows)
private def box12129_10_gram1_run0 : Option (Grid 12) := box12129_10_gram1_run0Rows.map Grid.ofRows
private theorem box12129_10_gram1_run0_eq : (box12129_10_gram0_left.bind (run row12129Orientation.signs 4 0xb083b3a763a743a7)) = box12129_10_gram1_run0 := by decide +kernel

private theorem box12129_10_gram1_run : box12129_10_gram0_left.bind (run row12129Orientation.signs 4 0xb083b3a763a743a7) = box12129_10_gram1_run0 :=
  box12129_10_gram1_run0_eq

private def box12129_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_10_gram1_run0 0 0 3 4 (80923013343891) false).map Grid.toRows)
private def box12129_10_gram1_left : Option (Grid 12) := box12129_10_gram1_leftRows.map Grid.ofRows
private theorem box12129_10_gram1_left_eq : splitChild? row12129Orientation.signs box12129_10_gram1_run0 0 0 3 4 (80923013343891) false = box12129_10_gram1_left := by decide +kernel

private def box12129_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_10_gram1_run0 0 0 3 4 (80923013343891) true).map Grid.toRows)
private def box12129_10_gram1_right : Option (Grid 12) := box12129_10_gram1_rightRows.map Grid.ofRows
private theorem box12129_10_gram1_right_eq : splitChild? row12129Orientation.signs box12129_10_gram1_run0 0 0 3 4 (80923013343891) true = box12129_10_gram1_right := by decide +kernel

private def box12129_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_10_gram1_left.bind (run row12129Orientation.signs 4 0x7063637460434031))).map Grid.toRows)
private def box12129_10_gram2_run0 : Option (Grid 12) := box12129_10_gram2_run0Rows.map Grid.ofRows
private theorem box12129_10_gram2_run0_eq : (box12129_10_gram1_left.bind (run row12129Orientation.signs 4 0x7063637460434031)) = box12129_10_gram2_run0 := by decide +kernel

private theorem box12129_10_gram2_run : box12129_10_gram1_left.bind (run row12129Orientation.signs 4 0x7063637460434031) = box12129_10_gram2_run0 :=
  box12129_10_gram2_run0_eq

private def box12129_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_10_gram2_run0 0 0 3 10 (-161990188302143) false).map Grid.toRows)
private def box12129_10_gram2_left : Option (Grid 12) := box12129_10_gram2_leftRows.map Grid.ofRows
private theorem box12129_10_gram2_left_eq : splitChild? row12129Orientation.signs box12129_10_gram2_run0 0 0 3 10 (-161990188302143) false = box12129_10_gram2_left := by decide +kernel

private def box12129_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_10_gram2_run0 0 0 3 10 (-161990188302143) true).map Grid.toRows)
private def box12129_10_gram2_right : Option (Grid 12) := box12129_10_gram2_rightRows.map Grid.ofRows
private theorem box12129_10_gram2_right_eq : splitChild? row12129Orientation.signs box12129_10_gram2_run0 0 0 3 10 (-161990188302143) true = box12129_10_gram2_right := by decide +kernel

private def box12129_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_10_gram2_left.bind (run row12129Orientation.signs 11 0x307440737043403174304310407370636043403143a7))).map Grid.toRows)
private def box12129_10_gram3_run0 : Option (Grid 12) := box12129_10_gram3_run0Rows.map Grid.ofRows
private theorem box12129_10_gram3_run0_eq : (box12129_10_gram2_left.bind (run row12129Orientation.signs 11 0x307440737043403174304310407370636043403143a7)) = box12129_10_gram3_run0 := by decide +kernel

private theorem box12129_10_gram3_run : box12129_10_gram2_left.bind (run row12129Orientation.signs 11 0x307440737043403174304310407370636043403143a7) = box12129_10_gram3_run0 :=
  box12129_10_gram3_run0_eq

def box12129_10_gram3 : Tree 12 := .close 11 0x307440737043403174304310407370636043403143a7
private theorem box12129_10_gram3_checked : box12129_10_gram3.checkToFrom row12129Orientation.signs (fun _ => false) box12129_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box12129_10_gram3_run (by decide +kernel)

private theorem box12129_10_gram4_run : box12129_10_gram2_right.bind (run row12129Orientation.signs 0 0x0) = box12129_10_gram2_right :=
  run_from_zero row12129Orientation.signs 0 box12129_10_gram2_right

private def box12129_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_10_gram2_right 0 0 3 4 (52664366104070) false).map Grid.toRows)
private def box12129_10_gram4_left : Option (Grid 12) := box12129_10_gram4_leftRows.map Grid.ofRows
private theorem box12129_10_gram4_left_eq : splitChild? row12129Orientation.signs box12129_10_gram2_right 0 0 3 4 (52664366104070) false = box12129_10_gram4_left := by decide +kernel

private def box12129_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_10_gram2_right 0 0 3 4 (52664366104070) true).map Grid.toRows)
private def box12129_10_gram4_right : Option (Grid 12) := box12129_10_gram4_rightRows.map Grid.ofRows
private theorem box12129_10_gram4_right_eq : splitChild? row12129Orientation.signs box12129_10_gram2_right 0 0 3 4 (52664366104070) true = box12129_10_gram4_right := by decide +kernel

private def box12129_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_10_gram4_left.bind (run row12129Orientation.signs 4 0x3074407370434031))).map Grid.toRows)
private def box12129_10_gram5_run0 : Option (Grid 12) := box12129_10_gram5_run0Rows.map Grid.ofRows
private theorem box12129_10_gram5_run0_eq : (box12129_10_gram4_left.bind (run row12129Orientation.signs 4 0x3074407370434031)) = box12129_10_gram5_run0 := by decide +kernel

private theorem box12129_10_gram5_run : box12129_10_gram4_left.bind (run row12129Orientation.signs 4 0x3074407370434031) = box12129_10_gram5_run0 :=
  box12129_10_gram5_run0_eq

def box12129_10_gram5 : Tree 12 := .close 4 0x3074407370434031
private theorem box12129_10_gram5_checked : box12129_10_gram5.checkToFrom row12129Orientation.signs (fun _ => false) box12129_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box12129_10_gram5_run (by decide +kernel)

private def box12129_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_10_gram4_right.bind (run row12129Orientation.signs 4 0x7063704360434031))).map Grid.toRows)
private def box12129_10_gram6_run0 : Option (Grid 12) := box12129_10_gram6_run0Rows.map Grid.ofRows
private theorem box12129_10_gram6_run0_eq : (box12129_10_gram4_right.bind (run row12129Orientation.signs 4 0x7063704360434031)) = box12129_10_gram6_run0 := by decide +kernel

private theorem box12129_10_gram6_run : box12129_10_gram4_right.bind (run row12129Orientation.signs 4 0x7063704360434031) = box12129_10_gram6_run0 :=
  box12129_10_gram6_run0_eq

def box12129_10_gram6 : Tree 12 := .close 4 0x7063704360434031
private theorem box12129_10_gram6_checked : box12129_10_gram6.checkToFrom row12129Orientation.signs (fun _ => false) box12129_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box12129_10_gram6_run (by decide +kernel)

def box12129_10_gram4 : Tree 12 := .split 0 0x0 3 4 (52664366104070) box12129_10_gram5 box12129_10_gram6
private theorem box12129_10_gram4_checked : box12129_10_gram4.checkToFrom row12129Orientation.signs (fun _ => false) box12129_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box12129_10_gram4_run box12129_10_gram4_left_eq box12129_10_gram4_right_eq box12129_10_gram5_checked box12129_10_gram6_checked

def box12129_10_gram2 : Tree 12 := .split 4 0x7063637460434031 3 10 (-161990188302143) box12129_10_gram3 box12129_10_gram4
private theorem box12129_10_gram2_checked : box12129_10_gram2.checkToFrom row12129Orientation.signs (fun _ => false) box12129_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box12129_10_gram2_run box12129_10_gram2_left_eq box12129_10_gram2_right_eq box12129_10_gram3_checked box12129_10_gram4_checked

private def box12129_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_10_gram1_right.bind (run row12129Orientation.signs 11 0x7043432070bab09690a442a3a0737063a04360434031))).map Grid.toRows)
private def box12129_10_gram7_run0 : Option (Grid 12) := box12129_10_gram7_run0Rows.map Grid.ofRows
private theorem box12129_10_gram7_run0_eq : (box12129_10_gram1_right.bind (run row12129Orientation.signs 11 0x7043432070bab09690a442a3a0737063a04360434031)) = box12129_10_gram7_run0 := by decide +kernel

private theorem box12129_10_gram7_run : box12129_10_gram1_right.bind (run row12129Orientation.signs 11 0x7043432070bab09690a442a3a0737063a04360434031) = box12129_10_gram7_run0 :=
  box12129_10_gram7_run0_eq

def box12129_10_gram7 : Tree 12 := .close 11 0x7043432070bab09690a442a3a0737063a04360434031
private theorem box12129_10_gram7_checked : box12129_10_gram7.checkToFrom row12129Orientation.signs (fun _ => false) box12129_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box12129_10_gram7_run (by decide +kernel)

def box12129_10_gram1 : Tree 12 := .split 4 0xb083b3a763a743a7 3 4 (80923013343891) box12129_10_gram2 box12129_10_gram7
private theorem box12129_10_gram1_checked : box12129_10_gram1.checkToFrom row12129Orientation.signs (fun _ => false) box12129_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box12129_10_gram1_run box12129_10_gram1_left_eq box12129_10_gram1_right_eq box12129_10_gram2_checked box12129_10_gram7_checked

private theorem box12129_10_gram8_run : box12129_10_gram0_right.bind (run row12129Orientation.signs 0 0x0) = box12129_10_gram0_right :=
  run_from_zero row12129Orientation.signs 0 box12129_10_gram0_right

private def box12129_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_10_gram0_right 0 0 3 4 (114965182942012) false).map Grid.toRows)
private def box12129_10_gram8_left : Option (Grid 12) := box12129_10_gram8_leftRows.map Grid.ofRows
private theorem box12129_10_gram8_left_eq : splitChild? row12129Orientation.signs box12129_10_gram0_right 0 0 3 4 (114965182942012) false = box12129_10_gram8_left := by decide +kernel

private def box12129_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_10_gram0_right 0 0 3 4 (114965182942012) true).map Grid.toRows)
private def box12129_10_gram8_right : Option (Grid 12) := box12129_10_gram8_rightRows.map Grid.ofRows
private theorem box12129_10_gram8_right_eq : splitChild? row12129Orientation.signs box12129_10_gram0_right 0 0 3 4 (114965182942012) true = box12129_10_gram8_right := by decide +kernel

private theorem box12129_10_gram9_run : box12129_10_gram8_left.bind (run row12129Orientation.signs 0 0x0) = box12129_10_gram8_left :=
  run_from_zero row12129Orientation.signs 0 box12129_10_gram8_left

private def box12129_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_10_gram8_left 0 0 3 10 (-70267208676881) false).map Grid.toRows)
private def box12129_10_gram9_left : Option (Grid 12) := box12129_10_gram9_leftRows.map Grid.ofRows
private theorem box12129_10_gram9_left_eq : splitChild? row12129Orientation.signs box12129_10_gram8_left 0 0 3 10 (-70267208676881) false = box12129_10_gram9_left := by decide +kernel

private def box12129_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_10_gram8_left 0 0 3 10 (-70267208676881) true).map Grid.toRows)
private def box12129_10_gram9_right : Option (Grid 12) := box12129_10_gram9_rightRows.map Grid.ofRows
private theorem box12129_10_gram9_right_eq : splitChild? row12129Orientation.signs box12129_10_gram8_left 0 0 3 10 (-70267208676881) true = box12129_10_gram9_right := by decide +kernel

private def box12129_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_10_gram9_left.bind (run row12129Orientation.signs 2 0x637463a7))).map Grid.toRows)
private def box12129_10_gram10_run0 : Option (Grid 12) := box12129_10_gram10_run0Rows.map Grid.ofRows
private theorem box12129_10_gram10_run0_eq : (box12129_10_gram9_left.bind (run row12129Orientation.signs 2 0x637463a7)) = box12129_10_gram10_run0 := by decide +kernel

private theorem box12129_10_gram10_run : box12129_10_gram9_left.bind (run row12129Orientation.signs 2 0x637463a7) = box12129_10_gram10_run0 :=
  box12129_10_gram10_run0_eq

private def box12129_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_10_gram10_run0 0 0 3 4 (69685450903131) false).map Grid.toRows)
private def box12129_10_gram10_left : Option (Grid 12) := box12129_10_gram10_leftRows.map Grid.ofRows
private theorem box12129_10_gram10_left_eq : splitChild? row12129Orientation.signs box12129_10_gram10_run0 0 0 3 4 (69685450903131) false = box12129_10_gram10_left := by decide +kernel

private def box12129_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_10_gram10_run0 0 0 3 4 (69685450903131) true).map Grid.toRows)
private def box12129_10_gram10_right : Option (Grid 12) := box12129_10_gram10_rightRows.map Grid.ofRows
private theorem box12129_10_gram10_right_eq : splitChild? row12129Orientation.signs box12129_10_gram10_run0 0 0 3 4 (69685450903131) true = box12129_10_gram10_right := by decide +kernel

private def box12129_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_10_gram10_left.bind (run row12129Orientation.signs 9 0x307470434031431040737063604363744031))).map Grid.toRows)
private def box12129_10_gram11_run0 : Option (Grid 12) := box12129_10_gram11_run0Rows.map Grid.ofRows
private theorem box12129_10_gram11_run0_eq : (box12129_10_gram10_left.bind (run row12129Orientation.signs 9 0x307470434031431040737063604363744031)) = box12129_10_gram11_run0 := by decide +kernel

private theorem box12129_10_gram11_run : box12129_10_gram10_left.bind (run row12129Orientation.signs 9 0x307470434031431040737063604363744031) = box12129_10_gram11_run0 :=
  box12129_10_gram11_run0_eq

def box12129_10_gram11 : Tree 12 := .close 9 0x307470434031431040737063604363744031
private theorem box12129_10_gram11_checked : box12129_10_gram11.checkToFrom row12129Orientation.signs (fun _ => false) box12129_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box12129_10_gram11_run (by decide +kernel)

private def box12129_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_10_gram10_right.bind (run row12129Orientation.signs 8 0x40636032634032404320421060434031))).map Grid.toRows)
private def box12129_10_gram12_run0 : Option (Grid 12) := box12129_10_gram12_run0Rows.map Grid.ofRows
private theorem box12129_10_gram12_run0_eq : (box12129_10_gram10_right.bind (run row12129Orientation.signs 8 0x40636032634032404320421060434031)) = box12129_10_gram12_run0 := by decide +kernel

private theorem box12129_10_gram12_run : box12129_10_gram10_right.bind (run row12129Orientation.signs 8 0x40636032634032404320421060434031) = box12129_10_gram12_run0 :=
  box12129_10_gram12_run0_eq

def box12129_10_gram12 : Tree 12 := .close 8 0x40636032634032404320421060434031
private theorem box12129_10_gram12_checked : box12129_10_gram12.checkToFrom row12129Orientation.signs (fun _ => false) box12129_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box12129_10_gram12_run (by decide +kernel)

def box12129_10_gram10 : Tree 12 := .split 2 0x637463a7 3 4 (69685450903131) box12129_10_gram11 box12129_10_gram12
private theorem box12129_10_gram10_checked : box12129_10_gram10.checkToFrom row12129Orientation.signs (fun _ => false) box12129_10_gram9_left = true :=
  Tree.checkToFrom_split_eq box12129_10_gram10_run box12129_10_gram10_left_eq box12129_10_gram10_right_eq box12129_10_gram11_checked box12129_10_gram12_checked

private theorem box12129_10_gram13_run : box12129_10_gram9_right.bind (run row12129Orientation.signs 0 0x0) = box12129_10_gram9_right :=
  run_from_zero row12129Orientation.signs 0 box12129_10_gram9_right

private def box12129_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_10_gram9_right 0 0 3 4 (69685450903131) false).map Grid.toRows)
private def box12129_10_gram13_left : Option (Grid 12) := box12129_10_gram13_leftRows.map Grid.ofRows
private theorem box12129_10_gram13_left_eq : splitChild? row12129Orientation.signs box12129_10_gram9_right 0 0 3 4 (69685450903131) false = box12129_10_gram13_left := by decide +kernel

private def box12129_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_10_gram9_right 0 0 3 4 (69685450903131) true).map Grid.toRows)
private def box12129_10_gram13_right : Option (Grid 12) := box12129_10_gram13_rightRows.map Grid.ofRows
private theorem box12129_10_gram13_right_eq : splitChild? row12129Orientation.signs box12129_10_gram9_right 0 0 3 4 (69685450903131) true = box12129_10_gram13_right := by decide +kernel

private def box12129_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_10_gram13_left.bind (run row12129Orientation.signs 9 0x307470434031431040737063604363744031))).map Grid.toRows)
private def box12129_10_gram14_run0 : Option (Grid 12) := box12129_10_gram14_run0Rows.map Grid.ofRows
private theorem box12129_10_gram14_run0_eq : (box12129_10_gram13_left.bind (run row12129Orientation.signs 9 0x307470434031431040737063604363744031)) = box12129_10_gram14_run0 := by decide +kernel

private theorem box12129_10_gram14_run : box12129_10_gram13_left.bind (run row12129Orientation.signs 9 0x307470434031431040737063604363744031) = box12129_10_gram14_run0 :=
  box12129_10_gram14_run0_eq

def box12129_10_gram14 : Tree 12 := .close 9 0x307470434031431040737063604363744031
private theorem box12129_10_gram14_checked : box12129_10_gram14.checkToFrom row12129Orientation.signs (fun _ => false) box12129_10_gram13_left = true :=
  Tree.checkToFrom_close_eq box12129_10_gram14_run (by decide +kernel)

private def box12129_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_10_gram13_right.bind (run row12129Orientation.signs 12 0x431040b7b09690a46074b073a073a0437043403143204031))).map Grid.toRows)
private def box12129_10_gram15_run0 : Option (Grid 12) := box12129_10_gram15_run0Rows.map Grid.ofRows
private theorem box12129_10_gram15_run0_eq : (box12129_10_gram13_right.bind (run row12129Orientation.signs 12 0x431040b7b09690a46074b073a073a0437043403143204031)) = box12129_10_gram15_run0 := by decide +kernel

private theorem box12129_10_gram15_run : box12129_10_gram13_right.bind (run row12129Orientation.signs 12 0x431040b7b09690a46074b073a073a0437043403143204031) = box12129_10_gram15_run0 :=
  box12129_10_gram15_run0_eq

def box12129_10_gram15 : Tree 12 := .close 12 0x431040b7b09690a46074b073a073a0437043403143204031
private theorem box12129_10_gram15_checked : box12129_10_gram15.checkToFrom row12129Orientation.signs (fun _ => false) box12129_10_gram13_right = true :=
  Tree.checkToFrom_close_eq box12129_10_gram15_run (by decide +kernel)

def box12129_10_gram13 : Tree 12 := .split 0 0x0 3 4 (69685450903131) box12129_10_gram14 box12129_10_gram15
private theorem box12129_10_gram13_checked : box12129_10_gram13.checkToFrom row12129Orientation.signs (fun _ => false) box12129_10_gram9_right = true :=
  Tree.checkToFrom_split_eq box12129_10_gram13_run box12129_10_gram13_left_eq box12129_10_gram13_right_eq box12129_10_gram14_checked box12129_10_gram15_checked

def box12129_10_gram9 : Tree 12 := .split 0 0x0 3 10 (-70267208676881) box12129_10_gram10 box12129_10_gram13
private theorem box12129_10_gram9_checked : box12129_10_gram9.checkToFrom row12129Orientation.signs (fun _ => false) box12129_10_gram8_left = true :=
  Tree.checkToFrom_split_eq box12129_10_gram9_run box12129_10_gram9_left_eq box12129_10_gram9_right_eq box12129_10_gram10_checked box12129_10_gram13_checked

private def box12129_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_10_gram8_right.bind (run row12129Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12129_10_gram16_run0 : Option (Grid 12) := box12129_10_gram16_run0Rows.map Grid.ofRows
private theorem box12129_10_gram16_run0_eq : (box12129_10_gram8_right.bind (run row12129Orientation.signs 1 0x3041)) = box12129_10_gram16_run0 := by decide +kernel

private theorem box12129_10_gram16_run : box12129_10_gram8_right.bind (run row12129Orientation.signs 1 0x3041) = box12129_10_gram16_run0 :=
  box12129_10_gram16_run0_eq

def box12129_10_gram16 : Tree 12 := .close 1 0x3041
private theorem box12129_10_gram16_checked : box12129_10_gram16.checkToFrom row12129Orientation.signs (fun _ => false) box12129_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box12129_10_gram16_run (by decide +kernel)

def box12129_10_gram8 : Tree 12 := .split 0 0x0 3 4 (114965182942012) box12129_10_gram9 box12129_10_gram16
private theorem box12129_10_gram8_checked : box12129_10_gram8.checkToFrom row12129Orientation.signs (fun _ => false) box12129_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box12129_10_gram8_run box12129_10_gram8_left_eq box12129_10_gram8_right_eq box12129_10_gram9_checked box12129_10_gram16_checked

def box12129_10_gram0 : Tree 12 := .split 4 0x21303210a6b74296 3 10 (-116128698489512) box12129_10_gram1 box12129_10_gram8
private theorem box12129_10_gram0_checked : box12129_10_gram0.checkToFrom row12129Orientation.signs (fun _ => false) box12129_10_start = true :=
  Tree.checkToFrom_split_eq box12129_10_gram0_run box12129_10_gram0_left_eq box12129_10_gram0_right_eq box12129_10_gram1_checked box12129_10_gram8_checked

def box12129_10 : CoherenceTree 12 := .box box12129_10_gram0

theorem box12129_10_checked : box12129_10.withAngles row12129Pattern row12129Orientation.signs row12129Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12129Pattern) (s := row12129Orientation.signs) (cuts := row12129Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box12129_10_gram0)
    box12129_10_start_eq box12129_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
