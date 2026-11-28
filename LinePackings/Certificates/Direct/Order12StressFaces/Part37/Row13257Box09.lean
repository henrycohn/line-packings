module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13257Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13257Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13257 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13257_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13257Pattern row13257Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box13257_9_start : Option (Grid 12) := box13257_9_startRows.map Grid.ofRows
private theorem box13257_9_start_eq : (some (angleStart row13257Pattern row13257Cuts (207482242207841, 207851678114774))) = box13257_9_start := by decide +kernel

private def box13257_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_9_start.bind (run row13257Orientation.signs 4 0x86a597b461a4b674))).map Grid.toRows)
private def box13257_9_gram0_run0 : Option (Grid 12) := box13257_9_gram0_run0Rows.map Grid.ofRows
private theorem box13257_9_gram0_run0_eq : (box13257_9_start.bind (run row13257Orientation.signs 4 0x86a597b461a4b674)) = box13257_9_gram0_run0 := by decide +kernel

private theorem box13257_9_gram0_run : box13257_9_start.bind (run row13257Orientation.signs 4 0x86a597b461a4b674) = box13257_9_gram0_run0 :=
  box13257_9_gram0_run0_eq

private def box13257_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_9_gram0_run0 0 0 3 9 (116128698489512) false).map Grid.toRows)
private def box13257_9_gram0_left : Option (Grid 12) := box13257_9_gram0_leftRows.map Grid.ofRows
private theorem box13257_9_gram0_left_eq : splitChild? row13257Orientation.signs box13257_9_gram0_run0 0 0 3 9 (116128698489512) false = box13257_9_gram0_left := by decide +kernel

private def box13257_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_9_gram0_run0 0 0 3 9 (116128698489512) true).map Grid.toRows)
private def box13257_9_gram0_right : Option (Grid 12) := box13257_9_gram0_rightRows.map Grid.ofRows
private theorem box13257_9_gram0_right_eq : splitChild? row13257Orientation.signs box13257_9_gram0_run0 0 0 3 9 (116128698489512) true = box13257_9_gram0_right := by decide +kernel

private def box13257_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_9_gram0_left.bind (run row13257Orientation.signs 1 0x43b9))).map Grid.toRows)
private def box13257_9_gram1_run0 : Option (Grid 12) := box13257_9_gram1_run0Rows.map Grid.ofRows
private theorem box13257_9_gram1_run0_eq : (box13257_9_gram0_left.bind (run row13257Orientation.signs 1 0x43b9)) = box13257_9_gram1_run0 := by decide +kernel

private theorem box13257_9_gram1_run : box13257_9_gram0_left.bind (run row13257Orientation.signs 1 0x43b9) = box13257_9_gram1_run0 :=
  box13257_9_gram1_run0_eq

private def box13257_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_9_gram1_run0 0 0 3 4 (97376777392597) false).map Grid.toRows)
private def box13257_9_gram1_left : Option (Grid 12) := box13257_9_gram1_leftRows.map Grid.ofRows
private theorem box13257_9_gram1_left_eq : splitChild? row13257Orientation.signs box13257_9_gram1_run0 0 0 3 4 (97376777392597) false = box13257_9_gram1_left := by decide +kernel

private def box13257_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_9_gram1_run0 0 0 3 4 (97376777392597) true).map Grid.toRows)
private def box13257_9_gram1_right : Option (Grid 12) := box13257_9_gram1_rightRows.map Grid.ofRows
private theorem box13257_9_gram1_right_eq : splitChild? row13257Orientation.signs box13257_9_gram1_run0 0 0 3 4 (97376777392597) true = box13257_9_gram1_right := by decide +kernel

private theorem box13257_9_gram2_run : box13257_9_gram1_left.bind (run row13257Orientation.signs 0 0x0) = box13257_9_gram1_left :=
  run_from_zero row13257Orientation.signs 0 box13257_9_gram1_left

private def box13257_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_9_gram1_left 0 0 3 9 (70267208676881) false).map Grid.toRows)
private def box13257_9_gram2_left : Option (Grid 12) := box13257_9_gram2_leftRows.map Grid.ofRows
private theorem box13257_9_gram2_left_eq : splitChild? row13257Orientation.signs box13257_9_gram1_left 0 0 3 9 (70267208676881) false = box13257_9_gram2_left := by decide +kernel

private def box13257_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_9_gram1_left 0 0 3 9 (70267208676881) true).map Grid.toRows)
private def box13257_9_gram2_right : Option (Grid 12) := box13257_9_gram2_rightRows.map Grid.ofRows
private theorem box13257_9_gram2_right_eq : splitChild? row13257Orientation.signs box13257_9_gram1_left 0 0 3 9 (70267208676881) true = box13257_9_gram2_right := by decide +kernel

private def box13257_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_9_gram2_left.bind (run row13257Orientation.signs 8 0x84a9a89484a9a89484a9a89484a98493))).map Grid.toRows)
private def box13257_9_gram3_run0 : Option (Grid 12) := box13257_9_gram3_run0Rows.map Grid.ofRows
private theorem box13257_9_gram3_run0_eq : (box13257_9_gram2_left.bind (run row13257Orientation.signs 8 0x84a9a89484a9a89484a9a89484a98493)) = box13257_9_gram3_run0 := by decide +kernel

private theorem box13257_9_gram3_run : box13257_9_gram2_left.bind (run row13257Orientation.signs 8 0x84a9a89484a9a89484a9a89484a98493) = box13257_9_gram3_run0 :=
  box13257_9_gram3_run0_eq

private def box13257_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_9_gram3_run0 0 0 3 4 (60891248128423) false).map Grid.toRows)
private def box13257_9_gram3_left : Option (Grid 12) := box13257_9_gram3_leftRows.map Grid.ofRows
private theorem box13257_9_gram3_left_eq : splitChild? row13257Orientation.signs box13257_9_gram3_run0 0 0 3 4 (60891248128423) false = box13257_9_gram3_left := by decide +kernel

private def box13257_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_9_gram3_run0 0 0 3 4 (60891248128423) true).map Grid.toRows)
private def box13257_9_gram3_right : Option (Grid 12) := box13257_9_gram3_rightRows.map Grid.ofRows
private theorem box13257_9_gram3_right_eq : splitChild? row13257Orientation.signs box13257_9_gram3_run0 0 0 3 4 (60891248128423) true = box13257_9_gram3_right := by decide +kernel

private def box13257_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_9_gram3_left.bind (run row13257Orientation.signs 4 0x6394967463749743))).map Grid.toRows)
private def box13257_9_gram4_run0 : Option (Grid 12) := box13257_9_gram4_run0Rows.map Grid.ofRows
private theorem box13257_9_gram4_run0_eq : (box13257_9_gram3_left.bind (run row13257Orientation.signs 4 0x6394967463749743)) = box13257_9_gram4_run0 := by decide +kernel

private theorem box13257_9_gram4_run : box13257_9_gram3_left.bind (run row13257Orientation.signs 4 0x6394967463749743) = box13257_9_gram4_run0 :=
  box13257_9_gram4_run0_eq

def box13257_9_gram4 : Tree 12 := .close 4 0x6394967463749743
private theorem box13257_9_gram4_checked : box13257_9_gram4.checkToFrom row13257Orientation.signs (fun _ => false) box13257_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box13257_9_gram4_run (by decide +kernel)

private def box13257_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_9_gram3_right.bind (run row13257Orientation.signs 10 0x87608740864084a9a89460748493804370434031))).map Grid.toRows)
private def box13257_9_gram5_run0 : Option (Grid 12) := box13257_9_gram5_run0Rows.map Grid.ofRows
private theorem box13257_9_gram5_run0_eq : (box13257_9_gram3_right.bind (run row13257Orientation.signs 10 0x87608740864084a9a89460748493804370434031)) = box13257_9_gram5_run0 := by decide +kernel

private theorem box13257_9_gram5_run : box13257_9_gram3_right.bind (run row13257Orientation.signs 10 0x87608740864084a9a89460748493804370434031) = box13257_9_gram5_run0 :=
  box13257_9_gram5_run0_eq

def box13257_9_gram5 : Tree 12 := .close 10 0x87608740864084a9a89460748493804370434031
private theorem box13257_9_gram5_checked : box13257_9_gram5.checkToFrom row13257Orientation.signs (fun _ => false) box13257_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box13257_9_gram5_run (by decide +kernel)

def box13257_9_gram3 : Tree 12 := .split 8 0x84a9a89484a9a89484a9a89484a98493 3 4 (60891248128423) box13257_9_gram4 box13257_9_gram5
private theorem box13257_9_gram3_checked : box13257_9_gram3.checkToFrom row13257Orientation.signs (fun _ => false) box13257_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box13257_9_gram3_run box13257_9_gram3_left_eq box13257_9_gram3_right_eq box13257_9_gram4_checked box13257_9_gram5_checked

private theorem box13257_9_gram6_run : box13257_9_gram2_right.bind (run row13257Orientation.signs 0 0x0) = box13257_9_gram2_right :=
  run_from_zero row13257Orientation.signs 0 box13257_9_gram2_right

private def box13257_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_9_gram2_right 0 0 3 4 (60891248128423) false).map Grid.toRows)
private def box13257_9_gram6_left : Option (Grid 12) := box13257_9_gram6_leftRows.map Grid.ofRows
private theorem box13257_9_gram6_left_eq : splitChild? row13257Orientation.signs box13257_9_gram2_right 0 0 3 4 (60891248128423) false = box13257_9_gram6_left := by decide +kernel

private def box13257_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_9_gram2_right 0 0 3 4 (60891248128423) true).map Grid.toRows)
private def box13257_9_gram6_right : Option (Grid 12) := box13257_9_gram6_rightRows.map Grid.ofRows
private theorem box13257_9_gram6_right_eq : splitChild? row13257Orientation.signs box13257_9_gram2_right 0 0 3 4 (60891248128423) true = box13257_9_gram6_right := by decide +kernel

private def box13257_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_9_gram6_left.bind (run row13257Orientation.signs 7 0x9374976497439643974163749143))).map Grid.toRows)
private def box13257_9_gram7_run0 : Option (Grid 12) := box13257_9_gram7_run0Rows.map Grid.ofRows
private theorem box13257_9_gram7_run0_eq : (box13257_9_gram6_left.bind (run row13257Orientation.signs 7 0x9374976497439643974163749143)) = box13257_9_gram7_run0 := by decide +kernel

private theorem box13257_9_gram7_run : box13257_9_gram6_left.bind (run row13257Orientation.signs 7 0x9374976497439643974163749143) = box13257_9_gram7_run0 :=
  box13257_9_gram7_run0_eq

def box13257_9_gram7 : Tree 12 := .close 7 0x9374976497439643974163749143
private theorem box13257_9_gram7_checked : box13257_9_gram7.checkToFrom row13257Orientation.signs (fun _ => false) box13257_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box13257_9_gram7_run (by decide +kernel)

private def box13257_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_9_gram6_right.bind (run row13257Orientation.signs 11 0x80648673874380438470637087406074849370434031))).map Grid.toRows)
private def box13257_9_gram8_run0 : Option (Grid 12) := box13257_9_gram8_run0Rows.map Grid.ofRows
private theorem box13257_9_gram8_run0_eq : (box13257_9_gram6_right.bind (run row13257Orientation.signs 11 0x80648673874380438470637087406074849370434031)) = box13257_9_gram8_run0 := by decide +kernel

private theorem box13257_9_gram8_run : box13257_9_gram6_right.bind (run row13257Orientation.signs 11 0x80648673874380438470637087406074849370434031) = box13257_9_gram8_run0 :=
  box13257_9_gram8_run0_eq

def box13257_9_gram8 : Tree 12 := .close 11 0x80648673874380438470637087406074849370434031
private theorem box13257_9_gram8_checked : box13257_9_gram8.checkToFrom row13257Orientation.signs (fun _ => false) box13257_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box13257_9_gram8_run (by decide +kernel)

def box13257_9_gram6 : Tree 12 := .split 0 0x0 3 4 (60891248128423) box13257_9_gram7 box13257_9_gram8
private theorem box13257_9_gram6_checked : box13257_9_gram6.checkToFrom row13257Orientation.signs (fun _ => false) box13257_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box13257_9_gram6_run box13257_9_gram6_left_eq box13257_9_gram6_right_eq box13257_9_gram7_checked box13257_9_gram8_checked

def box13257_9_gram2 : Tree 12 := .split 0 0x0 3 9 (70267208676881) box13257_9_gram3 box13257_9_gram6
private theorem box13257_9_gram2_checked : box13257_9_gram2.checkToFrom row13257Orientation.signs (fun _ => false) box13257_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box13257_9_gram2_run box13257_9_gram2_left_eq box13257_9_gram2_right_eq box13257_9_gram3_checked box13257_9_gram6_checked

private def box13257_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_9_gram1_right.bind (run row13257Orientation.signs 8 0x60747064704340314310403143104031))).map Grid.toRows)
private def box13257_9_gram9_run0 : Option (Grid 12) := box13257_9_gram9_run0Rows.map Grid.ofRows
private theorem box13257_9_gram9_run0_eq : (box13257_9_gram1_right.bind (run row13257Orientation.signs 8 0x60747064704340314310403143104031)) = box13257_9_gram9_run0 := by decide +kernel

private theorem box13257_9_gram9_run : box13257_9_gram1_right.bind (run row13257Orientation.signs 8 0x60747064704340314310403143104031) = box13257_9_gram9_run0 :=
  box13257_9_gram9_run0_eq

def box13257_9_gram9 : Tree 12 := .close 8 0x60747064704340314310403143104031
private theorem box13257_9_gram9_checked : box13257_9_gram9.checkToFrom row13257Orientation.signs (fun _ => false) box13257_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box13257_9_gram9_run (by decide +kernel)

def box13257_9_gram1 : Tree 12 := .split 1 0x43b9 3 4 (97376777392597) box13257_9_gram2 box13257_9_gram9
private theorem box13257_9_gram1_checked : box13257_9_gram1.checkToFrom row13257Orientation.signs (fun _ => false) box13257_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box13257_9_gram1_run box13257_9_gram1_left_eq box13257_9_gram1_right_eq box13257_9_gram2_checked box13257_9_gram9_checked

private theorem box13257_9_gram10_run : box13257_9_gram0_right.bind (run row13257Orientation.signs 0 0x0) = box13257_9_gram0_right :=
  run_from_zero row13257Orientation.signs 0 box13257_9_gram0_right

private def box13257_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_9_gram0_right 0 0 3 4 (114965182942012) false).map Grid.toRows)
private def box13257_9_gram10_left : Option (Grid 12) := box13257_9_gram10_leftRows.map Grid.ofRows
private theorem box13257_9_gram10_left_eq : splitChild? row13257Orientation.signs box13257_9_gram0_right 0 0 3 4 (114965182942012) false = box13257_9_gram10_left := by decide +kernel

private def box13257_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_9_gram0_right 0 0 3 4 (114965182942012) true).map Grid.toRows)
private def box13257_9_gram10_right : Option (Grid 12) := box13257_9_gram10_rightRows.map Grid.ofRows
private theorem box13257_9_gram10_right_eq : splitChild? row13257Orientation.signs box13257_9_gram0_right 0 0 3 4 (114965182942012) true = box13257_9_gram10_right := by decide +kernel

private theorem box13257_9_gram11_run : box13257_9_gram10_left.bind (run row13257Orientation.signs 0 0x0) = box13257_9_gram10_left :=
  run_from_zero row13257Orientation.signs 0 box13257_9_gram10_left

private def box13257_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_9_gram10_left 0 0 3 9 (161990188302143) false).map Grid.toRows)
private def box13257_9_gram11_left : Option (Grid 12) := box13257_9_gram11_leftRows.map Grid.ofRows
private theorem box13257_9_gram11_left_eq : splitChild? row13257Orientation.signs box13257_9_gram10_left 0 0 3 9 (161990188302143) false = box13257_9_gram11_left := by decide +kernel

private def box13257_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_9_gram10_left 0 0 3 9 (161990188302143) true).map Grid.toRows)
private def box13257_9_gram11_right : Option (Grid 12) := box13257_9_gram11_rightRows.map Grid.ofRows
private theorem box13257_9_gram11_right_eq : splitChild? row13257Orientation.signs box13257_9_gram10_left 0 0 3 9 (161990188302143) true = box13257_9_gram11_right := by decide +kernel

private theorem box13257_9_gram12_run : box13257_9_gram11_left.bind (run row13257Orientation.signs 0 0x0) = box13257_9_gram11_left :=
  run_from_zero row13257Orientation.signs 0 box13257_9_gram11_left

private def box13257_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_9_gram11_left 0 0 3 4 (69685450903131) false).map Grid.toRows)
private def box13257_9_gram12_left : Option (Grid 12) := box13257_9_gram12_leftRows.map Grid.ofRows
private theorem box13257_9_gram12_left_eq : splitChild? row13257Orientation.signs box13257_9_gram11_left 0 0 3 4 (69685450903131) false = box13257_9_gram12_left := by decide +kernel

private def box13257_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_9_gram11_left 0 0 3 4 (69685450903131) true).map Grid.toRows)
private def box13257_9_gram12_right : Option (Grid 12) := box13257_9_gram12_rightRows.map Grid.ofRows
private theorem box13257_9_gram12_right_eq : splitChild? row13257Orientation.signs box13257_9_gram11_left 0 0 3 4 (69685450903131) true = box13257_9_gram12_right := by decide +kernel

private def box13257_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_9_gram12_left.bind (run row13257Orientation.signs 7 0xb1a6b19461746173b1a963749143))).map Grid.toRows)
private def box13257_9_gram13_run0 : Option (Grid 12) := box13257_9_gram13_run0Rows.map Grid.ofRows
private theorem box13257_9_gram13_run0_eq : (box13257_9_gram12_left.bind (run row13257Orientation.signs 7 0xb1a6b19461746173b1a963749143)) = box13257_9_gram13_run0 := by decide +kernel

private theorem box13257_9_gram13_run : box13257_9_gram12_left.bind (run row13257Orientation.signs 7 0xb1a6b19461746173b1a963749143) = box13257_9_gram13_run0 :=
  box13257_9_gram13_run0_eq

def box13257_9_gram13 : Tree 12 := .close 7 0xb1a6b19461746173b1a963749143
private theorem box13257_9_gram13_checked : box13257_9_gram13.checkToFrom row13257Orientation.signs (fun _ => false) box13257_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box13257_9_gram13_run (by decide +kernel)

private def box13257_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_9_gram12_right.bind (run row13257Orientation.signs 11 0x40766074706470846084867487648740864084934031))).map Grid.toRows)
private def box13257_9_gram14_run0 : Option (Grid 12) := box13257_9_gram14_run0Rows.map Grid.ofRows
private theorem box13257_9_gram14_run0_eq : (box13257_9_gram12_right.bind (run row13257Orientation.signs 11 0x40766074706470846084867487648740864084934031)) = box13257_9_gram14_run0 := by decide +kernel

private theorem box13257_9_gram14_run : box13257_9_gram12_right.bind (run row13257Orientation.signs 11 0x40766074706470846084867487648740864084934031) = box13257_9_gram14_run0 :=
  box13257_9_gram14_run0_eq

def box13257_9_gram14 : Tree 12 := .close 11 0x40766074706470846084867487648740864084934031
private theorem box13257_9_gram14_checked : box13257_9_gram14.checkToFrom row13257Orientation.signs (fun _ => false) box13257_9_gram12_right = true :=
  Tree.checkToFrom_close_eq box13257_9_gram14_run (by decide +kernel)

def box13257_9_gram12 : Tree 12 := .split 0 0x0 3 4 (69685450903131) box13257_9_gram13 box13257_9_gram14
private theorem box13257_9_gram12_checked : box13257_9_gram12.checkToFrom row13257Orientation.signs (fun _ => false) box13257_9_gram11_left = true :=
  Tree.checkToFrom_split_eq box13257_9_gram12_run box13257_9_gram12_left_eq box13257_9_gram12_right_eq box13257_9_gram13_checked box13257_9_gram14_checked

private theorem box13257_9_gram15_run : box13257_9_gram11_right.bind (run row13257Orientation.signs 0 0x0) = box13257_9_gram11_right :=
  run_from_zero row13257Orientation.signs 0 box13257_9_gram11_right

private def box13257_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_9_gram11_right 0 0 3 4 (69685450903131) false).map Grid.toRows)
private def box13257_9_gram15_left : Option (Grid 12) := box13257_9_gram15_leftRows.map Grid.ofRows
private theorem box13257_9_gram15_left_eq : splitChild? row13257Orientation.signs box13257_9_gram11_right 0 0 3 4 (69685450903131) false = box13257_9_gram15_left := by decide +kernel

private def box13257_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_9_gram11_right 0 0 3 4 (69685450903131) true).map Grid.toRows)
private def box13257_9_gram15_right : Option (Grid 12) := box13257_9_gram15_rightRows.map Grid.ofRows
private theorem box13257_9_gram15_right_eq : splitChild? row13257Orientation.signs box13257_9_gram11_right 0 0 3 4 (69685450903131) true = box13257_9_gram15_right := by decide +kernel

private def box13257_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_9_gram15_left.bind (run row13257Orientation.signs 7 0x6194967461746173974163749143))).map Grid.toRows)
private def box13257_9_gram16_run0 : Option (Grid 12) := box13257_9_gram16_run0Rows.map Grid.ofRows
private theorem box13257_9_gram16_run0_eq : (box13257_9_gram15_left.bind (run row13257Orientation.signs 7 0x6194967461746173974163749143)) = box13257_9_gram16_run0 := by decide +kernel

private theorem box13257_9_gram16_run : box13257_9_gram15_left.bind (run row13257Orientation.signs 7 0x6194967461746173974163749143) = box13257_9_gram16_run0 :=
  box13257_9_gram16_run0_eq

def box13257_9_gram16 : Tree 12 := .close 7 0x6194967461746173974163749143
private theorem box13257_9_gram16_checked : box13257_9_gram16.checkToFrom row13257Orientation.signs (fun _ => false) box13257_9_gram15_left = true :=
  Tree.checkToFrom_close_eq box13257_9_gram16_run (by decide +kernel)

private def box13257_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_9_gram15_right.bind (run row13257Orientation.signs 11 0x40766074706470846084867487648740864084934031))).map Grid.toRows)
private def box13257_9_gram17_run0 : Option (Grid 12) := box13257_9_gram17_run0Rows.map Grid.ofRows
private theorem box13257_9_gram17_run0_eq : (box13257_9_gram15_right.bind (run row13257Orientation.signs 11 0x40766074706470846084867487648740864084934031)) = box13257_9_gram17_run0 := by decide +kernel

private theorem box13257_9_gram17_run : box13257_9_gram15_right.bind (run row13257Orientation.signs 11 0x40766074706470846084867487648740864084934031) = box13257_9_gram17_run0 :=
  box13257_9_gram17_run0_eq

def box13257_9_gram17 : Tree 12 := .close 11 0x40766074706470846084867487648740864084934031
private theorem box13257_9_gram17_checked : box13257_9_gram17.checkToFrom row13257Orientation.signs (fun _ => false) box13257_9_gram15_right = true :=
  Tree.checkToFrom_close_eq box13257_9_gram17_run (by decide +kernel)

def box13257_9_gram15 : Tree 12 := .split 0 0x0 3 4 (69685450903131) box13257_9_gram16 box13257_9_gram17
private theorem box13257_9_gram15_checked : box13257_9_gram15.checkToFrom row13257Orientation.signs (fun _ => false) box13257_9_gram11_right = true :=
  Tree.checkToFrom_split_eq box13257_9_gram15_run box13257_9_gram15_left_eq box13257_9_gram15_right_eq box13257_9_gram16_checked box13257_9_gram17_checked

def box13257_9_gram11 : Tree 12 := .split 0 0x0 3 9 (161990188302143) box13257_9_gram12 box13257_9_gram15
private theorem box13257_9_gram11_checked : box13257_9_gram11.checkToFrom row13257Orientation.signs (fun _ => false) box13257_9_gram10_left = true :=
  Tree.checkToFrom_split_eq box13257_9_gram11_run box13257_9_gram11_left_eq box13257_9_gram11_right_eq box13257_9_gram12_checked box13257_9_gram15_checked

private def box13257_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_9_gram10_right.bind (run row13257Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13257_9_gram18_run0 : Option (Grid 12) := box13257_9_gram18_run0Rows.map Grid.ofRows
private theorem box13257_9_gram18_run0_eq : (box13257_9_gram10_right.bind (run row13257Orientation.signs 1 0x3041)) = box13257_9_gram18_run0 := by decide +kernel

private theorem box13257_9_gram18_run : box13257_9_gram10_right.bind (run row13257Orientation.signs 1 0x3041) = box13257_9_gram18_run0 :=
  box13257_9_gram18_run0_eq

def box13257_9_gram18 : Tree 12 := .close 1 0x3041
private theorem box13257_9_gram18_checked : box13257_9_gram18.checkToFrom row13257Orientation.signs (fun _ => false) box13257_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box13257_9_gram18_run (by decide +kernel)

def box13257_9_gram10 : Tree 12 := .split 0 0x0 3 4 (114965182942012) box13257_9_gram11 box13257_9_gram18
private theorem box13257_9_gram10_checked : box13257_9_gram10.checkToFrom row13257Orientation.signs (fun _ => false) box13257_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box13257_9_gram10_run box13257_9_gram10_left_eq box13257_9_gram10_right_eq box13257_9_gram11_checked box13257_9_gram18_checked

def box13257_9_gram0 : Tree 12 := .split 4 0x86a597b461a4b674 3 9 (116128698489512) box13257_9_gram1 box13257_9_gram10
private theorem box13257_9_gram0_checked : box13257_9_gram0.checkToFrom row13257Orientation.signs (fun _ => false) box13257_9_start = true :=
  Tree.checkToFrom_split_eq box13257_9_gram0_run box13257_9_gram0_left_eq box13257_9_gram0_right_eq box13257_9_gram1_checked box13257_9_gram10_checked

def box13257_9 : CoherenceTree 12 := .box box13257_9_gram0

theorem box13257_9_checked : box13257_9.withAngles row13257Pattern row13257Orientation.signs row13257Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13257Pattern) (s := row13257Orientation.signs) (cuts := row13257Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box13257_9_gram0)
    box13257_9_start_eq box13257_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
