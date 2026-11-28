module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27129Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27129Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27129 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27129_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27129Pattern row27129Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box27129_10_start : Option (Grid 12) := box27129_10_startRows.map Grid.ofRows
private theorem box27129_10_start_eq : (some (angleStart row27129Pattern row27129Cuts (207482242207841, 207851678114774))) = box27129_10_start := by decide +kernel

private def box27129_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_10_start.bind (run row27129Orientation.signs 10 0x321021303210649554a350a3a043549190419031))).map Grid.toRows)
private def box27129_10_gram0_run0 : Option (Grid 12) := box27129_10_gram0_run0Rows.map Grid.ofRows
private theorem box27129_10_gram0_run0_eq : (box27129_10_start.bind (run row27129Orientation.signs 10 0x321021303210649554a350a3a043549190419031)) = box27129_10_gram0_run0 := by decide +kernel

private theorem box27129_10_gram0_run : box27129_10_start.bind (run row27129Orientation.signs 10 0x321021303210649554a350a3a043549190419031) = box27129_10_gram0_run0 :=
  box27129_10_gram0_run0_eq

private def box27129_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_10_gram0_run0 0 0 0 6 (116128698489512) false).map Grid.toRows)
private def box27129_10_gram0_left : Option (Grid 12) := box27129_10_gram0_leftRows.map Grid.ofRows
private theorem box27129_10_gram0_left_eq : splitChild? row27129Orientation.signs box27129_10_gram0_run0 0 0 0 6 (116128698489512) false = box27129_10_gram0_left := by decide +kernel

private def box27129_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_10_gram0_run0 0 0 0 6 (116128698489512) true).map Grid.toRows)
private def box27129_10_gram0_right : Option (Grid 12) := box27129_10_gram0_rightRows.map Grid.ofRows
private theorem box27129_10_gram0_right_eq : splitChild? row27129Orientation.signs box27129_10_gram0_run0 0 0 0 6 (116128698489512) true = box27129_10_gram0_right := by decide +kernel

private theorem box27129_10_gram1_run : box27129_10_gram0_left.bind (run row27129Orientation.signs 0 0x0) = box27129_10_gram0_left :=
  run_from_zero row27129Orientation.signs 0 box27129_10_gram0_left

private def box27129_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_10_gram0_left 0 0 4 6 (-126746536451952) false).map Grid.toRows)
private def box27129_10_gram1_left : Option (Grid 12) := box27129_10_gram1_leftRows.map Grid.ofRows
private theorem box27129_10_gram1_left_eq : splitChild? row27129Orientation.signs box27129_10_gram0_left 0 0 4 6 (-126746536451952) false = box27129_10_gram1_left := by decide +kernel

private def box27129_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_10_gram0_left 0 0 4 6 (-126746536451952) true).map Grid.toRows)
private def box27129_10_gram1_right : Option (Grid 12) := box27129_10_gram1_rightRows.map Grid.ofRows
private theorem box27129_10_gram1_right_eq : splitChild? row27129Orientation.signs box27129_10_gram0_left 0 0 4 6 (-126746536451952) true = box27129_10_gram1_right := by decide +kernel

private theorem box27129_10_gram2_run : box27129_10_gram1_left.bind (run row27129Orientation.signs 0 0x0) = box27129_10_gram1_left :=
  run_from_zero row27129Orientation.signs 0 box27129_10_gram1_left

private def box27129_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_10_gram1_left 0 0 0 6 (70267208676881) false).map Grid.toRows)
private def box27129_10_gram2_left : Option (Grid 12) := box27129_10_gram2_leftRows.map Grid.ofRows
private theorem box27129_10_gram2_left_eq : splitChild? row27129Orientation.signs box27129_10_gram1_left 0 0 0 6 (70267208676881) false = box27129_10_gram2_left := by decide +kernel

private def box27129_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_10_gram1_left 0 0 0 6 (70267208676881) true).map Grid.toRows)
private def box27129_10_gram2_right : Option (Grid 12) := box27129_10_gram2_rightRows.map Grid.ofRows
private theorem box27129_10_gram2_right_eq : splitChild? row27129Orientation.signs box27129_10_gram1_left 0 0 0 6 (70267208676881) true = box27129_10_gram2_right := by decide +kernel

private theorem box27129_10_gram3_run : box27129_10_gram2_left.bind (run row27129Orientation.signs 0 0x0) = box27129_10_gram2_left :=
  run_from_zero row27129Orientation.signs 0 box27129_10_gram2_left

private def box27129_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_10_gram2_left 0 0 4 6 (-167299107283363) false).map Grid.toRows)
private def box27129_10_gram3_left : Option (Grid 12) := box27129_10_gram3_leftRows.map Grid.ofRows
private theorem box27129_10_gram3_left_eq : splitChild? row27129Orientation.signs box27129_10_gram2_left 0 0 4 6 (-167299107283363) false = box27129_10_gram3_left := by decide +kernel

private def box27129_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_10_gram2_left 0 0 4 6 (-167299107283363) true).map Grid.toRows)
private def box27129_10_gram3_right : Option (Grid 12) := box27129_10_gram3_rightRows.map Grid.ofRows
private theorem box27129_10_gram3_right_eq : splitChild? row27129Orientation.signs box27129_10_gram2_left 0 0 4 6 (-167299107283363) true = box27129_10_gram3_right := by decide +kernel

private def box27129_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_10_gram3_left.bind (run row27129Orientation.signs 5 0x60a4a094a964a0649064))).map Grid.toRows)
private def box27129_10_gram4_run0 : Option (Grid 12) := box27129_10_gram4_run0Rows.map Grid.ofRows
private theorem box27129_10_gram4_run0_eq : (box27129_10_gram3_left.bind (run row27129Orientation.signs 5 0x60a4a094a964a0649064)) = box27129_10_gram4_run0 := by decide +kernel

private theorem box27129_10_gram4_run : box27129_10_gram3_left.bind (run row27129Orientation.signs 5 0x60a4a094a964a0649064) = box27129_10_gram4_run0 :=
  box27129_10_gram4_run0_eq

def box27129_10_gram4 : Tree 12 := .close 5 0x60a4a094a964a0649064
private theorem box27129_10_gram4_checked : box27129_10_gram4.checkToFrom row27129Orientation.signs (fun _ => false) box27129_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box27129_10_gram4_run (by decide +kernel)

private def box27129_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_10_gram3_right.bind (run row27129Orientation.signs 3 0x506450415460))).map Grid.toRows)
private def box27129_10_gram5_run0 : Option (Grid 12) := box27129_10_gram5_run0Rows.map Grid.ofRows
private theorem box27129_10_gram5_run0_eq : (box27129_10_gram3_right.bind (run row27129Orientation.signs 3 0x506450415460)) = box27129_10_gram5_run0 := by decide +kernel

private theorem box27129_10_gram5_run : box27129_10_gram3_right.bind (run row27129Orientation.signs 3 0x506450415460) = box27129_10_gram5_run0 :=
  box27129_10_gram5_run0_eq

def box27129_10_gram5 : Tree 12 := .close 3 0x506450415460
private theorem box27129_10_gram5_checked : box27129_10_gram5.checkToFrom row27129Orientation.signs (fun _ => false) box27129_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box27129_10_gram5_run (by decide +kernel)

def box27129_10_gram3 : Tree 12 := .split 0 0x0 4 6 (-167299107283363) box27129_10_gram4 box27129_10_gram5
private theorem box27129_10_gram3_checked : box27129_10_gram3.checkToFrom row27129Orientation.signs (fun _ => false) box27129_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box27129_10_gram3_run box27129_10_gram3_left_eq box27129_10_gram3_right_eq box27129_10_gram4_checked box27129_10_gram5_checked

private theorem box27129_10_gram6_run : box27129_10_gram2_right.bind (run row27129Orientation.signs 0 0x0) = box27129_10_gram2_right :=
  run_from_zero row27129Orientation.signs 0 box27129_10_gram2_right

private def box27129_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_10_gram2_right 0 0 4 6 (-167299107283363) false).map Grid.toRows)
private def box27129_10_gram6_left : Option (Grid 12) := box27129_10_gram6_leftRows.map Grid.ofRows
private theorem box27129_10_gram6_left_eq : splitChild? row27129Orientation.signs box27129_10_gram2_right 0 0 4 6 (-167299107283363) false = box27129_10_gram6_left := by decide +kernel

private def box27129_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_10_gram2_right 0 0 4 6 (-167299107283363) true).map Grid.toRows)
private def box27129_10_gram6_right : Option (Grid 12) := box27129_10_gram6_rightRows.map Grid.ofRows
private theorem box27129_10_gram6_right_eq : splitChild? row27129Orientation.signs box27129_10_gram2_right 0 0 4 6 (-167299107283363) true = box27129_10_gram6_right := by decide +kernel

private def box27129_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_10_gram6_left.bind (run row27129Orientation.signs 1 0xa964))).map Grid.toRows)
private def box27129_10_gram7_run0 : Option (Grid 12) := box27129_10_gram7_run0Rows.map Grid.ofRows
private theorem box27129_10_gram7_run0_eq : (box27129_10_gram6_left.bind (run row27129Orientation.signs 1 0xa964)) = box27129_10_gram7_run0 := by decide +kernel

private theorem box27129_10_gram7_run : box27129_10_gram6_left.bind (run row27129Orientation.signs 1 0xa964) = box27129_10_gram7_run0 :=
  box27129_10_gram7_run0_eq

private def box27129_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_10_gram7_run0 0 0 0 6 (93197953583196) false).map Grid.toRows)
private def box27129_10_gram7_left : Option (Grid 12) := box27129_10_gram7_leftRows.map Grid.ofRows
private theorem box27129_10_gram7_left_eq : splitChild? row27129Orientation.signs box27129_10_gram7_run0 0 0 0 6 (93197953583196) false = box27129_10_gram7_left := by decide +kernel

private def box27129_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_10_gram7_run0 0 0 0 6 (93197953583196) true).map Grid.toRows)
private def box27129_10_gram7_right : Option (Grid 12) := box27129_10_gram7_rightRows.map Grid.ofRows
private theorem box27129_10_gram7_right_eq : splitChild? row27129Orientation.signs box27129_10_gram7_run0 0 0 0 6 (93197953583196) true = box27129_10_gram7_right := by decide +kernel

private def box27129_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_10_gram7_left.bind (run row27129Orientation.signs 4 0x40a6a096a0649064))).map Grid.toRows)
private def box27129_10_gram8_run0 : Option (Grid 12) := box27129_10_gram8_run0Rows.map Grid.ofRows
private theorem box27129_10_gram8_run0_eq : (box27129_10_gram7_left.bind (run row27129Orientation.signs 4 0x40a6a096a0649064)) = box27129_10_gram8_run0 := by decide +kernel

private theorem box27129_10_gram8_run : box27129_10_gram7_left.bind (run row27129Orientation.signs 4 0x40a6a096a0649064) = box27129_10_gram8_run0 :=
  box27129_10_gram8_run0_eq

def box27129_10_gram8 : Tree 12 := .close 4 0x40a6a096a0649064
private theorem box27129_10_gram8_checked : box27129_10_gram8.checkToFrom row27129Orientation.signs (fun _ => false) box27129_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box27129_10_gram8_run (by decide +kernel)

private def box27129_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_10_gram7_right.bind (run row27129Orientation.signs 3 0x906161406120))).map Grid.toRows)
private def box27129_10_gram9_run0 : Option (Grid 12) := box27129_10_gram9_run0Rows.map Grid.ofRows
private theorem box27129_10_gram9_run0_eq : (box27129_10_gram7_right.bind (run row27129Orientation.signs 3 0x906161406120)) = box27129_10_gram9_run0 := by decide +kernel

private theorem box27129_10_gram9_run : box27129_10_gram7_right.bind (run row27129Orientation.signs 3 0x906161406120) = box27129_10_gram9_run0 :=
  box27129_10_gram9_run0_eq

private def box27129_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_10_gram9_run0 0 0 4 6 (-187575392699069) false).map Grid.toRows)
private def box27129_10_gram9_left : Option (Grid 12) := box27129_10_gram9_leftRows.map Grid.ofRows
private theorem box27129_10_gram9_left_eq : splitChild? row27129Orientation.signs box27129_10_gram9_run0 0 0 4 6 (-187575392699069) false = box27129_10_gram9_left := by decide +kernel

private def box27129_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_10_gram9_run0 0 0 4 6 (-187575392699069) true).map Grid.toRows)
private def box27129_10_gram9_right : Option (Grid 12) := box27129_10_gram9_rightRows.map Grid.ofRows
private theorem box27129_10_gram9_right_eq : splitChild? row27129Orientation.signs box27129_10_gram9_run0 0 0 4 6 (-187575392699069) true = box27129_10_gram9_right := by decide +kernel

private def box27129_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_10_gram9_left.bind (run row27129Orientation.signs 3 0x639493a4a964))).map Grid.toRows)
private def box27129_10_gram10_run0 : Option (Grid 12) := box27129_10_gram10_run0Rows.map Grid.ofRows
private theorem box27129_10_gram10_run0_eq : (box27129_10_gram9_left.bind (run row27129Orientation.signs 3 0x639493a4a964)) = box27129_10_gram10_run0 := by decide +kernel

private theorem box27129_10_gram10_run : box27129_10_gram9_left.bind (run row27129Orientation.signs 3 0x639493a4a964) = box27129_10_gram10_run0 :=
  box27129_10_gram10_run0_eq

private def box27129_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_10_gram10_run0 0 0 0 6 (104663326036354) false).map Grid.toRows)
private def box27129_10_gram10_left : Option (Grid 12) := box27129_10_gram10_leftRows.map Grid.ofRows
private theorem box27129_10_gram10_left_eq : splitChild? row27129Orientation.signs box27129_10_gram10_run0 0 0 0 6 (104663326036354) false = box27129_10_gram10_left := by decide +kernel

private def box27129_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_10_gram10_run0 0 0 0 6 (104663326036354) true).map Grid.toRows)
private def box27129_10_gram10_right : Option (Grid 12) := box27129_10_gram10_rightRows.map Grid.ofRows
private theorem box27129_10_gram10_right_eq : splitChild? row27129Orientation.signs box27129_10_gram10_run0 0 0 0 6 (104663326036354) true = box27129_10_gram10_right := by decide +kernel

private def box27129_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_10_gram10_left.bind (run row27129Orientation.signs 3 0x316061406310))).map Grid.toRows)
private def box27129_10_gram11_run0 : Option (Grid 12) := box27129_10_gram11_run0Rows.map Grid.ofRows
private theorem box27129_10_gram11_run0_eq : (box27129_10_gram10_left.bind (run row27129Orientation.signs 3 0x316061406310)) = box27129_10_gram11_run0 := by decide +kernel

private theorem box27129_10_gram11_run : box27129_10_gram10_left.bind (run row27129Orientation.signs 3 0x316061406310) = box27129_10_gram11_run0 :=
  box27129_10_gram11_run0_eq

def box27129_10_gram11 : Tree 12 := .close 3 0x316061406310
private theorem box27129_10_gram11_checked : box27129_10_gram11.checkToFrom row27129Orientation.signs (fun _ => false) box27129_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box27129_10_gram11_run (by decide +kernel)

private def box27129_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_10_gram10_right.bind (run row27129Orientation.signs 9 0xa064a053a062a29192615061216061406120))).map Grid.toRows)
private def box27129_10_gram12_run0 : Option (Grid 12) := box27129_10_gram12_run0Rows.map Grid.ofRows
private theorem box27129_10_gram12_run0_eq : (box27129_10_gram10_right.bind (run row27129Orientation.signs 9 0xa064a053a062a29192615061216061406120)) = box27129_10_gram12_run0 := by decide +kernel

private theorem box27129_10_gram12_run : box27129_10_gram10_right.bind (run row27129Orientation.signs 9 0xa064a053a062a29192615061216061406120) = box27129_10_gram12_run0 :=
  box27129_10_gram12_run0_eq

def box27129_10_gram12 : Tree 12 := .close 9 0xa064a053a062a29192615061216061406120
private theorem box27129_10_gram12_checked : box27129_10_gram12.checkToFrom row27129Orientation.signs (fun _ => false) box27129_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box27129_10_gram12_run (by decide +kernel)

def box27129_10_gram10 : Tree 12 := .split 3 0x639493a4a964 0 6 (104663326036354) box27129_10_gram11 box27129_10_gram12
private theorem box27129_10_gram10_checked : box27129_10_gram10.checkToFrom row27129Orientation.signs (fun _ => false) box27129_10_gram9_left = true :=
  Tree.checkToFrom_split_eq box27129_10_gram10_run box27129_10_gram10_left_eq box27129_10_gram10_right_eq box27129_10_gram11_checked box27129_10_gram12_checked

private def box27129_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_10_gram9_right.bind (run row27129Orientation.signs 2 0x60949064))).map Grid.toRows)
private def box27129_10_gram13_run0 : Option (Grid 12) := box27129_10_gram13_run0Rows.map Grid.ofRows
private theorem box27129_10_gram13_run0_eq : (box27129_10_gram9_right.bind (run row27129Orientation.signs 2 0x60949064)) = box27129_10_gram13_run0 := by decide +kernel

private theorem box27129_10_gram13_run : box27129_10_gram9_right.bind (run row27129Orientation.signs 2 0x60949064) = box27129_10_gram13_run0 :=
  box27129_10_gram13_run0_eq

def box27129_10_gram13 : Tree 12 := .close 2 0x60949064
private theorem box27129_10_gram13_checked : box27129_10_gram13.checkToFrom row27129Orientation.signs (fun _ => false) box27129_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box27129_10_gram13_run (by decide +kernel)

def box27129_10_gram9 : Tree 12 := .split 3 0x906161406120 4 6 (-187575392699069) box27129_10_gram10 box27129_10_gram13
private theorem box27129_10_gram9_checked : box27129_10_gram9.checkToFrom row27129Orientation.signs (fun _ => false) box27129_10_gram7_right = true :=
  Tree.checkToFrom_split_eq box27129_10_gram9_run box27129_10_gram9_left_eq box27129_10_gram9_right_eq box27129_10_gram10_checked box27129_10_gram13_checked

def box27129_10_gram7 : Tree 12 := .split 1 0xa964 0 6 (93197953583196) box27129_10_gram8 box27129_10_gram9
private theorem box27129_10_gram7_checked : box27129_10_gram7.checkToFrom row27129Orientation.signs (fun _ => false) box27129_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box27129_10_gram7_run box27129_10_gram7_left_eq box27129_10_gram7_right_eq box27129_10_gram8_checked box27129_10_gram9_checked

private def box27129_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_10_gram6_right.bind (run row27129Orientation.signs 4 0xa096a964a0649064))).map Grid.toRows)
private def box27129_10_gram14_run0 : Option (Grid 12) := box27129_10_gram14_run0Rows.map Grid.ofRows
private theorem box27129_10_gram14_run0_eq : (box27129_10_gram6_right.bind (run row27129Orientation.signs 4 0xa096a964a0649064)) = box27129_10_gram14_run0 := by decide +kernel

private theorem box27129_10_gram14_run : box27129_10_gram6_right.bind (run row27129Orientation.signs 4 0xa096a964a0649064) = box27129_10_gram14_run0 :=
  box27129_10_gram14_run0_eq

def box27129_10_gram14 : Tree 12 := .close 4 0xa096a964a0649064
private theorem box27129_10_gram14_checked : box27129_10_gram14.checkToFrom row27129Orientation.signs (fun _ => false) box27129_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box27129_10_gram14_run (by decide +kernel)

def box27129_10_gram6 : Tree 12 := .split 0 0x0 4 6 (-167299107283363) box27129_10_gram7 box27129_10_gram14
private theorem box27129_10_gram6_checked : box27129_10_gram6.checkToFrom row27129Orientation.signs (fun _ => false) box27129_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box27129_10_gram6_run box27129_10_gram6_left_eq box27129_10_gram6_right_eq box27129_10_gram7_checked box27129_10_gram14_checked

def box27129_10_gram2 : Tree 12 := .split 0 0x0 0 6 (70267208676881) box27129_10_gram3 box27129_10_gram6
private theorem box27129_10_gram2_checked : box27129_10_gram2.checkToFrom row27129Orientation.signs (fun _ => false) box27129_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box27129_10_gram2_run box27129_10_gram2_left_eq box27129_10_gram2_right_eq box27129_10_gram3_checked box27129_10_gram6_checked

private def box27129_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_10_gram1_right.bind (run row27129Orientation.signs 11 0x912092a690a690a46054504154105496a096a9645064))).map Grid.toRows)
private def box27129_10_gram15_run0 : Option (Grid 12) := box27129_10_gram15_run0Rows.map Grid.ofRows
private theorem box27129_10_gram15_run0_eq : (box27129_10_gram1_right.bind (run row27129Orientation.signs 11 0x912092a690a690a46054504154105496a096a9645064)) = box27129_10_gram15_run0 := by decide +kernel

private theorem box27129_10_gram15_run : box27129_10_gram1_right.bind (run row27129Orientation.signs 11 0x912092a690a690a46054504154105496a096a9645064) = box27129_10_gram15_run0 :=
  box27129_10_gram15_run0_eq

def box27129_10_gram15 : Tree 12 := .close 11 0x912092a690a690a46054504154105496a096a9645064
private theorem box27129_10_gram15_checked : box27129_10_gram15.checkToFrom row27129Orientation.signs (fun _ => false) box27129_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box27129_10_gram15_run (by decide +kernel)

def box27129_10_gram1 : Tree 12 := .split 0 0x0 4 6 (-126746536451952) box27129_10_gram2 box27129_10_gram15
private theorem box27129_10_gram1_checked : box27129_10_gram1.checkToFrom row27129Orientation.signs (fun _ => false) box27129_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box27129_10_gram1_run box27129_10_gram1_left_eq box27129_10_gram1_right_eq box27129_10_gram2_checked box27129_10_gram15_checked

private def box27129_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_10_gram0_right.bind (run row27129Orientation.signs 12 0x619595616195956161959561619595616195956161956120))).map Grid.toRows)
private def box27129_10_gram16_run0 : Option (Grid 12) := box27129_10_gram16_run0Rows.map Grid.ofRows
private theorem box27129_10_gram16_run0_eq : (box27129_10_gram0_right.bind (run row27129Orientation.signs 12 0x619595616195956161959561619595616195956161956120)) = box27129_10_gram16_run0 := by decide +kernel

private theorem box27129_10_gram16_run : box27129_10_gram0_right.bind (run row27129Orientation.signs 12 0x619595616195956161959561619595616195956161956120) = box27129_10_gram16_run0 :=
  box27129_10_gram16_run0_eq

private def box27129_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_10_gram16_run0 0 0 4 6 (-126746536451952) false).map Grid.toRows)
private def box27129_10_gram16_left : Option (Grid 12) := box27129_10_gram16_leftRows.map Grid.ofRows
private theorem box27129_10_gram16_left_eq : splitChild? row27129Orientation.signs box27129_10_gram16_run0 0 0 4 6 (-126746536451952) false = box27129_10_gram16_left := by decide +kernel

private def box27129_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_10_gram16_run0 0 0 4 6 (-126746536451952) true).map Grid.toRows)
private def box27129_10_gram16_right : Option (Grid 12) := box27129_10_gram16_rightRows.map Grid.ofRows
private theorem box27129_10_gram16_right_eq : splitChild? row27129Orientation.signs box27129_10_gram16_run0 0 0 4 6 (-126746536451952) true = box27129_10_gram16_right := by decide +kernel

private theorem box27129_10_gram17_run : box27129_10_gram16_left.bind (run row27129Orientation.signs 0 0x0) = box27129_10_gram16_left :=
  run_from_zero row27129Orientation.signs 0 box27129_10_gram16_left

private def box27129_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_10_gram16_left 0 0 0 6 (161990188302143) false).map Grid.toRows)
private def box27129_10_gram17_left : Option (Grid 12) := box27129_10_gram17_leftRows.map Grid.ofRows
private theorem box27129_10_gram17_left_eq : splitChild? row27129Orientation.signs box27129_10_gram16_left 0 0 0 6 (161990188302143) false = box27129_10_gram17_left := by decide +kernel

private def box27129_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_10_gram16_left 0 0 0 6 (161990188302143) true).map Grid.toRows)
private def box27129_10_gram17_right : Option (Grid 12) := box27129_10_gram17_rightRows.map Grid.ofRows
private theorem box27129_10_gram17_right_eq : splitChild? row27129Orientation.signs box27129_10_gram16_left 0 0 0 6 (161990188302143) true = box27129_10_gram17_right := by decide +kernel

private theorem box27129_10_gram18_run : box27129_10_gram17_left.bind (run row27129Orientation.signs 0 0x0) = box27129_10_gram17_left :=
  run_from_zero row27129Orientation.signs 0 box27129_10_gram17_left

private def box27129_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_10_gram17_left 0 0 4 6 (-167299107283363) false).map Grid.toRows)
private def box27129_10_gram18_left : Option (Grid 12) := box27129_10_gram18_leftRows.map Grid.ofRows
private theorem box27129_10_gram18_left_eq : splitChild? row27129Orientation.signs box27129_10_gram17_left 0 0 4 6 (-167299107283363) false = box27129_10_gram18_left := by decide +kernel

private def box27129_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_10_gram17_left 0 0 4 6 (-167299107283363) true).map Grid.toRows)
private def box27129_10_gram18_right : Option (Grid 12) := box27129_10_gram18_rightRows.map Grid.ofRows
private theorem box27129_10_gram18_right_eq : splitChild? row27129Orientation.signs box27129_10_gram17_left 0 0 4 6 (-167299107283363) true = box27129_10_gram18_right := by decide +kernel

private def box27129_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_10_gram18_left.bind (run row27129Orientation.signs 2 0xa194a964))).map Grid.toRows)
private def box27129_10_gram19_run0 : Option (Grid 12) := box27129_10_gram19_run0Rows.map Grid.ofRows
private theorem box27129_10_gram19_run0_eq : (box27129_10_gram18_left.bind (run row27129Orientation.signs 2 0xa194a964)) = box27129_10_gram19_run0 := by decide +kernel

private theorem box27129_10_gram19_run : box27129_10_gram18_left.bind (run row27129Orientation.signs 2 0xa194a964) = box27129_10_gram19_run0 :=
  box27129_10_gram19_run0_eq

private def box27129_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_10_gram19_run0 0 0 0 6 (139059443395827) false).map Grid.toRows)
private def box27129_10_gram19_left : Option (Grid 12) := box27129_10_gram19_leftRows.map Grid.ofRows
private theorem box27129_10_gram19_left_eq : splitChild? row27129Orientation.signs box27129_10_gram19_run0 0 0 0 6 (139059443395827) false = box27129_10_gram19_left := by decide +kernel

private def box27129_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_10_gram19_run0 0 0 0 6 (139059443395827) true).map Grid.toRows)
private def box27129_10_gram19_right : Option (Grid 12) := box27129_10_gram19_rightRows.map Grid.ofRows
private theorem box27129_10_gram19_right_eq : splitChild? row27129Orientation.signs box27129_10_gram19_run0 0 0 0 6 (139059443395827) true = box27129_10_gram19_right := by decide +kernel

private def box27129_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_10_gram19_left.bind (run row27129Orientation.signs 32 0x21877165615275428291926152617621652121404230321052a742a671a561a43294a2537542926152615341324142319821932154a0a1402140a1305410521042a650a3a062a290a06242313210a2964296a05392619061506121606140))).map Grid.toRows)
private def box27129_10_gram20_run0 : Option (Grid 12) := box27129_10_gram20_run0Rows.map Grid.ofRows
private theorem box27129_10_gram20_run0_eq : (box27129_10_gram19_left.bind (run row27129Orientation.signs 32 0x21877165615275428291926152617621652121404230321052a742a671a561a43294a2537542926152615341324142319821932154a0a1402140a1305410521042a650a3a062a290a06242313210a2964296a05392619061506121606140)) = box27129_10_gram20_run0 := by decide +kernel

private def box27129_10_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_10_gram20_run0.bind (run row27129Orientation.signs 15 0x21877165615275428291926152617621652121404230321052a742a671a5))).map Grid.toRows)
private def box27129_10_gram20_run32 : Option (Grid 12) := box27129_10_gram20_run32Rows.map Grid.ofRows
private theorem box27129_10_gram20_run32_eq : (box27129_10_gram20_run0.bind (run row27129Orientation.signs 15 0x21877165615275428291926152617621652121404230321052a742a671a5)) = box27129_10_gram20_run32 := by decide +kernel

private theorem box27129_10_gram20_run : box27129_10_gram19_left.bind (run row27129Orientation.signs 47 0x21877165615275428291926152617621652121404230321052a742a671a561a43294a2537542926152615341324142319821932154a0a1402140a1305410521042a650a3a062a290a06242313210a2964296a05392619061506121606140) = box27129_10_gram20_run32 :=
  run_from_eq row27129Orientation.signs 32 15 0x21877165615275428291926152617621652121404230321052a742a671a561a43294a2537542926152615341324142319821932154a0a1402140a1305410521042a650a3a062a290a06242313210a2964296a05392619061506121606140 box27129_10_gram20_run0_eq (box27129_10_gram20_run32_eq)

def box27129_10_gram20 : Tree 12 := .close 47 0x21877165615275428291926152617621652121404230321052a742a671a561a43294a2537542926152615341324142319821932154a0a1402140a1305410521042a650a3a062a290a06242313210a2964296a05392619061506121606140
private theorem box27129_10_gram20_checked : box27129_10_gram20.checkToFrom row27129Orientation.signs (fun _ => false) box27129_10_gram19_left = true :=
  Tree.checkToFrom_close_eq box27129_10_gram20_run (by decide +kernel)

private def box27129_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_10_gram19_right.bind (run row27129Orientation.signs 32 0x8053804350438572847254728072506274527542853282918561926152615341423198218621652154a0324021404230321082a752a742a632a670a550a46394a06286919821a290429021907540934093106310a053a06290627062a2918291a96154619261906150614260216061406120))).map Grid.toRows)
private def box27129_10_gram21_run0 : Option (Grid 12) := box27129_10_gram21_run0Rows.map Grid.ofRows
private theorem box27129_10_gram21_run0_eq : (box27129_10_gram19_right.bind (run row27129Orientation.signs 32 0x8053804350438572847254728072506274527542853282918561926152615341423198218621652154a0324021404230321082a752a742a632a670a550a46394a06286919821a290429021907540934093106310a053a06290627062a2918291a96154619261906150614260216061406120)) = box27129_10_gram21_run0 := by decide +kernel

private def box27129_10_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_10_gram21_run0.bind (run row27129Orientation.signs 25 0x8053804350438572847254728072506274527542853282918561926152615341423198218621652154a03240214042303210))).map Grid.toRows)
private def box27129_10_gram21_run32 : Option (Grid 12) := box27129_10_gram21_run32Rows.map Grid.ofRows
private theorem box27129_10_gram21_run32_eq : (box27129_10_gram21_run0.bind (run row27129Orientation.signs 25 0x8053804350438572847254728072506274527542853282918561926152615341423198218621652154a03240214042303210)) = box27129_10_gram21_run32 := by decide +kernel

private theorem box27129_10_gram21_run : box27129_10_gram19_right.bind (run row27129Orientation.signs 57 0x8053804350438572847254728072506274527542853282918561926152615341423198218621652154a0324021404230321082a752a742a632a670a550a46394a06286919821a290429021907540934093106310a053a06290627062a2918291a96154619261906150614260216061406120) = box27129_10_gram21_run32 :=
  run_from_eq row27129Orientation.signs 32 25 0x8053804350438572847254728072506274527542853282918561926152615341423198218621652154a0324021404230321082a752a742a632a670a550a46394a06286919821a290429021907540934093106310a053a06290627062a2918291a96154619261906150614260216061406120 box27129_10_gram21_run0_eq (box27129_10_gram21_run32_eq)

def box27129_10_gram21 : Tree 12 := .close 57 0x8053804350438572847254728072506274527542853282918561926152615341423198218621652154a0324021404230321082a752a742a632a670a550a46394a06286919821a290429021907540934093106310a053a06290627062a2918291a96154619261906150614260216061406120
private theorem box27129_10_gram21_checked : box27129_10_gram21.checkToFrom row27129Orientation.signs (fun _ => false) box27129_10_gram19_right = true :=
  Tree.checkToFrom_close_eq box27129_10_gram21_run (by decide +kernel)

def box27129_10_gram19 : Tree 12 := .split 2 0xa194a964 0 6 (139059443395827) box27129_10_gram20 box27129_10_gram21
private theorem box27129_10_gram19_checked : box27129_10_gram19.checkToFrom row27129Orientation.signs (fun _ => false) box27129_10_gram18_left = true :=
  Tree.checkToFrom_split_eq box27129_10_gram19_run box27129_10_gram19_left_eq box27129_10_gram19_right_eq box27129_10_gram20_checked box27129_10_gram21_checked

private def box27129_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_10_gram18_right.bind (run row27129Orientation.signs 1 0xa964))).map Grid.toRows)
private def box27129_10_gram22_run0 : Option (Grid 12) := box27129_10_gram22_run0Rows.map Grid.ofRows
private theorem box27129_10_gram22_run0_eq : (box27129_10_gram18_right.bind (run row27129Orientation.signs 1 0xa964)) = box27129_10_gram22_run0 := by decide +kernel

private theorem box27129_10_gram22_run : box27129_10_gram18_right.bind (run row27129Orientation.signs 1 0xa964) = box27129_10_gram22_run0 :=
  box27129_10_gram22_run0_eq

private def box27129_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_10_gram22_run0 0 0 0 6 (139059443395827) false).map Grid.toRows)
private def box27129_10_gram22_left : Option (Grid 12) := box27129_10_gram22_leftRows.map Grid.ofRows
private theorem box27129_10_gram22_left_eq : splitChild? row27129Orientation.signs box27129_10_gram22_run0 0 0 0 6 (139059443395827) false = box27129_10_gram22_left := by decide +kernel

private def box27129_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_10_gram22_run0 0 0 0 6 (139059443395827) true).map Grid.toRows)
private def box27129_10_gram22_right : Option (Grid 12) := box27129_10_gram22_rightRows.map Grid.ofRows
private theorem box27129_10_gram22_right_eq : splitChild? row27129Orientation.signs box27129_10_gram22_run0 0 0 0 6 (139059443395827) true = box27129_10_gram22_right := by decide +kernel

private def box27129_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_10_gram22_left.bind (run row27129Orientation.signs 26 0xa062a290a960926090a6a294a064a053926150414231546021605410321050616190906161904296a09692619061426021606140))).map Grid.toRows)
private def box27129_10_gram23_run0 : Option (Grid 12) := box27129_10_gram23_run0Rows.map Grid.ofRows
private theorem box27129_10_gram23_run0_eq : (box27129_10_gram22_left.bind (run row27129Orientation.signs 26 0xa062a290a960926090a6a294a064a053926150414231546021605410321050616190906161904296a09692619061426021606140)) = box27129_10_gram23_run0 := by decide +kernel

private theorem box27129_10_gram23_run : box27129_10_gram22_left.bind (run row27129Orientation.signs 26 0xa062a290a960926090a6a294a064a053926150414231546021605410321050616190906161904296a09692619061426021606140) = box27129_10_gram23_run0 :=
  box27129_10_gram23_run0_eq

def box27129_10_gram23 : Tree 12 := .close 26 0xa062a290a960926090a6a294a064a053926150414231546021605410321050616190906161904296a09692619061426021606140
private theorem box27129_10_gram23_checked : box27129_10_gram23.checkToFrom row27129Orientation.signs (fun _ => false) box27129_10_gram22_left = true :=
  Tree.checkToFrom_close_eq box27129_10_gram23_run (by decide +kernel)

private def box27129_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_10_gram22_right.bind (run row27129Orientation.signs 20 0x3240423042a632a66394a29492614231932161906310321042969062926190614260216061406120))).map Grid.toRows)
private def box27129_10_gram24_run0 : Option (Grid 12) := box27129_10_gram24_run0Rows.map Grid.ofRows
private theorem box27129_10_gram24_run0_eq : (box27129_10_gram22_right.bind (run row27129Orientation.signs 20 0x3240423042a632a66394a29492614231932161906310321042969062926190614260216061406120)) = box27129_10_gram24_run0 := by decide +kernel

private theorem box27129_10_gram24_run : box27129_10_gram22_right.bind (run row27129Orientation.signs 20 0x3240423042a632a66394a29492614231932161906310321042969062926190614260216061406120) = box27129_10_gram24_run0 :=
  box27129_10_gram24_run0_eq

def box27129_10_gram24 : Tree 12 := .close 20 0x3240423042a632a66394a29492614231932161906310321042969062926190614260216061406120
private theorem box27129_10_gram24_checked : box27129_10_gram24.checkToFrom row27129Orientation.signs (fun _ => false) box27129_10_gram22_right = true :=
  Tree.checkToFrom_close_eq box27129_10_gram24_run (by decide +kernel)

def box27129_10_gram22 : Tree 12 := .split 1 0xa964 0 6 (139059443395827) box27129_10_gram23 box27129_10_gram24
private theorem box27129_10_gram22_checked : box27129_10_gram22.checkToFrom row27129Orientation.signs (fun _ => false) box27129_10_gram18_right = true :=
  Tree.checkToFrom_split_eq box27129_10_gram22_run box27129_10_gram22_left_eq box27129_10_gram22_right_eq box27129_10_gram23_checked box27129_10_gram24_checked

def box27129_10_gram18 : Tree 12 := .split 0 0x0 4 6 (-167299107283363) box27129_10_gram19 box27129_10_gram22
private theorem box27129_10_gram18_checked : box27129_10_gram18.checkToFrom row27129Orientation.signs (fun _ => false) box27129_10_gram17_left = true :=
  Tree.checkToFrom_split_eq box27129_10_gram18_run box27129_10_gram18_left_eq box27129_10_gram18_right_eq box27129_10_gram19_checked box27129_10_gram22_checked

private def box27129_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_10_gram17_right.bind (run row27129Orientation.signs 7 0x9162216061202196926121606120))).map Grid.toRows)
private def box27129_10_gram25_run0 : Option (Grid 12) := box27129_10_gram25_run0Rows.map Grid.ofRows
private theorem box27129_10_gram25_run0_eq : (box27129_10_gram17_right.bind (run row27129Orientation.signs 7 0x9162216061202196926121606120)) = box27129_10_gram25_run0 := by decide +kernel

private theorem box27129_10_gram25_run : box27129_10_gram17_right.bind (run row27129Orientation.signs 7 0x9162216061202196926121606120) = box27129_10_gram25_run0 :=
  box27129_10_gram25_run0_eq

def box27129_10_gram25 : Tree 12 := .close 7 0x9162216061202196926121606120
private theorem box27129_10_gram25_checked : box27129_10_gram25.checkToFrom row27129Orientation.signs (fun _ => false) box27129_10_gram17_right = true :=
  Tree.checkToFrom_close_eq box27129_10_gram25_run (by decide +kernel)

def box27129_10_gram17 : Tree 12 := .split 0 0x0 0 6 (161990188302143) box27129_10_gram18 box27129_10_gram25
private theorem box27129_10_gram17_checked : box27129_10_gram17.checkToFrom row27129Orientation.signs (fun _ => false) box27129_10_gram16_left = true :=
  Tree.checkToFrom_split_eq box27129_10_gram17_run box27129_10_gram17_left_eq box27129_10_gram17_right_eq box27129_10_gram18_checked box27129_10_gram25_checked

private def box27129_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_10_gram16_right.bind (run row27129Orientation.signs 5 0x521070625041549676a4))).map Grid.toRows)
private def box27129_10_gram26_run0 : Option (Grid 12) := box27129_10_gram26_run0Rows.map Grid.ofRows
private theorem box27129_10_gram26_run0_eq : (box27129_10_gram16_right.bind (run row27129Orientation.signs 5 0x521070625041549676a4)) = box27129_10_gram26_run0 := by decide +kernel

private theorem box27129_10_gram26_run : box27129_10_gram16_right.bind (run row27129Orientation.signs 5 0x521070625041549676a4) = box27129_10_gram26_run0 :=
  box27129_10_gram26_run0_eq

private def box27129_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_10_gram26_run0 0 0 0 6 (161990188302143) false).map Grid.toRows)
private def box27129_10_gram26_left : Option (Grid 12) := box27129_10_gram26_leftRows.map Grid.ofRows
private theorem box27129_10_gram26_left_eq : splitChild? row27129Orientation.signs box27129_10_gram26_run0 0 0 0 6 (161990188302143) false = box27129_10_gram26_left := by decide +kernel

private def box27129_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_10_gram26_run0 0 0 0 6 (161990188302143) true).map Grid.toRows)
private def box27129_10_gram26_right : Option (Grid 12) := box27129_10_gram26_rightRows.map Grid.ofRows
private theorem box27129_10_gram26_right_eq : splitChild? row27129Orientation.signs box27129_10_gram26_run0 0 0 0 6 (161990188302143) true = box27129_10_gram26_right := by decide +kernel

private def box27129_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_10_gram26_left.bind (run row27129Orientation.signs 10 0x6543637263703270734054105064706250617640))).map Grid.toRows)
private def box27129_10_gram27_run0 : Option (Grid 12) := box27129_10_gram27_run0Rows.map Grid.ofRows
private theorem box27129_10_gram27_run0_eq : (box27129_10_gram26_left.bind (run row27129Orientation.signs 10 0x6543637263703270734054105064706250617640)) = box27129_10_gram27_run0 := by decide +kernel

private theorem box27129_10_gram27_run : box27129_10_gram26_left.bind (run row27129Orientation.signs 10 0x6543637263703270734054105064706250617640) = box27129_10_gram27_run0 :=
  box27129_10_gram27_run0_eq

def box27129_10_gram27 : Tree 12 := .close 10 0x6543637263703270734054105064706250617640
private theorem box27129_10_gram27_checked : box27129_10_gram27.checkToFrom row27129Orientation.signs (fun _ => false) box27129_10_gram26_left = true :=
  Tree.checkToFrom_close_eq box27129_10_gram27_run (by decide +kernel)

private def box27129_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_10_gram26_right.bind (run row27129Orientation.signs 15 0x314232414231216042306120321042962196619592659561526121606120))).map Grid.toRows)
private def box27129_10_gram28_run0 : Option (Grid 12) := box27129_10_gram28_run0Rows.map Grid.ofRows
private theorem box27129_10_gram28_run0_eq : (box27129_10_gram26_right.bind (run row27129Orientation.signs 15 0x314232414231216042306120321042962196619592659561526121606120)) = box27129_10_gram28_run0 := by decide +kernel

private theorem box27129_10_gram28_run : box27129_10_gram26_right.bind (run row27129Orientation.signs 15 0x314232414231216042306120321042962196619592659561526121606120) = box27129_10_gram28_run0 :=
  box27129_10_gram28_run0_eq

def box27129_10_gram28 : Tree 12 := .close 15 0x314232414231216042306120321042962196619592659561526121606120
private theorem box27129_10_gram28_checked : box27129_10_gram28.checkToFrom row27129Orientation.signs (fun _ => false) box27129_10_gram26_right = true :=
  Tree.checkToFrom_close_eq box27129_10_gram28_run (by decide +kernel)

def box27129_10_gram26 : Tree 12 := .split 5 0x521070625041549676a4 0 6 (161990188302143) box27129_10_gram27 box27129_10_gram28
private theorem box27129_10_gram26_checked : box27129_10_gram26.checkToFrom row27129Orientation.signs (fun _ => false) box27129_10_gram16_right = true :=
  Tree.checkToFrom_split_eq box27129_10_gram26_run box27129_10_gram26_left_eq box27129_10_gram26_right_eq box27129_10_gram27_checked box27129_10_gram28_checked

def box27129_10_gram16 : Tree 12 := .split 12 0x619595616195956161959561619595616195956161956120 4 6 (-126746536451952) box27129_10_gram17 box27129_10_gram26
private theorem box27129_10_gram16_checked : box27129_10_gram16.checkToFrom row27129Orientation.signs (fun _ => false) box27129_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box27129_10_gram16_run box27129_10_gram16_left_eq box27129_10_gram16_right_eq box27129_10_gram17_checked box27129_10_gram26_checked

def box27129_10_gram0 : Tree 12 := .split 10 0x321021303210649554a350a3a043549190419031 0 6 (116128698489512) box27129_10_gram1 box27129_10_gram16
private theorem box27129_10_gram0_checked : box27129_10_gram0.checkToFrom row27129Orientation.signs (fun _ => false) box27129_10_start = true :=
  Tree.checkToFrom_split_eq box27129_10_gram0_run box27129_10_gram0_left_eq box27129_10_gram0_right_eq box27129_10_gram1_checked box27129_10_gram16_checked

def box27129_10 : CoherenceTree 12 := .box box27129_10_gram0

theorem box27129_10_checked : box27129_10.withAngles row27129Pattern row27129Orientation.signs row27129Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27129Pattern) (s := row27129Orientation.signs) (cuts := row27129Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27129_10_gram0)
    box27129_10_start_eq box27129_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
