module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23817 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23817_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23817Pattern row23817Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box23817_3_start : Option (Grid 12) := box23817_3_startRows.map Grid.ofRows
private theorem box23817_3_start_eq : (some (angleStart row23817Pattern row23817Cuts (204896190859312, 205265626766245))) = box23817_3_start := by decide +kernel

private def box23817_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_3_start.bind (run row23817Orientation.signs 1 0xb062))).map Grid.toRows)
private def box23817_3_gram0_run0 : Option (Grid 12) := box23817_3_gram0_run0Rows.map Grid.ofRows
private theorem box23817_3_gram0_run0_eq : (box23817_3_start.bind (run row23817Orientation.signs 1 0xb062)) = box23817_3_gram0_run0 := by decide +kernel

private theorem box23817_3_gram0_run : box23817_3_start.bind (run row23817Orientation.signs 1 0xb062) = box23817_3_gram0_run0 :=
  box23817_3_gram0_run0_eq

private def box23817_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_3_gram0_run0 0 0 0 7 (129932663477193) false).map Grid.toRows)
private def box23817_3_gram0_left : Option (Grid 12) := box23817_3_gram0_leftRows.map Grid.ofRows
private theorem box23817_3_gram0_left_eq : splitChild? row23817Orientation.signs box23817_3_gram0_run0 0 0 0 7 (129932663477193) false = box23817_3_gram0_left := by decide +kernel

private def box23817_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_3_gram0_run0 0 0 0 7 (129932663477193) true).map Grid.toRows)
private def box23817_3_gram0_right : Option (Grid 12) := box23817_3_gram0_rightRows.map Grid.ofRows
private theorem box23817_3_gram0_right_eq : splitChild? row23817Orientation.signs box23817_3_gram0_run0 0 0 0 7 (129932663477193) true = box23817_3_gram0_right := by decide +kernel

private def box23817_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_3_gram0_left.bind (run row23817Orientation.signs 5 0x70323210213032102160))).map Grid.toRows)
private def box23817_3_gram1_run0 : Option (Grid 12) := box23817_3_gram1_run0Rows.map Grid.ofRows
private theorem box23817_3_gram1_run0_eq : (box23817_3_gram0_left.bind (run row23817Orientation.signs 5 0x70323210213032102160)) = box23817_3_gram1_run0 := by decide +kernel

private theorem box23817_3_gram1_run : box23817_3_gram0_left.bind (run row23817Orientation.signs 5 0x70323210213032102160) = box23817_3_gram1_run0 :=
  box23817_3_gram1_run0_eq

private def box23817_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_3_gram1_run0 0 0 0 7 (92266227645666) false).map Grid.toRows)
private def box23817_3_gram1_left : Option (Grid 12) := box23817_3_gram1_leftRows.map Grid.ofRows
private theorem box23817_3_gram1_left_eq : splitChild? row23817Orientation.signs box23817_3_gram1_run0 0 0 0 7 (92266227645666) false = box23817_3_gram1_left := by decide +kernel

private def box23817_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_3_gram1_run0 0 0 0 7 (92266227645666) true).map Grid.toRows)
private def box23817_3_gram1_right : Option (Grid 12) := box23817_3_gram1_rightRows.map Grid.ofRows
private theorem box23817_3_gram1_right_eq : splitChild? row23817Orientation.signs box23817_3_gram1_run0 0 0 0 7 (92266227645666) true = box23817_3_gram1_right := by decide +kernel

private def box23817_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_3_gram1_left.bind (run row23817Orientation.signs 4 0x7531537071307320))).map Grid.toRows)
private def box23817_3_gram2_run0 : Option (Grid 12) := box23817_3_gram2_run0Rows.map Grid.ofRows
private theorem box23817_3_gram2_run0_eq : (box23817_3_gram1_left.bind (run row23817Orientation.signs 4 0x7531537071307320)) = box23817_3_gram2_run0 := by decide +kernel

private theorem box23817_3_gram2_run : box23817_3_gram1_left.bind (run row23817Orientation.signs 4 0x7531537071307320) = box23817_3_gram2_run0 :=
  box23817_3_gram2_run0_eq

def box23817_3_gram2 : Tree 12 := .close 4 0x7531537071307320
private theorem box23817_3_gram2_checked : box23817_3_gram2.checkToFrom row23817Orientation.signs (fun _ => false) box23817_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box23817_3_gram2_run (by decide +kernel)

private def box23817_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_3_gram1_right.bind (run row23817Orientation.signs 1 0x2130))).map Grid.toRows)
private def box23817_3_gram3_run0 : Option (Grid 12) := box23817_3_gram3_run0Rows.map Grid.ofRows
private theorem box23817_3_gram3_run0_eq : (box23817_3_gram1_right.bind (run row23817Orientation.signs 1 0x2130)) = box23817_3_gram3_run0 := by decide +kernel

private theorem box23817_3_gram3_run : box23817_3_gram1_right.bind (run row23817Orientation.signs 1 0x2130) = box23817_3_gram3_run0 :=
  box23817_3_gram3_run0_eq

private def box23817_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_3_gram3_run0 0 0 1 2 (79864075525634) false).map Grid.toRows)
private def box23817_3_gram3_left : Option (Grid 12) := box23817_3_gram3_leftRows.map Grid.ofRows
private theorem box23817_3_gram3_left_eq : splitChild? row23817Orientation.signs box23817_3_gram3_run0 0 0 1 2 (79864075525634) false = box23817_3_gram3_left := by decide +kernel

private def box23817_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_3_gram3_run0 0 0 1 2 (79864075525634) true).map Grid.toRows)
private def box23817_3_gram3_right : Option (Grid 12) := box23817_3_gram3_rightRows.map Grid.ofRows
private theorem box23817_3_gram3_right_eq : splitChild? row23817Orientation.signs box23817_3_gram3_run0 0 0 1 2 (79864075525634) true = box23817_3_gram3_right := by decide +kernel

private def box23817_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_3_gram3_left.bind (run row23817Orientation.signs 4 0x3210216060525021))).map Grid.toRows)
private def box23817_3_gram4_run0 : Option (Grid 12) := box23817_3_gram4_run0Rows.map Grid.ofRows
private theorem box23817_3_gram4_run0_eq : (box23817_3_gram3_left.bind (run row23817Orientation.signs 4 0x3210216060525021)) = box23817_3_gram4_run0 := by decide +kernel

private theorem box23817_3_gram4_run : box23817_3_gram3_left.bind (run row23817Orientation.signs 4 0x3210216060525021) = box23817_3_gram4_run0 :=
  box23817_3_gram4_run0_eq

private def box23817_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_3_gram4_run0 0 0 0 7 (111099445561429) false).map Grid.toRows)
private def box23817_3_gram4_left : Option (Grid 12) := box23817_3_gram4_leftRows.map Grid.ofRows
private theorem box23817_3_gram4_left_eq : splitChild? row23817Orientation.signs box23817_3_gram4_run0 0 0 0 7 (111099445561429) false = box23817_3_gram4_left := by decide +kernel

private def box23817_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_3_gram4_run0 0 0 0 7 (111099445561429) true).map Grid.toRows)
private def box23817_3_gram4_right : Option (Grid 12) := box23817_3_gram4_rightRows.map Grid.ofRows
private theorem box23817_3_gram4_right_eq : splitChild? row23817Orientation.signs box23817_3_gram4_run0 0 0 0 7 (111099445561429) true = box23817_3_gram4_right := by decide +kernel

private def box23817_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_3_gram4_left.bind (run row23817Orientation.signs 6 0x107371537351537071307320))).map Grid.toRows)
private def box23817_3_gram5_run0 : Option (Grid 12) := box23817_3_gram5_run0Rows.map Grid.ofRows
private theorem box23817_3_gram5_run0_eq : (box23817_3_gram4_left.bind (run row23817Orientation.signs 6 0x107371537351537071307320)) = box23817_3_gram5_run0 := by decide +kernel

private theorem box23817_3_gram5_run : box23817_3_gram4_left.bind (run row23817Orientation.signs 6 0x107371537351537071307320) = box23817_3_gram5_run0 :=
  box23817_3_gram5_run0_eq

def box23817_3_gram5 : Tree 12 := .close 6 0x107371537351537071307320
private theorem box23817_3_gram5_checked : box23817_3_gram5.checkToFrom row23817Orientation.signs (fun _ => false) box23817_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box23817_3_gram5_run (by decide +kernel)

private def box23817_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_3_gram4_right.bind (run row23817Orientation.signs 4 0x7153735176207120))).map Grid.toRows)
private def box23817_3_gram6_run0 : Option (Grid 12) := box23817_3_gram6_run0Rows.map Grid.ofRows
private theorem box23817_3_gram6_run0_eq : (box23817_3_gram4_right.bind (run row23817Orientation.signs 4 0x7153735176207120)) = box23817_3_gram6_run0 := by decide +kernel

private theorem box23817_3_gram6_run : box23817_3_gram4_right.bind (run row23817Orientation.signs 4 0x7153735176207120) = box23817_3_gram6_run0 :=
  box23817_3_gram6_run0_eq

private def box23817_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_3_gram6_run0 0 0 1 2 (65963512845543) false).map Grid.toRows)
private def box23817_3_gram6_left : Option (Grid 12) := box23817_3_gram6_leftRows.map Grid.ofRows
private theorem box23817_3_gram6_left_eq : splitChild? row23817Orientation.signs box23817_3_gram6_run0 0 0 1 2 (65963512845543) false = box23817_3_gram6_left := by decide +kernel

private def box23817_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_3_gram6_run0 0 0 1 2 (65963512845543) true).map Grid.toRows)
private def box23817_3_gram6_right : Option (Grid 12) := box23817_3_gram6_rightRows.map Grid.ofRows
private theorem box23817_3_gram6_right_eq : splitChild? row23817Orientation.signs box23817_3_gram6_run0 0 0 1 2 (65963512845543) true = box23817_3_gram6_right := by decide +kernel

private def box23817_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_3_gram6_left.bind (run row23817Orientation.signs 11 0x76a9975376327532a671735132517621632171206120))).map Grid.toRows)
private def box23817_3_gram7_run0 : Option (Grid 12) := box23817_3_gram7_run0Rows.map Grid.ofRows
private theorem box23817_3_gram7_run0_eq : (box23817_3_gram6_left.bind (run row23817Orientation.signs 11 0x76a9975376327532a671735132517621632171206120)) = box23817_3_gram7_run0 := by decide +kernel

private theorem box23817_3_gram7_run : box23817_3_gram6_left.bind (run row23817Orientation.signs 11 0x76a9975376327532a671735132517621632171206120) = box23817_3_gram7_run0 :=
  box23817_3_gram7_run0_eq

def box23817_3_gram7 : Tree 12 := .close 11 0x76a9975376327532a671735132517621632171206120
private theorem box23817_3_gram7_checked : box23817_3_gram7.checkToFrom row23817Orientation.signs (fun _ => false) box23817_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box23817_3_gram7_run (by decide +kernel)

private def box23817_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_3_gram6_right.bind (run row23817Orientation.signs 18 0x32a7a396a296a67192319160a69797536352615276327532713263215321732071203210))).map Grid.toRows)
private def box23817_3_gram8_run0 : Option (Grid 12) := box23817_3_gram8_run0Rows.map Grid.ofRows
private theorem box23817_3_gram8_run0_eq : (box23817_3_gram6_right.bind (run row23817Orientation.signs 18 0x32a7a396a296a67192319160a69797536352615276327532713263215321732071203210)) = box23817_3_gram8_run0 := by decide +kernel

private theorem box23817_3_gram8_run : box23817_3_gram6_right.bind (run row23817Orientation.signs 18 0x32a7a396a296a67192319160a69797536352615276327532713263215321732071203210) = box23817_3_gram8_run0 :=
  box23817_3_gram8_run0_eq

def box23817_3_gram8 : Tree 12 := .close 18 0x32a7a396a296a67192319160a69797536352615276327532713263215321732071203210
private theorem box23817_3_gram8_checked : box23817_3_gram8.checkToFrom row23817Orientation.signs (fun _ => false) box23817_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box23817_3_gram8_run (by decide +kernel)

def box23817_3_gram6 : Tree 12 := .split 4 0x7153735176207120 1 2 (65963512845543) box23817_3_gram7 box23817_3_gram8
private theorem box23817_3_gram6_checked : box23817_3_gram6.checkToFrom row23817Orientation.signs (fun _ => false) box23817_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box23817_3_gram6_run box23817_3_gram6_left_eq box23817_3_gram6_right_eq box23817_3_gram7_checked box23817_3_gram8_checked

def box23817_3_gram4 : Tree 12 := .split 4 0x3210216060525021 0 7 (111099445561429) box23817_3_gram5 box23817_3_gram6
private theorem box23817_3_gram4_checked : box23817_3_gram4.checkToFrom row23817Orientation.signs (fun _ => false) box23817_3_gram3_left = true :=
  Tree.checkToFrom_split_eq box23817_3_gram4_run box23817_3_gram4_left_eq box23817_3_gram4_right_eq box23817_3_gram5_checked box23817_3_gram6_checked

private def box23817_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_3_gram3_right.bind (run row23817Orientation.signs 13 0x7321713073103210713270312130732071203210713221303210))).map Grid.toRows)
private def box23817_3_gram9_run0 : Option (Grid 12) := box23817_3_gram9_run0Rows.map Grid.ofRows
private theorem box23817_3_gram9_run0_eq : (box23817_3_gram3_right.bind (run row23817Orientation.signs 13 0x7321713073103210713270312130732071203210713221303210)) = box23817_3_gram9_run0 := by decide +kernel

private theorem box23817_3_gram9_run : box23817_3_gram3_right.bind (run row23817Orientation.signs 13 0x7321713073103210713270312130732071203210713221303210) = box23817_3_gram9_run0 :=
  box23817_3_gram9_run0_eq

def box23817_3_gram9 : Tree 12 := .close 13 0x7321713073103210713270312130732071203210713221303210
private theorem box23817_3_gram9_checked : box23817_3_gram9.checkToFrom row23817Orientation.signs (fun _ => false) box23817_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box23817_3_gram9_run (by decide +kernel)

def box23817_3_gram3 : Tree 12 := .split 1 0x2130 1 2 (79864075525634) box23817_3_gram4 box23817_3_gram9
private theorem box23817_3_gram3_checked : box23817_3_gram3.checkToFrom row23817Orientation.signs (fun _ => false) box23817_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box23817_3_gram3_run box23817_3_gram3_left_eq box23817_3_gram3_right_eq box23817_3_gram4_checked box23817_3_gram9_checked

def box23817_3_gram1 : Tree 12 := .split 5 0x70323210213032102160 0 7 (92266227645666) box23817_3_gram2 box23817_3_gram3
private theorem box23817_3_gram1_checked : box23817_3_gram1.checkToFrom row23817Orientation.signs (fun _ => false) box23817_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box23817_3_gram1_run box23817_3_gram1_left_eq box23817_3_gram1_right_eq box23817_3_gram2_checked box23817_3_gram3_checked

private theorem box23817_3_gram10_run : box23817_3_gram0_right.bind (run row23817Orientation.signs 0 0x0) = box23817_3_gram0_right :=
  run_from_zero row23817Orientation.signs 0 box23817_3_gram0_right

private def box23817_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_3_gram0_right 0 0 0 7 (167599145121719) false).map Grid.toRows)
private def box23817_3_gram10_left : Option (Grid 12) := box23817_3_gram10_leftRows.map Grid.ofRows
private theorem box23817_3_gram10_left_eq : splitChild? row23817Orientation.signs box23817_3_gram0_right 0 0 0 7 (167599145121719) false = box23817_3_gram10_left := by decide +kernel

private def box23817_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_3_gram0_right 0 0 0 7 (167599145121719) true).map Grid.toRows)
private def box23817_3_gram10_right : Option (Grid 12) := box23817_3_gram10_rightRows.map Grid.ofRows
private theorem box23817_3_gram10_right_eq : splitChild? row23817Orientation.signs box23817_3_gram0_right 0 0 0 7 (167599145121719) true = box23817_3_gram10_right := by decide +kernel

private theorem box23817_3_gram11_run : box23817_3_gram10_left.bind (run row23817Orientation.signs 0 0x0) = box23817_3_gram10_left :=
  run_from_zero row23817Orientation.signs 0 box23817_3_gram10_left

private def box23817_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_3_gram10_left 0 0 1 2 (79786063214280) false).map Grid.toRows)
private def box23817_3_gram11_left : Option (Grid 12) := box23817_3_gram11_leftRows.map Grid.ofRows
private theorem box23817_3_gram11_left_eq : splitChild? row23817Orientation.signs box23817_3_gram10_left 0 0 1 2 (79786063214280) false = box23817_3_gram11_left := by decide +kernel

private def box23817_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_3_gram10_left 0 0 1 2 (79786063214280) true).map Grid.toRows)
private def box23817_3_gram11_right : Option (Grid 12) := box23817_3_gram11_rightRows.map Grid.ofRows
private theorem box23817_3_gram11_right_eq : splitChild? row23817Orientation.signs box23817_3_gram10_left 0 0 1 2 (79786063214280) true = box23817_3_gram11_right := by decide +kernel

private def box23817_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_3_gram11_left.bind (run row23817Orientation.signs 4 0x6152605250212160))).map Grid.toRows)
private def box23817_3_gram12_run0 : Option (Grid 12) := box23817_3_gram12_run0Rows.map Grid.ofRows
private theorem box23817_3_gram12_run0_eq : (box23817_3_gram11_left.bind (run row23817Orientation.signs 4 0x6152605250212160)) = box23817_3_gram12_run0 := by decide +kernel

private theorem box23817_3_gram12_run : box23817_3_gram11_left.bind (run row23817Orientation.signs 4 0x6152605250212160) = box23817_3_gram12_run0 :=
  box23817_3_gram12_run0_eq

private def box23817_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_3_gram12_run0 0 0 0 7 (148765904299456) false).map Grid.toRows)
private def box23817_3_gram12_left : Option (Grid 12) := box23817_3_gram12_leftRows.map Grid.ofRows
private theorem box23817_3_gram12_left_eq : splitChild? row23817Orientation.signs box23817_3_gram12_run0 0 0 0 7 (148765904299456) false = box23817_3_gram12_left := by decide +kernel

private def box23817_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_3_gram12_run0 0 0 0 7 (148765904299456) true).map Grid.toRows)
private def box23817_3_gram12_right : Option (Grid 12) := box23817_3_gram12_rightRows.map Grid.ofRows
private theorem box23817_3_gram12_right_eq : splitChild? row23817Orientation.signs box23817_3_gram12_run0 0 0 0 7 (148765904299456) true = box23817_3_gram12_right := by decide +kernel

private theorem box23817_3_gram13_run : box23817_3_gram12_left.bind (run row23817Orientation.signs 0 0x0) = box23817_3_gram12_left :=
  run_from_zero row23817Orientation.signs 0 box23817_3_gram12_left

private def box23817_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_3_gram12_left 0 0 1 2 (65934115898709) false).map Grid.toRows)
private def box23817_3_gram13_left : Option (Grid 12) := box23817_3_gram13_leftRows.map Grid.ofRows
private theorem box23817_3_gram13_left_eq : splitChild? row23817Orientation.signs box23817_3_gram12_left 0 0 1 2 (65934115898709) false = box23817_3_gram13_left := by decide +kernel

private def box23817_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_3_gram12_left 0 0 1 2 (65934115898709) true).map Grid.toRows)
private def box23817_3_gram13_right : Option (Grid 12) := box23817_3_gram13_rightRows.map Grid.ofRows
private theorem box23817_3_gram13_right_eq : splitChild? row23817Orientation.signs box23817_3_gram12_left 0 0 1 2 (65934115898709) true = box23817_3_gram13_right := by decide +kernel

private def box23817_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_3_gram13_left.bind (run row23817Orientation.signs 10 0x706276a9a6719760716076206052502121606120))).map Grid.toRows)
private def box23817_3_gram14_run0 : Option (Grid 12) := box23817_3_gram14_run0Rows.map Grid.ofRows
private theorem box23817_3_gram14_run0_eq : (box23817_3_gram13_left.bind (run row23817Orientation.signs 10 0x706276a9a6719760716076206052502121606120)) = box23817_3_gram14_run0 := by decide +kernel

private theorem box23817_3_gram14_run : box23817_3_gram13_left.bind (run row23817Orientation.signs 10 0x706276a9a6719760716076206052502121606120) = box23817_3_gram14_run0 :=
  box23817_3_gram14_run0_eq

def box23817_3_gram14 : Tree 12 := .close 10 0x706276a9a6719760716076206052502121606120
private theorem box23817_3_gram14_checked : box23817_3_gram14.checkToFrom row23817Orientation.signs (fun _ => false) box23817_3_gram13_left = true :=
  Tree.checkToFrom_close_eq box23817_3_gram14_run (by decide +kernel)

private def box23817_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_3_gram13_right.bind (run row23817Orientation.signs 9 0x916091536352615260527132532150213210))).map Grid.toRows)
private def box23817_3_gram15_run0 : Option (Grid 12) := box23817_3_gram15_run0Rows.map Grid.ofRows
private theorem box23817_3_gram15_run0_eq : (box23817_3_gram13_right.bind (run row23817Orientation.signs 9 0x916091536352615260527132532150213210)) = box23817_3_gram15_run0 := by decide +kernel

private theorem box23817_3_gram15_run : box23817_3_gram13_right.bind (run row23817Orientation.signs 9 0x916091536352615260527132532150213210) = box23817_3_gram15_run0 :=
  box23817_3_gram15_run0_eq

private def box23817_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_3_gram15_run0 0 0 0 7 (139349283888324) false).map Grid.toRows)
private def box23817_3_gram15_left : Option (Grid 12) := box23817_3_gram15_leftRows.map Grid.ofRows
private theorem box23817_3_gram15_left_eq : splitChild? row23817Orientation.signs box23817_3_gram15_run0 0 0 0 7 (139349283888324) false = box23817_3_gram15_left := by decide +kernel

private def box23817_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_3_gram15_run0 0 0 0 7 (139349283888324) true).map Grid.toRows)
private def box23817_3_gram15_right : Option (Grid 12) := box23817_3_gram15_rightRows.map Grid.ofRows
private theorem box23817_3_gram15_right_eq : splitChild? row23817Orientation.signs box23817_3_gram15_run0 0 0 0 7 (139349283888324) true = box23817_3_gram15_right := by decide +kernel

private def box23817_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_3_gram15_left.bind (run row23817Orientation.signs 9 0x706276a997537532a6717621732176207120))).map Grid.toRows)
private def box23817_3_gram16_run0 : Option (Grid 12) := box23817_3_gram16_run0Rows.map Grid.ofRows
private theorem box23817_3_gram16_run0_eq : (box23817_3_gram15_left.bind (run row23817Orientation.signs 9 0x706276a997537532a6717621732176207120)) = box23817_3_gram16_run0 := by decide +kernel

private theorem box23817_3_gram16_run : box23817_3_gram15_left.bind (run row23817Orientation.signs 9 0x706276a997537532a6717621732176207120) = box23817_3_gram16_run0 :=
  box23817_3_gram16_run0_eq

def box23817_3_gram16 : Tree 12 := .close 9 0x706276a997537532a6717621732176207120
private theorem box23817_3_gram16_checked : box23817_3_gram16.checkToFrom row23817Orientation.signs (fun _ => false) box23817_3_gram15_left = true :=
  Tree.checkToFrom_close_eq box23817_3_gram16_run (by decide +kernel)

private def box23817_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_3_gram15_right.bind (run row23817Orientation.signs 17 0x60a7a096a076a693a372a67176a9a396a29697537532a67192317621732176207120))).map Grid.toRows)
private def box23817_3_gram17_run0 : Option (Grid 12) := box23817_3_gram17_run0Rows.map Grid.ofRows
private theorem box23817_3_gram17_run0_eq : (box23817_3_gram15_right.bind (run row23817Orientation.signs 17 0x60a7a096a076a693a372a67176a9a396a29697537532a67192317621732176207120)) = box23817_3_gram17_run0 := by decide +kernel

private theorem box23817_3_gram17_run : box23817_3_gram15_right.bind (run row23817Orientation.signs 17 0x60a7a096a076a693a372a67176a9a396a29697537532a67192317621732176207120) = box23817_3_gram17_run0 :=
  box23817_3_gram17_run0_eq

def box23817_3_gram17 : Tree 12 := .close 17 0x60a7a096a076a693a372a67176a9a396a29697537532a67192317621732176207120
private theorem box23817_3_gram17_checked : box23817_3_gram17.checkToFrom row23817Orientation.signs (fun _ => false) box23817_3_gram15_right = true :=
  Tree.checkToFrom_close_eq box23817_3_gram17_run (by decide +kernel)

def box23817_3_gram15 : Tree 12 := .split 9 0x916091536352615260527132532150213210 0 7 (139349283888324) box23817_3_gram16 box23817_3_gram17
private theorem box23817_3_gram15_checked : box23817_3_gram15.checkToFrom row23817Orientation.signs (fun _ => false) box23817_3_gram13_right = true :=
  Tree.checkToFrom_split_eq box23817_3_gram15_run box23817_3_gram15_left_eq box23817_3_gram15_right_eq box23817_3_gram16_checked box23817_3_gram17_checked

def box23817_3_gram13 : Tree 12 := .split 0 0x0 1 2 (65934115898709) box23817_3_gram14 box23817_3_gram15
private theorem box23817_3_gram13_checked : box23817_3_gram13.checkToFrom row23817Orientation.signs (fun _ => false) box23817_3_gram12_left = true :=
  Tree.checkToFrom_split_eq box23817_3_gram13_run box23817_3_gram13_left_eq box23817_3_gram13_right_eq box23817_3_gram14_checked box23817_3_gram15_checked

private def box23817_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_3_gram12_right.bind (run row23817Orientation.signs 4 0x7621716076217120))).map Grid.toRows)
private def box23817_3_gram18_run0 : Option (Grid 12) := box23817_3_gram18_run0Rows.map Grid.ofRows
private theorem box23817_3_gram18_run0_eq : (box23817_3_gram12_right.bind (run row23817Orientation.signs 4 0x7621716076217120)) = box23817_3_gram18_run0 := by decide +kernel

private theorem box23817_3_gram18_run : box23817_3_gram12_right.bind (run row23817Orientation.signs 4 0x7621716076217120) = box23817_3_gram18_run0 :=
  box23817_3_gram18_run0_eq

private def box23817_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_3_gram18_run0 0 0 1 2 (65934115898709) false).map Grid.toRows)
private def box23817_3_gram18_left : Option (Grid 12) := box23817_3_gram18_leftRows.map Grid.ofRows
private theorem box23817_3_gram18_left_eq : splitChild? row23817Orientation.signs box23817_3_gram18_run0 0 0 1 2 (65934115898709) false = box23817_3_gram18_left := by decide +kernel

private def box23817_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_3_gram18_run0 0 0 1 2 (65934115898709) true).map Grid.toRows)
private def box23817_3_gram18_right : Option (Grid 12) := box23817_3_gram18_rightRows.map Grid.ofRows
private theorem box23817_3_gram18_right_eq : splitChild? row23817Orientation.signs box23817_3_gram18_run0 0 0 1 2 (65934115898709) true = box23817_3_gram18_right := by decide +kernel

private def box23817_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_3_gram18_left.bind (run row23817Orientation.signs 32 0xb142b13242717461b26164b074a994a797a4b063b382b1328271746194b064b09760b160716094a7b963b263b063b382b36260528132827142614061762150219760746071602160762064106310605232517621b3215021b1607160216061204210))).map Grid.toRows)
private def box23817_3_gram19_run0 : Option (Grid 12) := box23817_3_gram19_run0Rows.map Grid.ofRows
private theorem box23817_3_gram19_run0_eq : (box23817_3_gram18_left.bind (run row23817Orientation.signs 32 0xb142b13242717461b26164b074a994a797a4b063b382b1328271746194b064b09760b160716094a7b963b263b063b382b36260528132827142614061762150219760746071602160762064106310605232517621b3215021b1607160216061204210)) = box23817_3_gram19_run0 := by decide +kernel

private def box23817_3_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_3_gram19_run0.bind (run row23817Orientation.signs 17 0xb142b13242717461b26164b074a994a797a4b063b382b1328271746194b064b09760))).map Grid.toRows)
private def box23817_3_gram19_run32 : Option (Grid 12) := box23817_3_gram19_run32Rows.map Grid.ofRows
private theorem box23817_3_gram19_run32_eq : (box23817_3_gram19_run0.bind (run row23817Orientation.signs 17 0xb142b13242717461b26164b074a994a797a4b063b382b1328271746194b064b09760)) = box23817_3_gram19_run32 := by decide +kernel

private theorem box23817_3_gram19_run : box23817_3_gram18_left.bind (run row23817Orientation.signs 49 0xb142b13242717461b26164b074a994a797a4b063b382b1328271746194b064b09760b160716094a7b963b263b063b382b36260528132827142614061762150219760746071602160762064106310605232517621b3215021b1607160216061204210) = box23817_3_gram19_run32 :=
  run_from_eq row23817Orientation.signs 32 17 0xb142b13242717461b26164b074a994a797a4b063b382b1328271746194b064b09760b160716094a7b963b263b063b382b36260528132827142614061762150219760746071602160762064106310605232517621b3215021b1607160216061204210 box23817_3_gram19_run0_eq (box23817_3_gram19_run32_eq)

def box23817_3_gram19 : Tree 12 := .close 49 0xb142b13242717461b26164b074a994a797a4b063b382b1328271746194b064b09760b160716094a7b963b263b063b382b36260528132827142614061762150219760746071602160762064106310605232517621b3215021b1607160216061204210
private theorem box23817_3_gram19_checked : box23817_3_gram19.checkToFrom row23817Orientation.signs (fun _ => false) box23817_3_gram18_left = true :=
  Tree.checkToFrom_close_eq box23817_3_gram19_run (by decide +kernel)

private def box23817_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_3_gram18_right.bind (run row23817Orientation.signs 7 0x54619160b36263526152b3213210))).map Grid.toRows)
private def box23817_3_gram20_run0 : Option (Grid 12) := box23817_3_gram20_run0Rows.map Grid.ofRows
private theorem box23817_3_gram20_run0_eq : (box23817_3_gram18_right.bind (run row23817Orientation.signs 7 0x54619160b36263526152b3213210)) = box23817_3_gram20_run0 := by decide +kernel

private theorem box23817_3_gram20_run : box23817_3_gram18_right.bind (run row23817Orientation.signs 7 0x54619160b36263526152b3213210) = box23817_3_gram20_run0 :=
  box23817_3_gram20_run0_eq

private def box23817_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_3_gram20_run0 0 0 0 7 (158182524710587) false).map Grid.toRows)
private def box23817_3_gram20_left : Option (Grid 12) := box23817_3_gram20_leftRows.map Grid.ofRows
private theorem box23817_3_gram20_left_eq : splitChild? row23817Orientation.signs box23817_3_gram20_run0 0 0 0 7 (158182524710587) false = box23817_3_gram20_left := by decide +kernel

private def box23817_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_3_gram20_run0 0 0 0 7 (158182524710587) true).map Grid.toRows)
private def box23817_3_gram20_right : Option (Grid 12) := box23817_3_gram20_rightRows.map Grid.ofRows
private theorem box23817_3_gram20_right_eq : splitChild? row23817Orientation.signs box23817_3_gram20_run0 0 0 0 7 (158182524710587) true = box23817_3_gram20_right := by decide +kernel

private def box23817_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_3_gram20_left.bind (run row23817Orientation.signs 4 0x9162923191629231))).map Grid.toRows)
private def box23817_3_gram21_run0 : Option (Grid 12) := box23817_3_gram21_run0Rows.map Grid.ofRows
private theorem box23817_3_gram21_run0_eq : (box23817_3_gram20_left.bind (run row23817Orientation.signs 4 0x9162923191629231)) = box23817_3_gram21_run0 := by decide +kernel

private theorem box23817_3_gram21_run : box23817_3_gram20_left.bind (run row23817Orientation.signs 4 0x9162923191629231) = box23817_3_gram21_run0 :=
  box23817_3_gram21_run0_eq

private def box23817_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_3_gram21_run0 0 0 1 2 (72860089556494) false).map Grid.toRows)
private def box23817_3_gram21_left : Option (Grid 12) := box23817_3_gram21_leftRows.map Grid.ofRows
private theorem box23817_3_gram21_left_eq : splitChild? row23817Orientation.signs box23817_3_gram21_run0 0 0 1 2 (72860089556494) false = box23817_3_gram21_left := by decide +kernel

private def box23817_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_3_gram21_run0 0 0 1 2 (72860089556494) true).map Grid.toRows)
private def box23817_3_gram21_right : Option (Grid 12) := box23817_3_gram21_rightRows.map Grid.ofRows
private theorem box23817_3_gram21_right_eq : splitChild? row23817Orientation.signs box23817_3_gram21_run0 0 0 1 2 (72860089556494) true = box23817_3_gram21_right := by decide +kernel

private def box23817_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_3_gram21_left.bind (run row23817Orientation.signs 21 0xa096a076a693a372a67176a9a396a29697536352615260527532a6719231762173215321502171203210))).map Grid.toRows)
private def box23817_3_gram22_run0 : Option (Grid 12) := box23817_3_gram22_run0Rows.map Grid.ofRows
private theorem box23817_3_gram22_run0_eq : (box23817_3_gram21_left.bind (run row23817Orientation.signs 21 0xa096a076a693a372a67176a9a396a29697536352615260527532a6719231762173215321502171203210)) = box23817_3_gram22_run0 := by decide +kernel

private theorem box23817_3_gram22_run : box23817_3_gram21_left.bind (run row23817Orientation.signs 21 0xa096a076a693a372a67176a9a396a29697536352615260527532a6719231762173215321502171203210) = box23817_3_gram22_run0 :=
  box23817_3_gram22_run0_eq

def box23817_3_gram22 : Tree 12 := .close 21 0xa096a076a693a372a67176a9a396a29697536352615260527532a6719231762173215321502171203210
private theorem box23817_3_gram22_checked : box23817_3_gram22.checkToFrom row23817Orientation.signs (fun _ => false) box23817_3_gram21_left = true :=
  Tree.checkToFrom_close_eq box23817_3_gram22_run (by decide +kernel)

private def box23817_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_3_gram21_right.bind (run row23817Orientation.signs 15 0xa693a372a670a396a296a096a0766052a671762173216321502171203210))).map Grid.toRows)
private def box23817_3_gram23_run0 : Option (Grid 12) := box23817_3_gram23_run0Rows.map Grid.ofRows
private theorem box23817_3_gram23_run0_eq : (box23817_3_gram21_right.bind (run row23817Orientation.signs 15 0xa693a372a670a396a296a096a0766052a671762173216321502171203210)) = box23817_3_gram23_run0 := by decide +kernel

private theorem box23817_3_gram23_run : box23817_3_gram21_right.bind (run row23817Orientation.signs 15 0xa693a372a670a396a296a096a0766052a671762173216321502171203210) = box23817_3_gram23_run0 :=
  box23817_3_gram23_run0_eq

def box23817_3_gram23 : Tree 12 := .close 15 0xa693a372a670a396a296a096a0766052a671762173216321502171203210
private theorem box23817_3_gram23_checked : box23817_3_gram23.checkToFrom row23817Orientation.signs (fun _ => false) box23817_3_gram21_right = true :=
  Tree.checkToFrom_close_eq box23817_3_gram23_run (by decide +kernel)

def box23817_3_gram21 : Tree 12 := .split 4 0x9162923191629231 1 2 (72860089556494) box23817_3_gram22 box23817_3_gram23
private theorem box23817_3_gram21_checked : box23817_3_gram21.checkToFrom row23817Orientation.signs (fun _ => false) box23817_3_gram20_left = true :=
  Tree.checkToFrom_split_eq box23817_3_gram21_run box23817_3_gram21_left_eq box23817_3_gram21_right_eq box23817_3_gram22_checked box23817_3_gram23_checked

private def box23817_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_3_gram20_right.bind (run row23817Orientation.signs 6 0xb132b3828132827174517120))).map Grid.toRows)
private def box23817_3_gram24_run0 : Option (Grid 12) := box23817_3_gram24_run0Rows.map Grid.ofRows
private theorem box23817_3_gram24_run0_eq : (box23817_3_gram20_right.bind (run row23817Orientation.signs 6 0xb132b3828132827174517120)) = box23817_3_gram24_run0 := by decide +kernel

private theorem box23817_3_gram24_run : box23817_3_gram20_right.bind (run row23817Orientation.signs 6 0xb132b3828132827174517120) = box23817_3_gram24_run0 :=
  box23817_3_gram24_run0_eq

private def box23817_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_3_gram24_run0 0 0 1 2 (72860089556494) false).map Grid.toRows)
private def box23817_3_gram24_left : Option (Grid 12) := box23817_3_gram24_leftRows.map Grid.ofRows
private theorem box23817_3_gram24_left_eq : splitChild? row23817Orientation.signs box23817_3_gram24_run0 0 0 1 2 (72860089556494) false = box23817_3_gram24_left := by decide +kernel

private def box23817_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_3_gram24_run0 0 0 1 2 (72860089556494) true).map Grid.toRows)
private def box23817_3_gram24_right : Option (Grid 12) := box23817_3_gram24_rightRows.map Grid.ofRows
private theorem box23817_3_gram24_right_eq : splitChild? row23817Orientation.signs box23817_3_gram24_run0 0 0 1 2 (72860089556494) true = box23817_3_gram24_right := by decide +kernel

private def box23817_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_3_gram24_left.bind (run row23817Orientation.signs 21 0x74a994a797a47461762194b064b094a7b963b0639753b382b36263526052827173215321502171203210))).map Grid.toRows)
private def box23817_3_gram25_run0 : Option (Grid 12) := box23817_3_gram25_run0Rows.map Grid.ofRows
private theorem box23817_3_gram25_run0_eq : (box23817_3_gram24_left.bind (run row23817Orientation.signs 21 0x74a994a797a47461762194b064b094a7b963b0639753b382b36263526052827173215321502171203210)) = box23817_3_gram25_run0 := by decide +kernel

private theorem box23817_3_gram25_run : box23817_3_gram24_left.bind (run row23817Orientation.signs 21 0x74a994a797a47461762194b064b094a7b963b0639753b382b36263526052827173215321502171203210) = box23817_3_gram25_run0 :=
  box23817_3_gram25_run0_eq

def box23817_3_gram25 : Tree 12 := .close 21 0x74a994a797a47461762194b064b094a7b963b0639753b382b36263526052827173215321502171203210
private theorem box23817_3_gram25_checked : box23817_3_gram25.checkToFrom row23817Orientation.signs (fun _ => false) box23817_3_gram24_left = true :=
  Tree.checkToFrom_close_eq box23817_3_gram25_run (by decide +kernel)

private def box23817_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_3_gram24_right.bind (run row23817Orientation.signs 32 0x40a9a097a076907697a4a07274614061762194b064b094a7a697a296b083b9639753b382b362b06263526152605275328032a6718271b2617451405192317621752173215321502171203210))).map Grid.toRows)
private def box23817_3_gram26_run0 : Option (Grid 12) := box23817_3_gram26_run0Rows.map Grid.ofRows
private theorem box23817_3_gram26_run0_eq : (box23817_3_gram24_right.bind (run row23817Orientation.signs 32 0x40a9a097a076907697a4a07274614061762194b064b094a7a697a296b083b9639753b382b362b06263526152605275328032a6718271b2617451405192317621752173215321502171203210)) = box23817_3_gram26_run0 := by decide +kernel

private def box23817_3_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_3_gram26_run0.bind (run row23817Orientation.signs 6 0x40a9a097a076907697a4a072))).map Grid.toRows)
private def box23817_3_gram26_run32 : Option (Grid 12) := box23817_3_gram26_run32Rows.map Grid.ofRows
private theorem box23817_3_gram26_run32_eq : (box23817_3_gram26_run0.bind (run row23817Orientation.signs 6 0x40a9a097a076907697a4a072)) = box23817_3_gram26_run32 := by decide +kernel

private theorem box23817_3_gram26_run : box23817_3_gram24_right.bind (run row23817Orientation.signs 38 0x40a9a097a076907697a4a07274614061762194b064b094a7a697a296b083b9639753b382b362b06263526152605275328032a6718271b2617451405192317621752173215321502171203210) = box23817_3_gram26_run32 :=
  run_from_eq row23817Orientation.signs 32 6 0x40a9a097a076907697a4a07274614061762194b064b094a7a697a296b083b9639753b382b362b06263526152605275328032a6718271b2617451405192317621752173215321502171203210 box23817_3_gram26_run0_eq (box23817_3_gram26_run32_eq)

def box23817_3_gram26 : Tree 12 := .close 38 0x40a9a097a076907697a4a07274614061762194b064b094a7a697a296b083b9639753b382b362b06263526152605275328032a6718271b2617451405192317621752173215321502171203210
private theorem box23817_3_gram26_checked : box23817_3_gram26.checkToFrom row23817Orientation.signs (fun _ => false) box23817_3_gram24_right = true :=
  Tree.checkToFrom_close_eq box23817_3_gram26_run (by decide +kernel)

def box23817_3_gram24 : Tree 12 := .split 6 0xb132b3828132827174517120 1 2 (72860089556494) box23817_3_gram25 box23817_3_gram26
private theorem box23817_3_gram24_checked : box23817_3_gram24.checkToFrom row23817Orientation.signs (fun _ => false) box23817_3_gram20_right = true :=
  Tree.checkToFrom_split_eq box23817_3_gram24_run box23817_3_gram24_left_eq box23817_3_gram24_right_eq box23817_3_gram25_checked box23817_3_gram26_checked

def box23817_3_gram20 : Tree 12 := .split 7 0x54619160b36263526152b3213210 0 7 (158182524710587) box23817_3_gram21 box23817_3_gram24
private theorem box23817_3_gram20_checked : box23817_3_gram20.checkToFrom row23817Orientation.signs (fun _ => false) box23817_3_gram18_right = true :=
  Tree.checkToFrom_split_eq box23817_3_gram20_run box23817_3_gram20_left_eq box23817_3_gram20_right_eq box23817_3_gram21_checked box23817_3_gram24_checked

def box23817_3_gram18 : Tree 12 := .split 4 0x7621716076217120 1 2 (65934115898709) box23817_3_gram19 box23817_3_gram20
private theorem box23817_3_gram18_checked : box23817_3_gram18.checkToFrom row23817Orientation.signs (fun _ => false) box23817_3_gram12_right = true :=
  Tree.checkToFrom_split_eq box23817_3_gram18_run box23817_3_gram18_left_eq box23817_3_gram18_right_eq box23817_3_gram19_checked box23817_3_gram20_checked

def box23817_3_gram12 : Tree 12 := .split 4 0x6152605250212160 0 7 (148765904299456) box23817_3_gram13 box23817_3_gram18
private theorem box23817_3_gram12_checked : box23817_3_gram12.checkToFrom row23817Orientation.signs (fun _ => false) box23817_3_gram11_left = true :=
  Tree.checkToFrom_split_eq box23817_3_gram12_run box23817_3_gram12_left_eq box23817_3_gram12_right_eq box23817_3_gram13_checked box23817_3_gram18_checked

private def box23817_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_3_gram11_right.bind (run row23817Orientation.signs 15 0x713242614251823121303210615254612130321061522130321021303210))).map Grid.toRows)
private def box23817_3_gram27_run0 : Option (Grid 12) := box23817_3_gram27_run0Rows.map Grid.ofRows
private theorem box23817_3_gram27_run0_eq : (box23817_3_gram11_right.bind (run row23817Orientation.signs 15 0x713242614251823121303210615254612130321061522130321021303210)) = box23817_3_gram27_run0 := by decide +kernel

private theorem box23817_3_gram27_run : box23817_3_gram11_right.bind (run row23817Orientation.signs 15 0x713242614251823121303210615254612130321061522130321021303210) = box23817_3_gram27_run0 :=
  box23817_3_gram27_run0_eq

private def box23817_3_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_3_gram27_run0 0 0 0 7 (148765904299456) false).map Grid.toRows)
private def box23817_3_gram27_left : Option (Grid 12) := box23817_3_gram27_leftRows.map Grid.ofRows
private theorem box23817_3_gram27_left_eq : splitChild? row23817Orientation.signs box23817_3_gram27_run0 0 0 0 7 (148765904299456) false = box23817_3_gram27_left := by decide +kernel

private def box23817_3_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_3_gram27_run0 0 0 0 7 (148765904299456) true).map Grid.toRows)
private def box23817_3_gram27_right : Option (Grid 12) := box23817_3_gram27_rightRows.map Grid.ofRows
private theorem box23817_3_gram27_right_eq : splitChild? row23817Orientation.signs box23817_3_gram27_run0 0 0 0 7 (148765904299456) true = box23817_3_gram27_right := by decide +kernel

private def box23817_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_3_gram27_left.bind (run row23817Orientation.signs 6 0x94a797537532745173217120))).map Grid.toRows)
private def box23817_3_gram28_run0 : Option (Grid 12) := box23817_3_gram28_run0Rows.map Grid.ofRows
private theorem box23817_3_gram28_run0_eq : (box23817_3_gram27_left.bind (run row23817Orientation.signs 6 0x94a797537532745173217120)) = box23817_3_gram28_run0 := by decide +kernel

private theorem box23817_3_gram28_run : box23817_3_gram27_left.bind (run row23817Orientation.signs 6 0x94a797537532745173217120) = box23817_3_gram28_run0 :=
  box23817_3_gram28_run0_eq

private def box23817_3_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_3_gram28_run0 0 0 1 2 (89504316852912) false).map Grid.toRows)
private def box23817_3_gram28_left : Option (Grid 12) := box23817_3_gram28_leftRows.map Grid.ofRows
private theorem box23817_3_gram28_left_eq : splitChild? row23817Orientation.signs box23817_3_gram28_run0 0 0 1 2 (89504316852912) false = box23817_3_gram28_left := by decide +kernel

private def box23817_3_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_3_gram28_run0 0 0 1 2 (89504316852912) true).map Grid.toRows)
private def box23817_3_gram28_right : Option (Grid 12) := box23817_3_gram28_rightRows.map Grid.ofRows
private theorem box23817_3_gram28_right_eq : splitChild? row23817Orientation.signs box23817_3_gram28_run0 0 0 1 2 (89504316852912) true = box23817_3_gram28_right := by decide +kernel

private def box23817_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_3_gram28_left.bind (run row23817Orientation.signs 7 0x76a99753a6717621732153217120))).map Grid.toRows)
private def box23817_3_gram29_run0 : Option (Grid 12) := box23817_3_gram29_run0Rows.map Grid.ofRows
private theorem box23817_3_gram29_run0_eq : (box23817_3_gram28_left.bind (run row23817Orientation.signs 7 0x76a99753a6717621732153217120)) = box23817_3_gram29_run0 := by decide +kernel

private theorem box23817_3_gram29_run : box23817_3_gram28_left.bind (run row23817Orientation.signs 7 0x76a99753a6717621732153217120) = box23817_3_gram29_run0 :=
  box23817_3_gram29_run0_eq

def box23817_3_gram29 : Tree 12 := .close 7 0x76a99753a6717621732153217120
private theorem box23817_3_gram29_checked : box23817_3_gram29.checkToFrom row23817Orientation.signs (fun _ => false) box23817_3_gram28_left = true :=
  Tree.checkToFrom_close_eq box23817_3_gram29_run (by decide +kernel)

private def box23817_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_3_gram28_right.bind (run row23817Orientation.signs 17 0x74a994a797a497539453753274324371426174514251732153214321213071203210))).map Grid.toRows)
private def box23817_3_gram30_run0 : Option (Grid 12) := box23817_3_gram30_run0Rows.map Grid.ofRows
private theorem box23817_3_gram30_run0_eq : (box23817_3_gram28_right.bind (run row23817Orientation.signs 17 0x74a994a797a497539453753274324371426174514251732153214321213071203210)) = box23817_3_gram30_run0 := by decide +kernel

private theorem box23817_3_gram30_run : box23817_3_gram28_right.bind (run row23817Orientation.signs 17 0x74a994a797a497539453753274324371426174514251732153214321213071203210) = box23817_3_gram30_run0 :=
  box23817_3_gram30_run0_eq

def box23817_3_gram30 : Tree 12 := .close 17 0x74a994a797a497539453753274324371426174514251732153214321213071203210
private theorem box23817_3_gram30_checked : box23817_3_gram30.checkToFrom row23817Orientation.signs (fun _ => false) box23817_3_gram28_right = true :=
  Tree.checkToFrom_close_eq box23817_3_gram30_run (by decide +kernel)

def box23817_3_gram28 : Tree 12 := .split 6 0x94a797537532745173217120 1 2 (89504316852912) box23817_3_gram29 box23817_3_gram30
private theorem box23817_3_gram28_checked : box23817_3_gram28.checkToFrom row23817Orientation.signs (fun _ => false) box23817_3_gram27_left = true :=
  Tree.checkToFrom_split_eq box23817_3_gram28_run box23817_3_gram28_left_eq box23817_3_gram28_right_eq box23817_3_gram29_checked box23817_3_gram30_checked

private def box23817_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_3_gram27_right.bind (run row23817Orientation.signs 7 0x8132827175328132827173217120))).map Grid.toRows)
private def box23817_3_gram31_run0 : Option (Grid 12) := box23817_3_gram31_run0Rows.map Grid.ofRows
private theorem box23817_3_gram31_run0_eq : (box23817_3_gram27_right.bind (run row23817Orientation.signs 7 0x8132827175328132827173217120)) = box23817_3_gram31_run0 := by decide +kernel

private theorem box23817_3_gram31_run : box23817_3_gram27_right.bind (run row23817Orientation.signs 7 0x8132827175328132827173217120) = box23817_3_gram31_run0 :=
  box23817_3_gram31_run0_eq

private def box23817_3_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_3_gram31_run0 0 0 1 2 (89504316852912) false).map Grid.toRows)
private def box23817_3_gram31_left : Option (Grid 12) := box23817_3_gram31_leftRows.map Grid.ofRows
private theorem box23817_3_gram31_left_eq : splitChild? row23817Orientation.signs box23817_3_gram31_run0 0 0 1 2 (89504316852912) false = box23817_3_gram31_left := by decide +kernel

private def box23817_3_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_3_gram31_run0 0 0 1 2 (89504316852912) true).map Grid.toRows)
private def box23817_3_gram31_right : Option (Grid 12) := box23817_3_gram31_rightRows.map Grid.ofRows
private theorem box23817_3_gram31_right_eq : splitChild? row23817Orientation.signs box23817_3_gram31_run0 0 0 1 2 (89504316852912) true = box23817_3_gram31_right := by decide +kernel

private def box23817_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_3_gram31_left.bind (run row23817Orientation.signs 32 0x764164b074a9b09894a797a4746164b0b9609460b09894a797a4986386b1745194b064b0b960b09894a7b083b96398639753b382b182b362b162b062635261526052b342753280328671827174514251405182317621542173215321502171203210))).map Grid.toRows)
private def box23817_3_gram32_run0 : Option (Grid 12) := box23817_3_gram32_run0Rows.map Grid.ofRows
private theorem box23817_3_gram32_run0_eq : (box23817_3_gram31_left.bind (run row23817Orientation.signs 32 0x764164b074a9b09894a797a4746164b0b9609460b09894a797a4986386b1745194b064b0b960b09894a7b083b96398639753b382b182b362b162b062635261526052b342753280328671827174514251405182317621542173215321502171203210)) = box23817_3_gram32_run0 := by decide +kernel

private def box23817_3_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_3_gram32_run0.bind (run row23817Orientation.signs 17 0x764164b074a9b09894a797a4746164b0b9609460b09894a797a4986386b1745194b0))).map Grid.toRows)
private def box23817_3_gram32_run32 : Option (Grid 12) := box23817_3_gram32_run32Rows.map Grid.ofRows
private theorem box23817_3_gram32_run32_eq : (box23817_3_gram32_run0.bind (run row23817Orientation.signs 17 0x764164b074a9b09894a797a4746164b0b9609460b09894a797a4986386b1745194b0)) = box23817_3_gram32_run32 := by decide +kernel

private theorem box23817_3_gram32_run : box23817_3_gram31_left.bind (run row23817Orientation.signs 49 0x764164b074a9b09894a797a4746164b0b9609460b09894a797a4986386b1745194b064b0b960b09894a7b083b96398639753b382b182b362b162b062635261526052b342753280328671827174514251405182317621542173215321502171203210) = box23817_3_gram32_run32 :=
  run_from_eq row23817Orientation.signs 32 17 0x764164b074a9b09894a797a4746164b0b9609460b09894a797a4986386b1745194b064b0b960b09894a7b083b96398639753b382b182b362b162b062635261526052b342753280328671827174514251405182317621542173215321502171203210 box23817_3_gram32_run0_eq (box23817_3_gram32_run32_eq)

def box23817_3_gram32 : Tree 12 := .close 49 0x764164b074a9b09894a797a4746164b0b9609460b09894a797a4986386b1745194b064b0b960b09894a7b083b96398639753b382b182b362b162b062635261526052b342753280328671827174514251405182317621542173215321502171203210
private theorem box23817_3_gram32_checked : box23817_3_gram32.checkToFrom row23817Orientation.signs (fun _ => false) box23817_3_gram31_left = true :=
  Tree.checkToFrom_close_eq box23817_3_gram32_run (by decide +kernel)

private def box23817_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_3_gram31_right.bind (run row23817Orientation.signs 32 0x73a4a394a37443b2b382827174614361b261426182317621732194b064b06490b960b160b9407120321074a994a7b08397539453b382b362b062635261526052b3427532543274514051823173215321432180215021213071203210))).map Grid.toRows)
private def box23817_3_gram33_run0 : Option (Grid 12) := box23817_3_gram33_run0Rows.map Grid.ofRows
private theorem box23817_3_gram33_run0_eq : (box23817_3_gram31_right.bind (run row23817Orientation.signs 32 0x73a4a394a37443b2b382827174614361b261426182317621732194b064b06490b960b160b9407120321074a994a7b08397539453b382b362b062635261526052b3427532543274514051823173215321432180215021213071203210)) = box23817_3_gram33_run0 := by decide +kernel

private def box23817_3_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_3_gram33_run0.bind (run row23817Orientation.signs 14 0x73a4a394a37443b2b382827174614361b261426182317621732194b0))).map Grid.toRows)
private def box23817_3_gram33_run32 : Option (Grid 12) := box23817_3_gram33_run32Rows.map Grid.ofRows
private theorem box23817_3_gram33_run32_eq : (box23817_3_gram33_run0.bind (run row23817Orientation.signs 14 0x73a4a394a37443b2b382827174614361b261426182317621732194b0)) = box23817_3_gram33_run32 := by decide +kernel

private theorem box23817_3_gram33_run : box23817_3_gram31_right.bind (run row23817Orientation.signs 46 0x73a4a394a37443b2b382827174614361b261426182317621732194b064b06490b960b160b9407120321074a994a7b08397539453b382b362b062635261526052b3427532543274514051823173215321432180215021213071203210) = box23817_3_gram33_run32 :=
  run_from_eq row23817Orientation.signs 32 14 0x73a4a394a37443b2b382827174614361b261426182317621732194b064b06490b960b160b9407120321074a994a7b08397539453b382b362b062635261526052b3427532543274514051823173215321432180215021213071203210 box23817_3_gram33_run0_eq (box23817_3_gram33_run32_eq)

def box23817_3_gram33 : Tree 12 := .close 46 0x73a4a394a37443b2b382827174614361b261426182317621732194b064b06490b960b160b9407120321074a994a7b08397539453b382b362b062635261526052b3427532543274514051823173215321432180215021213071203210
private theorem box23817_3_gram33_checked : box23817_3_gram33.checkToFrom row23817Orientation.signs (fun _ => false) box23817_3_gram31_right = true :=
  Tree.checkToFrom_close_eq box23817_3_gram33_run (by decide +kernel)

def box23817_3_gram31 : Tree 12 := .split 7 0x8132827175328132827173217120 1 2 (89504316852912) box23817_3_gram32 box23817_3_gram33
private theorem box23817_3_gram31_checked : box23817_3_gram31.checkToFrom row23817Orientation.signs (fun _ => false) box23817_3_gram27_right = true :=
  Tree.checkToFrom_split_eq box23817_3_gram31_run box23817_3_gram31_left_eq box23817_3_gram31_right_eq box23817_3_gram32_checked box23817_3_gram33_checked

def box23817_3_gram27 : Tree 12 := .split 15 0x713242614251823121303210615254612130321061522130321021303210 0 7 (148765904299456) box23817_3_gram28 box23817_3_gram31
private theorem box23817_3_gram27_checked : box23817_3_gram27.checkToFrom row23817Orientation.signs (fun _ => false) box23817_3_gram11_right = true :=
  Tree.checkToFrom_split_eq box23817_3_gram27_run box23817_3_gram27_left_eq box23817_3_gram27_right_eq box23817_3_gram28_checked box23817_3_gram31_checked

def box23817_3_gram11 : Tree 12 := .split 0 0x0 1 2 (79786063214280) box23817_3_gram12 box23817_3_gram27
private theorem box23817_3_gram11_checked : box23817_3_gram11.checkToFrom row23817Orientation.signs (fun _ => false) box23817_3_gram10_left = true :=
  Tree.checkToFrom_split_eq box23817_3_gram11_run box23817_3_gram11_left_eq box23817_3_gram11_right_eq box23817_3_gram12_checked box23817_3_gram27_checked

private theorem box23817_3_gram34_run : box23817_3_gram10_right.bind (run row23817Orientation.signs 0 0x0) = box23817_3_gram10_right :=
  run_from_zero row23817Orientation.signs 0 box23817_3_gram10_right

private def box23817_3_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_3_gram10_right 0 0 1 2 (79786063214280) false).map Grid.toRows)
private def box23817_3_gram34_left : Option (Grid 12) := box23817_3_gram34_leftRows.map Grid.ofRows
private theorem box23817_3_gram34_left_eq : splitChild? row23817Orientation.signs box23817_3_gram10_right 0 0 1 2 (79786063214280) false = box23817_3_gram34_left := by decide +kernel

private def box23817_3_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_3_gram10_right 0 0 1 2 (79786063214280) true).map Grid.toRows)
private def box23817_3_gram34_right : Option (Grid 12) := box23817_3_gram34_rightRows.map Grid.ofRows
private theorem box23817_3_gram34_right_eq : splitChild? row23817Orientation.signs box23817_3_gram10_right 0 0 1 2 (79786063214280) true = box23817_3_gram34_right := by decide +kernel

private def box23817_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_3_gram34_left.bind (run row23817Orientation.signs 18 0x216063526152605276215321502171607621631032102160712021536052502161203210))).map Grid.toRows)
private def box23817_3_gram35_run0 : Option (Grid 12) := box23817_3_gram35_run0Rows.map Grid.ofRows
private theorem box23817_3_gram35_run0_eq : (box23817_3_gram34_left.bind (run row23817Orientation.signs 18 0x216063526152605276215321502171607621631032102160712021536052502161203210)) = box23817_3_gram35_run0 := by decide +kernel

private theorem box23817_3_gram35_run : box23817_3_gram34_left.bind (run row23817Orientation.signs 18 0x216063526152605276215321502171607621631032102160712021536052502161203210) = box23817_3_gram35_run0 :=
  box23817_3_gram35_run0_eq

private def box23817_3_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_3_gram35_run0 0 0 0 7 (186432385943982) false).map Grid.toRows)
private def box23817_3_gram35_left : Option (Grid 12) := box23817_3_gram35_leftRows.map Grid.ofRows
private theorem box23817_3_gram35_left_eq : splitChild? row23817Orientation.signs box23817_3_gram35_run0 0 0 0 7 (186432385943982) false = box23817_3_gram35_left := by decide +kernel

private def box23817_3_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_3_gram35_run0 0 0 0 7 (186432385943982) true).map Grid.toRows)
private def box23817_3_gram35_right : Option (Grid 12) := box23817_3_gram35_rightRows.map Grid.ofRows
private theorem box23817_3_gram35_right_eq : splitChild? row23817Orientation.signs box23817_3_gram35_run0 0 0 0 7 (186432385943982) true = box23817_3_gram35_right := by decide +kernel

private def box23817_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_3_gram35_left.bind (run row23817Orientation.signs 7 0xb382827171607621716076217160))).map Grid.toRows)
private def box23817_3_gram36_run0 : Option (Grid 12) := box23817_3_gram36_run0Rows.map Grid.ofRows
private theorem box23817_3_gram36_run0_eq : (box23817_3_gram35_left.bind (run row23817Orientation.signs 7 0xb382827171607621716076217160)) = box23817_3_gram36_run0 := by decide +kernel

private theorem box23817_3_gram36_run : box23817_3_gram35_left.bind (run row23817Orientation.signs 7 0xb382827171607621716076217160) = box23817_3_gram36_run0 :=
  box23817_3_gram36_run0_eq

private def box23817_3_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_3_gram36_run0 0 0 1 2 (65934115898709) false).map Grid.toRows)
private def box23817_3_gram36_left : Option (Grid 12) := box23817_3_gram36_leftRows.map Grid.ofRows
private theorem box23817_3_gram36_left_eq : splitChild? row23817Orientation.signs box23817_3_gram36_run0 0 0 1 2 (65934115898709) false = box23817_3_gram36_left := by decide +kernel

private def box23817_3_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_3_gram36_run0 0 0 1 2 (65934115898709) true).map Grid.toRows)
private def box23817_3_gram36_right : Option (Grid 12) := box23817_3_gram36_rightRows.map Grid.ofRows
private theorem box23817_3_gram36_right_eq : splitChild? row23817Orientation.signs box23817_3_gram36_run0 0 0 1 2 (65934115898709) true = box23817_3_gram36_right := by decide +kernel

private def box23817_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_3_gram36_left.bind (run row23817Orientation.signs 32 0x97a59785987597a4a584a87498b395b385b394b384b354b3b95384b243b2b3828532753284328271746142617621b32173215321432194b064b0b9604260b1607160216073b885b6a576b76582b3b263b063b382b36263526052b5327532b1328132827154614061325176217321532160215021712061204210))).map Grid.toRows)
private def box23817_3_gram37_run0 : Option (Grid 12) := box23817_3_gram37_run0Rows.map Grid.ofRows
private theorem box23817_3_gram37_run0_eq : (box23817_3_gram36_left.bind (run row23817Orientation.signs 32 0x97a59785987597a4a584a87498b395b385b394b384b354b3b95384b243b2b3828532753284328271746142617621b32173215321432194b064b0b9604260b1607160216073b885b6a576b76582b3b263b063b382b36263526052b5327532b1328132827154614061325176217321532160215021712061204210)) = box23817_3_gram37_run0 := by decide +kernel

private def box23817_3_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_3_gram37_run0.bind (run row23817Orientation.signs 29 0x97a59785987597a4a584a87498b395b385b394b384b354b3b95384b243b2b3828532753284328271746142617621b32173215321432194b064b0))).map Grid.toRows)
private def box23817_3_gram37_run32 : Option (Grid 12) := box23817_3_gram37_run32Rows.map Grid.ofRows
private theorem box23817_3_gram37_run32_eq : (box23817_3_gram37_run0.bind (run row23817Orientation.signs 29 0x97a59785987597a4a584a87498b395b385b394b384b354b3b95384b243b2b3828532753284328271746142617621b32173215321432194b064b0)) = box23817_3_gram37_run32 := by decide +kernel

private theorem box23817_3_gram37_run : box23817_3_gram36_left.bind (run row23817Orientation.signs 61 0x97a59785987597a4a584a87498b395b385b394b384b354b3b95384b243b2b3828532753284328271746142617621b32173215321432194b064b0b9604260b1607160216073b885b6a576b76582b3b263b063b382b36263526052b5327532b1328132827154614061325176217321532160215021712061204210) = box23817_3_gram37_run32 :=
  run_from_eq row23817Orientation.signs 32 29 0x97a59785987597a4a584a87498b395b385b394b384b354b3b95384b243b2b3828532753284328271746142617621b32173215321432194b064b0b9604260b1607160216073b885b6a576b76582b3b263b063b382b36263526052b5327532b1328132827154614061325176217321532160215021712061204210 box23817_3_gram37_run0_eq (box23817_3_gram37_run32_eq)

def box23817_3_gram37 : Tree 12 := .close 61 0x97a59785987597a4a584a87498b395b385b394b384b354b3b95384b243b2b3828532753284328271746142617621b32173215321432194b064b0b9604260b1607160216073b885b6a576b76582b3b263b063b382b36263526052b5327532b1328132827154614061325176217321532160215021712061204210
private theorem box23817_3_gram37_checked : box23817_3_gram37.checkToFrom row23817Orientation.signs (fun _ => false) box23817_3_gram36_left = true :=
  Tree.checkToFrom_close_eq box23817_3_gram37_run (by decide +kernel)

private def box23817_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_3_gram36_right.bind (run row23817Orientation.signs 32 0x764074a994a797a49753753274614061762194b064b073b894a797a4b9639753b382b732753282717461b261b0614061732194b064b0716073b894a7b963b382b732b13281328271b7617461b261b0614061762164b09760716073b8b765b083b382b362b162635261526052b732b532b132813280328271762173215321502171203210))).map Grid.toRows)
private def box23817_3_gram38_run0 : Option (Grid 12) := box23817_3_gram38_run0Rows.map Grid.ofRows
private theorem box23817_3_gram38_run0_eq : (box23817_3_gram36_right.bind (run row23817Orientation.signs 32 0x764074a994a797a49753753274614061762194b064b073b894a797a4b9639753b382b732753282717461b261b0614061732194b064b0716073b894a7b963b382b732b13281328271b7617461b261b0614061762164b09760716073b8b765b083b382b362b162635261526052b732b532b132813280328271762173215321502171203210)) = box23817_3_gram38_run0 := by decide +kernel

private def box23817_3_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_3_gram38_run0.bind (run row23817Orientation.signs 32 0x764074a994a797a49753753274614061762194b064b073b894a797a4b9639753b382b732753282717461b261b0614061732194b064b0716073b894a7b963b382b732b132))).map Grid.toRows)
private def box23817_3_gram38_run32 : Option (Grid 12) := box23817_3_gram38_run32Rows.map Grid.ofRows
private theorem box23817_3_gram38_run32_eq : (box23817_3_gram38_run0.bind (run row23817Orientation.signs 32 0x764074a994a797a49753753274614061762194b064b073b894a797a4b9639753b382b732753282717461b261b0614061732194b064b0716073b894a7b963b382b732b132)) = box23817_3_gram38_run32 := by decide +kernel

private def box23817_3_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_3_gram38_run32.bind (run row23817Orientation.signs 2 0x764074a9))).map Grid.toRows)
private def box23817_3_gram38_run64 : Option (Grid 12) := box23817_3_gram38_run64Rows.map Grid.ofRows
private theorem box23817_3_gram38_run64_eq : (box23817_3_gram38_run32.bind (run row23817Orientation.signs 2 0x764074a9)) = box23817_3_gram38_run64 := by decide +kernel

private theorem box23817_3_gram38_run : box23817_3_gram36_right.bind (run row23817Orientation.signs 66 0x764074a994a797a49753753274614061762194b064b073b894a797a4b9639753b382b732753282717461b261b0614061732194b064b0716073b894a7b963b382b732b13281328271b7617461b261b0614061762164b09760716073b8b765b083b382b362b162635261526052b732b532b132813280328271762173215321502171203210) = box23817_3_gram38_run64 :=
  run_from_eq row23817Orientation.signs 32 34 0x764074a994a797a49753753274614061762194b064b073b894a797a4b9639753b382b732753282717461b261b0614061732194b064b0716073b894a7b963b382b732b13281328271b7617461b261b0614061762164b09760716073b8b765b083b382b362b162635261526052b732b532b132813280328271762173215321502171203210 box23817_3_gram38_run0_eq (run_from_eq row23817Orientation.signs 32 2 0x764074a994a797a49753753274614061762194b064b073b894a797a4b9639753b382b732753282717461b261b0614061732194b064b0716073b894a7b963b382b732b132 box23817_3_gram38_run32_eq (box23817_3_gram38_run64_eq))

def box23817_3_gram38 : Tree 12 := .close 66 0x764074a994a797a49753753274614061762194b064b073b894a797a4b9639753b382b732753282717461b261b0614061732194b064b0716073b894a7b963b382b732b13281328271b7617461b261b0614061762164b09760716073b8b765b083b382b362b162635261526052b732b532b132813280328271762173215321502171203210
private theorem box23817_3_gram38_checked : box23817_3_gram38.checkToFrom row23817Orientation.signs (fun _ => false) box23817_3_gram36_right = true :=
  Tree.checkToFrom_close_eq box23817_3_gram38_run (by decide +kernel)

def box23817_3_gram36 : Tree 12 := .split 7 0xb382827171607621716076217160 1 2 (65934115898709) box23817_3_gram37 box23817_3_gram38
private theorem box23817_3_gram36_checked : box23817_3_gram36.checkToFrom row23817Orientation.signs (fun _ => false) box23817_3_gram35_left = true :=
  Tree.checkToFrom_split_eq box23817_3_gram36_run box23817_3_gram36_left_eq box23817_3_gram36_right_eq box23817_3_gram37_checked box23817_3_gram38_checked

private def box23817_3_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_3_gram35_right.bind (run row23817Orientation.signs 25 0xb382b36263528271716032b6b263b25363b2b382b362813282717621716063106175b263b382753281328271762173217160))).map Grid.toRows)
private def box23817_3_gram39_run0 : Option (Grid 12) := box23817_3_gram39_run0Rows.map Grid.ofRows
private theorem box23817_3_gram39_run0_eq : (box23817_3_gram35_right.bind (run row23817Orientation.signs 25 0xb382b36263528271716032b6b263b25363b2b382b362813282717621716063106175b263b382753281328271762173217160)) = box23817_3_gram39_run0 := by decide +kernel

private theorem box23817_3_gram39_run : box23817_3_gram35_right.bind (run row23817Orientation.signs 25 0xb382b36263528271716032b6b263b25363b2b382b362813282717621716063106175b263b382753281328271762173217160) = box23817_3_gram39_run0 :=
  box23817_3_gram39_run0_eq

def box23817_3_gram39 : Tree 12 := .close 25 0xb382b36263528271716032b6b263b25363b2b382b362813282717621716063106175b263b382753281328271762173217160
private theorem box23817_3_gram39_checked : box23817_3_gram39.checkToFrom row23817Orientation.signs (fun _ => false) box23817_3_gram35_right = true :=
  Tree.checkToFrom_close_eq box23817_3_gram39_run (by decide +kernel)

def box23817_3_gram35 : Tree 12 := .split 18 0x216063526152605276215321502171607621631032102160712021536052502161203210 0 7 (186432385943982) box23817_3_gram36 box23817_3_gram39
private theorem box23817_3_gram35_checked : box23817_3_gram35.checkToFrom row23817Orientation.signs (fun _ => false) box23817_3_gram34_left = true :=
  Tree.checkToFrom_split_eq box23817_3_gram35_run box23817_3_gram35_left_eq box23817_3_gram35_right_eq box23817_3_gram36_checked box23817_3_gram39_checked

private def box23817_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_3_gram34_right.bind (run row23817Orientation.signs 21 0xb362635221303210b162b062615260524051532150212130321054612130321061522130321021303210))).map Grid.toRows)
private def box23817_3_gram40_run0 : Option (Grid 12) := box23817_3_gram40_run0Rows.map Grid.ofRows
private theorem box23817_3_gram40_run0_eq : (box23817_3_gram34_right.bind (run row23817Orientation.signs 21 0xb362635221303210b162b062615260524051532150212130321054612130321061522130321021303210)) = box23817_3_gram40_run0 := by decide +kernel

private theorem box23817_3_gram40_run : box23817_3_gram34_right.bind (run row23817Orientation.signs 21 0xb362635221303210b162b062615260524051532150212130321054612130321061522130321021303210) = box23817_3_gram40_run0 :=
  box23817_3_gram40_run0_eq

private def box23817_3_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_3_gram40_run0 0 0 0 7 (186432385943982) false).map Grid.toRows)
private def box23817_3_gram40_left : Option (Grid 12) := box23817_3_gram40_leftRows.map Grid.ofRows
private theorem box23817_3_gram40_left_eq : splitChild? row23817Orientation.signs box23817_3_gram40_run0 0 0 0 7 (186432385943982) false = box23817_3_gram40_left := by decide +kernel

private def box23817_3_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_3_gram40_run0 0 0 0 7 (186432385943982) true).map Grid.toRows)
private def box23817_3_gram40_right : Option (Grid 12) := box23817_3_gram40_rightRows.map Grid.ofRows
private theorem box23817_3_gram40_right_eq : splitChild? row23817Orientation.signs box23817_3_gram40_run0 0 0 0 7 (186432385943982) true = box23817_3_gram40_right := by decide +kernel

private theorem box23817_3_gram41_run : box23817_3_gram40_left.bind (run row23817Orientation.signs 0 0x0) = box23817_3_gram40_left :=
  run_from_zero row23817Orientation.signs 0 box23817_3_gram40_left

private def box23817_3_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_3_gram40_left 0 0 1 2 (89504316852912) false).map Grid.toRows)
private def box23817_3_gram41_left : Option (Grid 12) := box23817_3_gram41_leftRows.map Grid.ofRows
private theorem box23817_3_gram41_left_eq : splitChild? row23817Orientation.signs box23817_3_gram40_left 0 0 1 2 (89504316852912) false = box23817_3_gram41_left := by decide +kernel

private def box23817_3_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_3_gram40_left 0 0 1 2 (89504316852912) true).map Grid.toRows)
private def box23817_3_gram41_right : Option (Grid 12) := box23817_3_gram41_rightRows.map Grid.ofRows
private theorem box23817_3_gram41_right_eq : splitChild? row23817Orientation.signs box23817_3_gram40_left 0 0 1 2 (89504316852912) true = box23817_3_gram41_right := by decide +kernel

private def box23817_3_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_3_gram41_left.bind (run row23817Orientation.signs 20 0x74a994a797a4975375327461762194b064b0b083b963b382b3626352803282717321532171203210))).map Grid.toRows)
private def box23817_3_gram42_run0 : Option (Grid 12) := box23817_3_gram42_run0Rows.map Grid.ofRows
private theorem box23817_3_gram42_run0_eq : (box23817_3_gram41_left.bind (run row23817Orientation.signs 20 0x74a994a797a4975375327461762194b064b0b083b963b382b3626352803282717321532171203210)) = box23817_3_gram42_run0 := by decide +kernel

private theorem box23817_3_gram42_run : box23817_3_gram41_left.bind (run row23817Orientation.signs 20 0x74a994a797a4975375327461762194b064b0b083b963b382b3626352803282717321532171203210) = box23817_3_gram42_run0 :=
  box23817_3_gram42_run0_eq

def box23817_3_gram42 : Tree 12 := .close 20 0x74a994a797a4975375327461762194b064b0b083b963b382b3626352803282717321532171203210
private theorem box23817_3_gram42_checked : box23817_3_gram42.checkToFrom row23817Orientation.signs (fun _ => false) box23817_3_gram41_left = true :=
  Tree.checkToFrom_close_eq box23817_3_gram42_run (by decide +kernel)

private def box23817_3_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_3_gram41_right.bind (run row23817Orientation.signs 29 0x97a4746194b064b0b96094a790b3b083b9639753b382b362b0626352615260527532803282717451405176217521732153215021213071203210))).map Grid.toRows)
private def box23817_3_gram43_run0 : Option (Grid 12) := box23817_3_gram43_run0Rows.map Grid.ofRows
private theorem box23817_3_gram43_run0_eq : (box23817_3_gram41_right.bind (run row23817Orientation.signs 29 0x97a4746194b064b0b96094a790b3b083b9639753b382b362b0626352615260527532803282717451405176217521732153215021213071203210)) = box23817_3_gram43_run0 := by decide +kernel

private theorem box23817_3_gram43_run : box23817_3_gram41_right.bind (run row23817Orientation.signs 29 0x97a4746194b064b0b96094a790b3b083b9639753b382b362b0626352615260527532803282717451405176217521732153215021213071203210) = box23817_3_gram43_run0 :=
  box23817_3_gram43_run0_eq

def box23817_3_gram43 : Tree 12 := .close 29 0x97a4746194b064b0b96094a790b3b083b9639753b382b362b0626352615260527532803282717451405176217521732153215021213071203210
private theorem box23817_3_gram43_checked : box23817_3_gram43.checkToFrom row23817Orientation.signs (fun _ => false) box23817_3_gram41_right = true :=
  Tree.checkToFrom_close_eq box23817_3_gram43_run (by decide +kernel)

def box23817_3_gram41 : Tree 12 := .split 0 0x0 1 2 (89504316852912) box23817_3_gram42 box23817_3_gram43
private theorem box23817_3_gram41_checked : box23817_3_gram41.checkToFrom row23817Orientation.signs (fun _ => false) box23817_3_gram40_left = true :=
  Tree.checkToFrom_split_eq box23817_3_gram41_run box23817_3_gram41_left_eq box23817_3_gram41_right_eq box23817_3_gram42_checked box23817_3_gram43_checked

private def box23817_3_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_3_gram40_right.bind (run row23817Orientation.signs 32 0x74a994a797a4746194b064b0b960976094a797b390b3b783b083b953b382b7328032827174614061762164b09760716073b882b390b3b083b963b263b38280328271b761762173207120))).map Grid.toRows)
private def box23817_3_gram44_run0 : Option (Grid 12) := box23817_3_gram44_run0Rows.map Grid.ofRows
private theorem box23817_3_gram44_run0_eq : (box23817_3_gram40_right.bind (run row23817Orientation.signs 32 0x74a994a797a4746194b064b0b960976094a797b390b3b783b083b953b382b7328032827174614061762164b09760716073b882b390b3b083b963b263b38280328271b761762173207120)) = box23817_3_gram44_run0 := by decide +kernel

private def box23817_3_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_3_gram44_run0.bind (run row23817Orientation.signs 5 0x74a994a797a4746194b0))).map Grid.toRows)
private def box23817_3_gram44_run32 : Option (Grid 12) := box23817_3_gram44_run32Rows.map Grid.ofRows
private theorem box23817_3_gram44_run32_eq : (box23817_3_gram44_run0.bind (run row23817Orientation.signs 5 0x74a994a797a4746194b0)) = box23817_3_gram44_run32 := by decide +kernel

private theorem box23817_3_gram44_run : box23817_3_gram40_right.bind (run row23817Orientation.signs 37 0x74a994a797a4746194b064b0b960976094a797b390b3b783b083b953b382b7328032827174614061762164b09760716073b882b390b3b083b963b263b38280328271b761762173207120) = box23817_3_gram44_run32 :=
  run_from_eq row23817Orientation.signs 32 5 0x74a994a797a4746194b064b0b960976094a797b390b3b783b083b953b382b7328032827174614061762164b09760716073b882b390b3b083b963b263b38280328271b761762173207120 box23817_3_gram44_run0_eq (box23817_3_gram44_run32_eq)

def box23817_3_gram44 : Tree 12 := .close 37 0x74a994a797a4746194b064b0b960976094a797b390b3b783b083b953b382b7328032827174614061762164b09760716073b882b390b3b083b963b263b38280328271b761762173207120
private theorem box23817_3_gram44_checked : box23817_3_gram44.checkToFrom row23817Orientation.signs (fun _ => false) box23817_3_gram40_right = true :=
  Tree.checkToFrom_close_eq box23817_3_gram44_run (by decide +kernel)

def box23817_3_gram40 : Tree 12 := .split 21 0xb362635221303210b162b062615260524051532150212130321054612130321061522130321021303210 0 7 (186432385943982) box23817_3_gram41 box23817_3_gram44
private theorem box23817_3_gram40_checked : box23817_3_gram40.checkToFrom row23817Orientation.signs (fun _ => false) box23817_3_gram34_right = true :=
  Tree.checkToFrom_split_eq box23817_3_gram40_run box23817_3_gram40_left_eq box23817_3_gram40_right_eq box23817_3_gram41_checked box23817_3_gram44_checked

def box23817_3_gram34 : Tree 12 := .split 0 0x0 1 2 (79786063214280) box23817_3_gram35 box23817_3_gram40
private theorem box23817_3_gram34_checked : box23817_3_gram34.checkToFrom row23817Orientation.signs (fun _ => false) box23817_3_gram10_right = true :=
  Tree.checkToFrom_split_eq box23817_3_gram34_run box23817_3_gram34_left_eq box23817_3_gram34_right_eq box23817_3_gram35_checked box23817_3_gram40_checked

def box23817_3_gram10 : Tree 12 := .split 0 0x0 0 7 (167599145121719) box23817_3_gram11 box23817_3_gram34
private theorem box23817_3_gram10_checked : box23817_3_gram10.checkToFrom row23817Orientation.signs (fun _ => false) box23817_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box23817_3_gram10_run box23817_3_gram10_left_eq box23817_3_gram10_right_eq box23817_3_gram11_checked box23817_3_gram34_checked

def box23817_3_gram0 : Tree 12 := .split 1 0xb062 0 7 (129932663477193) box23817_3_gram1 box23817_3_gram10
private theorem box23817_3_gram0_checked : box23817_3_gram0.checkToFrom row23817Orientation.signs (fun _ => false) box23817_3_start = true :=
  Tree.checkToFrom_split_eq box23817_3_gram0_run box23817_3_gram0_left_eq box23817_3_gram0_right_eq box23817_3_gram1_checked box23817_3_gram10_checked

def box23817_3 : CoherenceTree 12 := .box box23817_3_gram0

theorem box23817_3_checked : box23817_3.withAngles row23817Pattern row23817Orientation.signs row23817Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23817Pattern) (s := row23817Orientation.signs) (cuts := row23817Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box23817_3_gram0)
    box23817_3_start_eq box23817_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
