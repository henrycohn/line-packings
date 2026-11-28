module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12129Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12129Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12129 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12129_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12129Pattern row12129Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box12129_13_start : Option (Grid 12) := box12129_13_startRows.map Grid.ofRows
private theorem box12129_13_start_eq : (some (angleStart row12129Pattern row12129Cuts (208590549928640, 208959985835573))) = box12129_13_start := by decide +kernel

private def box12129_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_13_start.bind (run row12129Orientation.signs 4 0x63b7429621303210))).map Grid.toRows)
private def box12129_13_gram0_run0 : Option (Grid 12) := box12129_13_gram0_run0Rows.map Grid.ofRows
private theorem box12129_13_gram0_run0_eq : (box12129_13_start.bind (run row12129Orientation.signs 4 0x63b7429621303210)) = box12129_13_gram0_run0 := by decide +kernel

private theorem box12129_13_gram0_run : box12129_13_start.bind (run row12129Orientation.signs 4 0x63b7429621303210) = box12129_13_gram0_run0 :=
  box12129_13_gram0_run0_eq

private def box12129_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_13_gram0_run0 0 0 3 10 (-118321138968951) false).map Grid.toRows)
private def box12129_13_gram0_left : Option (Grid 12) := box12129_13_gram0_leftRows.map Grid.ofRows
private theorem box12129_13_gram0_left_eq : splitChild? row12129Orientation.signs box12129_13_gram0_run0 0 0 3 10 (-118321138968951) false = box12129_13_gram0_left := by decide +kernel

private def box12129_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_13_gram0_run0 0 0 3 10 (-118321138968951) true).map Grid.toRows)
private def box12129_13_gram0_right : Option (Grid 12) := box12129_13_gram0_rightRows.map Grid.ofRows
private theorem box12129_13_gram0_right_eq : splitChild? row12129Orientation.signs box12129_13_gram0_run0 0 0 3 10 (-118321138968951) true = box12129_13_gram0_right := by decide +kernel

private def box12129_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_13_gram0_left.bind (run row12129Orientation.signs 2 0x63a743a7))).map Grid.toRows)
private def box12129_13_gram1_run0 : Option (Grid 12) := box12129_13_gram1_run0Rows.map Grid.ofRows
private theorem box12129_13_gram1_run0_eq : (box12129_13_gram0_left.bind (run row12129Orientation.signs 2 0x63a743a7)) = box12129_13_gram1_run0 := by decide +kernel

private theorem box12129_13_gram1_run : box12129_13_gram0_left.bind (run row12129Orientation.signs 2 0x63a743a7) = box12129_13_gram1_run0 :=
  box12129_13_gram1_run0_eq

private def box12129_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_13_gram1_run0 0 0 3 4 (80525911158842) false).map Grid.toRows)
private def box12129_13_gram1_left : Option (Grid 12) := box12129_13_gram1_leftRows.map Grid.ofRows
private theorem box12129_13_gram1_left_eq : splitChild? row12129Orientation.signs box12129_13_gram1_run0 0 0 3 4 (80525911158842) false = box12129_13_gram1_left := by decide +kernel

private def box12129_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_13_gram1_run0 0 0 3 4 (80525911158842) true).map Grid.toRows)
private def box12129_13_gram1_right : Option (Grid 12) := box12129_13_gram1_rightRows.map Grid.ofRows
private theorem box12129_13_gram1_right_eq : splitChild? row12129Orientation.signs box12129_13_gram1_run0 0 0 3 4 (80525911158842) true = box12129_13_gram1_right := by decide +kernel

private def box12129_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_13_gram1_left.bind (run row12129Orientation.signs 1 0x6374))).map Grid.toRows)
private def box12129_13_gram2_run0 : Option (Grid 12) := box12129_13_gram2_run0Rows.map Grid.ofRows
private theorem box12129_13_gram2_run0_eq : (box12129_13_gram1_left.bind (run row12129Orientation.signs 1 0x6374)) = box12129_13_gram2_run0 := by decide +kernel

private theorem box12129_13_gram2_run : box12129_13_gram1_left.bind (run row12129Orientation.signs 1 0x6374) = box12129_13_gram2_run0 :=
  box12129_13_gram2_run0_eq

private def box12129_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_13_gram2_run0 0 0 3 10 (-163640562402262) false).map Grid.toRows)
private def box12129_13_gram2_left : Option (Grid 12) := box12129_13_gram2_leftRows.map Grid.ofRows
private theorem box12129_13_gram2_left_eq : splitChild? row12129Orientation.signs box12129_13_gram2_run0 0 0 3 10 (-163640562402262) false = box12129_13_gram2_left := by decide +kernel

private def box12129_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_13_gram2_run0 0 0 3 10 (-163640562402262) true).map Grid.toRows)
private def box12129_13_gram2_right : Option (Grid 12) := box12129_13_gram2_rightRows.map Grid.ofRows
private theorem box12129_13_gram2_right_eq : splitChild? row12129Orientation.signs box12129_13_gram2_run0 0 0 3 10 (-163640562402262) true = box12129_13_gram2_right := by decide +kernel

private def box12129_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_13_gram2_left.bind (run row12129Orientation.signs 20 0x30744073704340317430431070baa07340737063a043604343a1b0314031b3a743a7b1a7b1a3a173))).map Grid.toRows)
private def box12129_13_gram3_run0 : Option (Grid 12) := box12129_13_gram3_run0Rows.map Grid.ofRows
private theorem box12129_13_gram3_run0_eq : (box12129_13_gram2_left.bind (run row12129Orientation.signs 20 0x30744073704340317430431070baa07340737063a043604343a1b0314031b3a743a7b1a7b1a3a173)) = box12129_13_gram3_run0 := by decide +kernel

private theorem box12129_13_gram3_run : box12129_13_gram2_left.bind (run row12129Orientation.signs 20 0x30744073704340317430431070baa07340737063a043604343a1b0314031b3a743a7b1a7b1a3a173) = box12129_13_gram3_run0 :=
  box12129_13_gram3_run0_eq

def box12129_13_gram3 : Tree 12 := .close 20 0x30744073704340317430431070baa07340737063a043604343a1b0314031b3a743a7b1a7b1a3a173
private theorem box12129_13_gram3_checked : box12129_13_gram3.checkToFrom row12129Orientation.signs (fun _ => false) box12129_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box12129_13_gram3_run (by decide +kernel)

private theorem box12129_13_gram4_run : box12129_13_gram2_right.bind (run row12129Orientation.signs 0 0x0) = box12129_13_gram2_right :=
  run_from_zero row12129Orientation.signs 0 box12129_13_gram2_right

private def box12129_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_13_gram2_right 0 0 3 4 (54104101630585) false).map Grid.toRows)
private def box12129_13_gram4_left : Option (Grid 12) := box12129_13_gram4_leftRows.map Grid.ofRows
private theorem box12129_13_gram4_left_eq : splitChild? row12129Orientation.signs box12129_13_gram2_right 0 0 3 4 (54104101630585) false = box12129_13_gram4_left := by decide +kernel

private def box12129_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_13_gram2_right 0 0 3 4 (54104101630585) true).map Grid.toRows)
private def box12129_13_gram4_right : Option (Grid 12) := box12129_13_gram4_rightRows.map Grid.ofRows
private theorem box12129_13_gram4_right_eq : splitChild? row12129Orientation.signs box12129_13_gram2_right 0 0 3 4 (54104101630585) true = box12129_13_gram4_right := by decide +kernel

private def box12129_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_13_gram4_left.bind (run row12129Orientation.signs 7 0x7043403143104073706360434031))).map Grid.toRows)
private def box12129_13_gram5_run0 : Option (Grid 12) := box12129_13_gram5_run0Rows.map Grid.ofRows
private theorem box12129_13_gram5_run0_eq : (box12129_13_gram4_left.bind (run row12129Orientation.signs 7 0x7043403143104073706360434031)) = box12129_13_gram5_run0 := by decide +kernel

private theorem box12129_13_gram5_run : box12129_13_gram4_left.bind (run row12129Orientation.signs 7 0x7043403143104073706360434031) = box12129_13_gram5_run0 :=
  box12129_13_gram5_run0_eq

def box12129_13_gram5 : Tree 12 := .close 7 0x7043403143104073706360434031
private theorem box12129_13_gram5_checked : box12129_13_gram5.checkToFrom row12129Orientation.signs (fun _ => false) box12129_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box12129_13_gram5_run (by decide +kernel)

private def box12129_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_13_gram4_right.bind (run row12129Orientation.signs 4 0x7063704360434031))).map Grid.toRows)
private def box12129_13_gram6_run0 : Option (Grid 12) := box12129_13_gram6_run0Rows.map Grid.ofRows
private theorem box12129_13_gram6_run0_eq : (box12129_13_gram4_right.bind (run row12129Orientation.signs 4 0x7063704360434031)) = box12129_13_gram6_run0 := by decide +kernel

private theorem box12129_13_gram6_run : box12129_13_gram4_right.bind (run row12129Orientation.signs 4 0x7063704360434031) = box12129_13_gram6_run0 :=
  box12129_13_gram6_run0_eq

def box12129_13_gram6 : Tree 12 := .close 4 0x7063704360434031
private theorem box12129_13_gram6_checked : box12129_13_gram6.checkToFrom row12129Orientation.signs (fun _ => false) box12129_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box12129_13_gram6_run (by decide +kernel)

def box12129_13_gram4 : Tree 12 := .split 0 0x0 3 4 (54104101630585) box12129_13_gram5 box12129_13_gram6
private theorem box12129_13_gram4_checked : box12129_13_gram4.checkToFrom row12129Orientation.signs (fun _ => false) box12129_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box12129_13_gram4_run box12129_13_gram4_left_eq box12129_13_gram4_right_eq box12129_13_gram5_checked box12129_13_gram6_checked

def box12129_13_gram2 : Tree 12 := .split 1 0x6374 3 10 (-163640562402262) box12129_13_gram3 box12129_13_gram4
private theorem box12129_13_gram2_checked : box12129_13_gram2.checkToFrom row12129Orientation.signs (fun _ => false) box12129_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box12129_13_gram2_run box12129_13_gram2_left_eq box12129_13_gram2_right_eq box12129_13_gram3_checked box12129_13_gram4_checked

private def box12129_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_13_gram1_right.bind (run row12129Orientation.signs 3 0x432042a34031))).map Grid.toRows)
private def box12129_13_gram7_run0 : Option (Grid 12) := box12129_13_gram7_run0Rows.map Grid.ofRows
private theorem box12129_13_gram7_run0_eq : (box12129_13_gram1_right.bind (run row12129Orientation.signs 3 0x432042a34031)) = box12129_13_gram7_run0 := by decide +kernel

private theorem box12129_13_gram7_run : box12129_13_gram1_right.bind (run row12129Orientation.signs 3 0x432042a34031) = box12129_13_gram7_run0 :=
  box12129_13_gram7_run0_eq

def box12129_13_gram7 : Tree 12 := .close 3 0x432042a34031
private theorem box12129_13_gram7_checked : box12129_13_gram7.checkToFrom row12129Orientation.signs (fun _ => false) box12129_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box12129_13_gram7_run (by decide +kernel)

def box12129_13_gram1 : Tree 12 := .split 2 0x63a743a7 3 4 (80525911158842) box12129_13_gram2 box12129_13_gram7
private theorem box12129_13_gram1_checked : box12129_13_gram1.checkToFrom row12129Orientation.signs (fun _ => false) box12129_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box12129_13_gram1_run box12129_13_gram1_left_eq box12129_13_gram1_right_eq box12129_13_gram2_checked box12129_13_gram7_checked

private theorem box12129_13_gram8_run : box12129_13_gram0_right.bind (run row12129Orientation.signs 0 0x0) = box12129_13_gram0_right :=
  run_from_zero row12129Orientation.signs 0 box12129_13_gram0_right

private def box12129_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_13_gram0_right 0 0 3 4 (115210183657349) false).map Grid.toRows)
private def box12129_13_gram8_left : Option (Grid 12) := box12129_13_gram8_leftRows.map Grid.ofRows
private theorem box12129_13_gram8_left_eq : splitChild? row12129Orientation.signs box12129_13_gram0_right 0 0 3 4 (115210183657349) false = box12129_13_gram8_left := by decide +kernel

private def box12129_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_13_gram0_right 0 0 3 4 (115210183657349) true).map Grid.toRows)
private def box12129_13_gram8_right : Option (Grid 12) := box12129_13_gram8_rightRows.map Grid.ofRows
private theorem box12129_13_gram8_right_eq : splitChild? row12129Orientation.signs box12129_13_gram0_right 0 0 3 4 (115210183657349) true = box12129_13_gram8_right := by decide +kernel

private theorem box12129_13_gram9_run : box12129_13_gram8_left.bind (run row12129Orientation.signs 0 0x0) = box12129_13_gram8_left :=
  run_from_zero row12129Orientation.signs 0 box12129_13_gram8_left

private def box12129_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_13_gram8_left 0 0 3 10 (-73001715535640) false).map Grid.toRows)
private def box12129_13_gram9_left : Option (Grid 12) := box12129_13_gram9_leftRows.map Grid.ofRows
private theorem box12129_13_gram9_left_eq : splitChild? row12129Orientation.signs box12129_13_gram8_left 0 0 3 10 (-73001715535640) false = box12129_13_gram9_left := by decide +kernel

private def box12129_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_13_gram8_left 0 0 3 10 (-73001715535640) true).map Grid.toRows)
private def box12129_13_gram9_right : Option (Grid 12) := box12129_13_gram9_rightRows.map Grid.ofRows
private theorem box12129_13_gram9_right_eq : splitChild? row12129Orientation.signs box12129_13_gram8_left 0 0 3 10 (-73001715535640) true = box12129_13_gram9_right := by decide +kernel

private theorem box12129_13_gram10_run : box12129_13_gram9_left.bind (run row12129Orientation.signs 0 0x0) = box12129_13_gram9_left :=
  run_from_zero row12129Orientation.signs 0 box12129_13_gram9_left

private def box12129_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_13_gram9_left 0 0 3 4 (71446237879838) false).map Grid.toRows)
private def box12129_13_gram10_left : Option (Grid 12) := box12129_13_gram10_leftRows.map Grid.ofRows
private theorem box12129_13_gram10_left_eq : splitChild? row12129Orientation.signs box12129_13_gram9_left 0 0 3 4 (71446237879838) false = box12129_13_gram10_left := by decide +kernel

private def box12129_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_13_gram9_left 0 0 3 4 (71446237879838) true).map Grid.toRows)
private def box12129_13_gram10_right : Option (Grid 12) := box12129_13_gram10_rightRows.map Grid.ofRows
private theorem box12129_13_gram10_right_eq : splitChild? row12129Orientation.signs box12129_13_gram9_left 0 0 3 4 (71446237879838) true = box12129_13_gram10_right := by decide +kernel

private def box12129_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_13_gram10_left.bind (run row12129Orientation.signs 12 0x403143704310407370434031431040737063604363744031))).map Grid.toRows)
private def box12129_13_gram11_run0 : Option (Grid 12) := box12129_13_gram11_run0Rows.map Grid.ofRows
private theorem box12129_13_gram11_run0_eq : (box12129_13_gram10_left.bind (run row12129Orientation.signs 12 0x403143704310407370434031431040737063604363744031)) = box12129_13_gram11_run0 := by decide +kernel

private theorem box12129_13_gram11_run : box12129_13_gram10_left.bind (run row12129Orientation.signs 12 0x403143704310407370434031431040737063604363744031) = box12129_13_gram11_run0 :=
  box12129_13_gram11_run0_eq

def box12129_13_gram11 : Tree 12 := .close 12 0x403143704310407370434031431040737063604363744031
private theorem box12129_13_gram11_checked : box12129_13_gram11.checkToFrom row12129Orientation.signs (fun _ => false) box12129_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box12129_13_gram11_run (by decide +kernel)

private def box12129_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_13_gram10_right.bind (run row12129Orientation.signs 10 0x3062634260424231421021303240214042104031))).map Grid.toRows)
private def box12129_13_gram12_run0 : Option (Grid 12) := box12129_13_gram12_run0Rows.map Grid.ofRows
private theorem box12129_13_gram12_run0_eq : (box12129_13_gram10_right.bind (run row12129Orientation.signs 10 0x3062634260424231421021303240214042104031)) = box12129_13_gram12_run0 := by decide +kernel

private theorem box12129_13_gram12_run : box12129_13_gram10_right.bind (run row12129Orientation.signs 10 0x3062634260424231421021303240214042104031) = box12129_13_gram12_run0 :=
  box12129_13_gram12_run0_eq

def box12129_13_gram12 : Tree 12 := .close 10 0x3062634260424231421021303240214042104031
private theorem box12129_13_gram12_checked : box12129_13_gram12.checkToFrom row12129Orientation.signs (fun _ => false) box12129_13_gram10_right = true :=
  Tree.checkToFrom_close_eq box12129_13_gram12_run (by decide +kernel)

def box12129_13_gram10 : Tree 12 := .split 0 0x0 3 4 (71446237879838) box12129_13_gram11 box12129_13_gram12
private theorem box12129_13_gram10_checked : box12129_13_gram10.checkToFrom row12129Orientation.signs (fun _ => false) box12129_13_gram9_left = true :=
  Tree.checkToFrom_split_eq box12129_13_gram10_run box12129_13_gram10_left_eq box12129_13_gram10_right_eq box12129_13_gram11_checked box12129_13_gram12_checked

private theorem box12129_13_gram13_run : box12129_13_gram9_right.bind (run row12129Orientation.signs 0 0x0) = box12129_13_gram9_right :=
  run_from_zero row12129Orientation.signs 0 box12129_13_gram9_right

private def box12129_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_13_gram9_right 0 0 3 4 (71446237879838) false).map Grid.toRows)
private def box12129_13_gram13_left : Option (Grid 12) := box12129_13_gram13_leftRows.map Grid.ofRows
private theorem box12129_13_gram13_left_eq : splitChild? row12129Orientation.signs box12129_13_gram9_right 0 0 3 4 (71446237879838) false = box12129_13_gram13_left := by decide +kernel

private def box12129_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_13_gram9_right 0 0 3 4 (71446237879838) true).map Grid.toRows)
private def box12129_13_gram13_right : Option (Grid 12) := box12129_13_gram13_rightRows.map Grid.ofRows
private theorem box12129_13_gram13_right_eq : splitChild? row12129Orientation.signs box12129_13_gram9_right 0 0 3 4 (71446237879838) true = box12129_13_gram13_right := by decide +kernel

private def box12129_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_13_gram13_left.bind (run row12129Orientation.signs 12 0x403143704310407370434031431040737063604363744031))).map Grid.toRows)
private def box12129_13_gram14_run0 : Option (Grid 12) := box12129_13_gram14_run0Rows.map Grid.ofRows
private theorem box12129_13_gram14_run0_eq : (box12129_13_gram13_left.bind (run row12129Orientation.signs 12 0x403143704310407370434031431040737063604363744031)) = box12129_13_gram14_run0 := by decide +kernel

private theorem box12129_13_gram14_run : box12129_13_gram13_left.bind (run row12129Orientation.signs 12 0x403143704310407370434031431040737063604363744031) = box12129_13_gram14_run0 :=
  box12129_13_gram14_run0_eq

def box12129_13_gram14 : Tree 12 := .close 12 0x403143704310407370434031431040737063604363744031
private theorem box12129_13_gram14_checked : box12129_13_gram14.checkToFrom row12129Orientation.signs (fun _ => false) box12129_13_gram13_left = true :=
  Tree.checkToFrom_close_eq box12129_13_gram14_run (by decide +kernel)

private def box12129_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_13_gram13_right.bind (run row12129Orientation.signs 10 0x3062634260424231421021303240214042104031))).map Grid.toRows)
private def box12129_13_gram15_run0 : Option (Grid 12) := box12129_13_gram15_run0Rows.map Grid.ofRows
private theorem box12129_13_gram15_run0_eq : (box12129_13_gram13_right.bind (run row12129Orientation.signs 10 0x3062634260424231421021303240214042104031)) = box12129_13_gram15_run0 := by decide +kernel

private theorem box12129_13_gram15_run : box12129_13_gram13_right.bind (run row12129Orientation.signs 10 0x3062634260424231421021303240214042104031) = box12129_13_gram15_run0 :=
  box12129_13_gram15_run0_eq

def box12129_13_gram15 : Tree 12 := .close 10 0x3062634260424231421021303240214042104031
private theorem box12129_13_gram15_checked : box12129_13_gram15.checkToFrom row12129Orientation.signs (fun _ => false) box12129_13_gram13_right = true :=
  Tree.checkToFrom_close_eq box12129_13_gram15_run (by decide +kernel)

def box12129_13_gram13 : Tree 12 := .split 0 0x0 3 4 (71446237879838) box12129_13_gram14 box12129_13_gram15
private theorem box12129_13_gram13_checked : box12129_13_gram13.checkToFrom row12129Orientation.signs (fun _ => false) box12129_13_gram9_right = true :=
  Tree.checkToFrom_split_eq box12129_13_gram13_run box12129_13_gram13_left_eq box12129_13_gram13_right_eq box12129_13_gram14_checked box12129_13_gram15_checked

def box12129_13_gram9 : Tree 12 := .split 0 0x0 3 10 (-73001715535640) box12129_13_gram10 box12129_13_gram13
private theorem box12129_13_gram9_checked : box12129_13_gram9.checkToFrom row12129Orientation.signs (fun _ => false) box12129_13_gram8_left = true :=
  Tree.checkToFrom_split_eq box12129_13_gram9_run box12129_13_gram9_left_eq box12129_13_gram9_right_eq box12129_13_gram10_checked box12129_13_gram13_checked

private def box12129_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_13_gram8_right.bind (run row12129Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12129_13_gram16_run0 : Option (Grid 12) := box12129_13_gram16_run0Rows.map Grid.ofRows
private theorem box12129_13_gram16_run0_eq : (box12129_13_gram8_right.bind (run row12129Orientation.signs 1 0x3041)) = box12129_13_gram16_run0 := by decide +kernel

private theorem box12129_13_gram16_run : box12129_13_gram8_right.bind (run row12129Orientation.signs 1 0x3041) = box12129_13_gram16_run0 :=
  box12129_13_gram16_run0_eq

def box12129_13_gram16 : Tree 12 := .close 1 0x3041
private theorem box12129_13_gram16_checked : box12129_13_gram16.checkToFrom row12129Orientation.signs (fun _ => false) box12129_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box12129_13_gram16_run (by decide +kernel)

def box12129_13_gram8 : Tree 12 := .split 0 0x0 3 4 (115210183657349) box12129_13_gram9 box12129_13_gram16
private theorem box12129_13_gram8_checked : box12129_13_gram8.checkToFrom row12129Orientation.signs (fun _ => false) box12129_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box12129_13_gram8_run box12129_13_gram8_left_eq box12129_13_gram8_right_eq box12129_13_gram9_checked box12129_13_gram16_checked

def box12129_13_gram0 : Tree 12 := .split 4 0x63b7429621303210 3 10 (-118321138968951) box12129_13_gram1 box12129_13_gram8
private theorem box12129_13_gram0_checked : box12129_13_gram0.checkToFrom row12129Orientation.signs (fun _ => false) box12129_13_start = true :=
  Tree.checkToFrom_split_eq box12129_13_gram0_run box12129_13_gram0_left_eq box12129_13_gram0_right_eq box12129_13_gram1_checked box12129_13_gram8_checked

def box12129_13 : CoherenceTree 12 := .box box12129_13_gram0

theorem box12129_13_checked : box12129_13.withAngles row12129Pattern row12129Orientation.signs row12129Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12129Pattern) (s := row12129Orientation.signs) (cuts := row12129Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box12129_13_gram0)
    box12129_13_start_eq box12129_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
