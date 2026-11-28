module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12132Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12132Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12132 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12132_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12132Pattern row12132Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box12132_13_start : Option (Grid 12) := box12132_13_startRows.map Grid.ofRows
private theorem box12132_13_start_eq : (some (angleStart row12132Pattern row12132Cuts (208590549928640, 208959985835573))) = box12132_13_start := by decide +kernel

private def box12132_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_start.bind (run row12132Orientation.signs 12 0x21303210a1942130321091a4a19421303210a89551a42130))).map Grid.toRows)
private def box12132_13_gram0_run0 : Option (Grid 12) := box12132_13_gram0_run0Rows.map Grid.ofRows
private theorem box12132_13_gram0_run0_eq : (box12132_13_start.bind (run row12132Orientation.signs 12 0x21303210a1942130321091a4a19421303210a89551a42130)) = box12132_13_gram0_run0 := by decide +kernel

private theorem box12132_13_gram0_run : box12132_13_start.bind (run row12132Orientation.signs 12 0x21303210a1942130321091a4a19421303210a89551a42130) = box12132_13_gram0_run0 :=
  box12132_13_gram0_run0_eq

private def box12132_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram0_run0 0 0 1 5 (22675128051033) false).map Grid.toRows)
private def box12132_13_gram0_left : Option (Grid 12) := box12132_13_gram0_leftRows.map Grid.ofRows
private theorem box12132_13_gram0_left_eq : splitChild? row12132Orientation.signs box12132_13_gram0_run0 0 0 1 5 (22675128051033) false = box12132_13_gram0_left := by decide +kernel

private def box12132_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram0_run0 0 0 1 5 (22675128051033) true).map Grid.toRows)
private def box12132_13_gram0_right : Option (Grid 12) := box12132_13_gram0_rightRows.map Grid.ofRows
private theorem box12132_13_gram0_right_eq : splitChild? row12132Orientation.signs box12132_13_gram0_run0 0 0 1 5 (22675128051033) true = box12132_13_gram0_right := by decide +kernel

private theorem box12132_13_gram1_run : box12132_13_gram0_left.bind (run row12132Orientation.signs 0 0x0) = box12132_13_gram0_left :=
  run_from_zero row12132Orientation.signs 0 box12132_13_gram0_left

private def box12132_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram0_left 0 0 1 5 (-70467300841237) false).map Grid.toRows)
private def box12132_13_gram1_left : Option (Grid 12) := box12132_13_gram1_leftRows.map Grid.ofRows
private theorem box12132_13_gram1_left_eq : splitChild? row12132Orientation.signs box12132_13_gram0_left 0 0 1 5 (-70467300841237) false = box12132_13_gram1_left := by decide +kernel

private def box12132_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram0_left 0 0 1 5 (-70467300841237) true).map Grid.toRows)
private def box12132_13_gram1_right : Option (Grid 12) := box12132_13_gram1_rightRows.map Grid.ofRows
private theorem box12132_13_gram1_right_eq : splitChild? row12132Orientation.signs box12132_13_gram0_left 0 0 1 5 (-70467300841237) true = box12132_13_gram1_right := by decide +kernel

private def box12132_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram1_left.bind (run row12132Orientation.signs 5 0x9041403175a1a2514051))).map Grid.toRows)
private def box12132_13_gram2_run0 : Option (Grid 12) := box12132_13_gram2_run0Rows.map Grid.ofRows
private theorem box12132_13_gram2_run0_eq : (box12132_13_gram1_left.bind (run row12132Orientation.signs 5 0x9041403175a1a2514051)) = box12132_13_gram2_run0 := by decide +kernel

private theorem box12132_13_gram2_run : box12132_13_gram1_left.bind (run row12132Orientation.signs 5 0x9041403175a1a2514051) = box12132_13_gram2_run0 :=
  box12132_13_gram2_run0_eq

private def box12132_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram2_run0 0 0 3 10 (-118321138968951) false).map Grid.toRows)
private def box12132_13_gram2_left : Option (Grid 12) := box12132_13_gram2_leftRows.map Grid.ofRows
private theorem box12132_13_gram2_left_eq : splitChild? row12132Orientation.signs box12132_13_gram2_run0 0 0 3 10 (-118321138968951) false = box12132_13_gram2_left := by decide +kernel

private def box12132_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram2_run0 0 0 3 10 (-118321138968951) true).map Grid.toRows)
private def box12132_13_gram2_right : Option (Grid 12) := box12132_13_gram2_rightRows.map Grid.ofRows
private theorem box12132_13_gram2_right_eq : splitChild? row12132Orientation.signs box12132_13_gram2_run0 0 0 3 10 (-118321138968951) true = box12132_13_gram2_right := by decide +kernel

private def box12132_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram2_left.bind (run row12132Orientation.signs 6 0x403143104031431040314310))).map Grid.toRows)
private def box12132_13_gram3_run0 : Option (Grid 12) := box12132_13_gram3_run0Rows.map Grid.ofRows
private theorem box12132_13_gram3_run0_eq : (box12132_13_gram2_left.bind (run row12132Orientation.signs 6 0x403143104031431040314310)) = box12132_13_gram3_run0 := by decide +kernel

private theorem box12132_13_gram3_run : box12132_13_gram2_left.bind (run row12132Orientation.signs 6 0x403143104031431040314310) = box12132_13_gram3_run0 :=
  box12132_13_gram3_run0_eq

private def box12132_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram3_run0 0 0 1 5 (-117038515287372) false).map Grid.toRows)
private def box12132_13_gram3_left : Option (Grid 12) := box12132_13_gram3_leftRows.map Grid.ofRows
private theorem box12132_13_gram3_left_eq : splitChild? row12132Orientation.signs box12132_13_gram3_run0 0 0 1 5 (-117038515287372) false = box12132_13_gram3_left := by decide +kernel

private def box12132_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram3_run0 0 0 1 5 (-117038515287372) true).map Grid.toRows)
private def box12132_13_gram3_right : Option (Grid 12) := box12132_13_gram3_rightRows.map Grid.ofRows
private theorem box12132_13_gram3_right_eq : splitChild? row12132Orientation.signs box12132_13_gram3_run0 0 0 1 5 (-117038515287372) true = box12132_13_gram3_right := by decide +kernel

private def box12132_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram3_left.bind (run row12132Orientation.signs 1 0x5041))).map Grid.toRows)
private def box12132_13_gram4_run0 : Option (Grid 12) := box12132_13_gram4_run0Rows.map Grid.ofRows
private theorem box12132_13_gram4_run0_eq : (box12132_13_gram3_left.bind (run row12132Orientation.signs 1 0x5041)) = box12132_13_gram4_run0 := by decide +kernel

private theorem box12132_13_gram4_run : box12132_13_gram3_left.bind (run row12132Orientation.signs 1 0x5041) = box12132_13_gram4_run0 :=
  box12132_13_gram4_run0_eq

def box12132_13_gram4 : Tree 12 := .close 1 0x5041
private theorem box12132_13_gram4_checked : box12132_13_gram4.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box12132_13_gram4_run (by decide +kernel)

private def box12132_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram3_right.bind (run row12132Orientation.signs 2 0xa0514051))).map Grid.toRows)
private def box12132_13_gram5_run0 : Option (Grid 12) := box12132_13_gram5_run0Rows.map Grid.ofRows
private theorem box12132_13_gram5_run0_eq : (box12132_13_gram3_right.bind (run row12132Orientation.signs 2 0xa0514051)) = box12132_13_gram5_run0 := by decide +kernel

private theorem box12132_13_gram5_run : box12132_13_gram3_right.bind (run row12132Orientation.signs 2 0xa0514051) = box12132_13_gram5_run0 :=
  box12132_13_gram5_run0_eq

private def box12132_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram5_run0 0 0 3 10 (-163640562402262) false).map Grid.toRows)
private def box12132_13_gram5_left : Option (Grid 12) := box12132_13_gram5_leftRows.map Grid.ofRows
private theorem box12132_13_gram5_left_eq : splitChild? row12132Orientation.signs box12132_13_gram5_run0 0 0 3 10 (-163640562402262) false = box12132_13_gram5_left := by decide +kernel

private def box12132_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram5_run0 0 0 3 10 (-163640562402262) true).map Grid.toRows)
private def box12132_13_gram5_right : Option (Grid 12) := box12132_13_gram5_rightRows.map Grid.ofRows
private theorem box12132_13_gram5_right_eq : splitChild? row12132Orientation.signs box12132_13_gram5_run0 0 0 3 10 (-163640562402262) true = box12132_13_gram5_right := by decide +kernel

private def box12132_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram5_left.bind (run row12132Orientation.signs 2 0x503253a1))).map Grid.toRows)
private def box12132_13_gram6_run0 : Option (Grid 12) := box12132_13_gram6_run0Rows.map Grid.ofRows
private theorem box12132_13_gram6_run0_eq : (box12132_13_gram5_left.bind (run row12132Orientation.signs 2 0x503253a1)) = box12132_13_gram6_run0 := by decide +kernel

private theorem box12132_13_gram6_run : box12132_13_gram5_left.bind (run row12132Orientation.signs 2 0x503253a1) = box12132_13_gram6_run0 :=
  box12132_13_gram6_run0_eq

def box12132_13_gram6 : Tree 12 := .close 2 0x503253a1
private theorem box12132_13_gram6_checked : box12132_13_gram6.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box12132_13_gram6_run (by decide +kernel)

private def box12132_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram5_right.bind (run row12132Orientation.signs 30 0x91a4a09393a0a15093a790a3a093975191a4a1509054a09393a0541093a790549751504140315410431091a4a154a043403154104310504140314310))).map Grid.toRows)
private def box12132_13_gram7_run0 : Option (Grid 12) := box12132_13_gram7_run0Rows.map Grid.ofRows
private theorem box12132_13_gram7_run0_eq : (box12132_13_gram5_right.bind (run row12132Orientation.signs 30 0x91a4a09393a0a15093a790a3a093975191a4a1509054a09393a0541093a790549751504140315410431091a4a154a043403154104310504140314310)) = box12132_13_gram7_run0 := by decide +kernel

private theorem box12132_13_gram7_run : box12132_13_gram5_right.bind (run row12132Orientation.signs 30 0x91a4a09393a0a15093a790a3a093975191a4a1509054a09393a0541093a790549751504140315410431091a4a154a043403154104310504140314310) = box12132_13_gram7_run0 :=
  box12132_13_gram7_run0_eq

private def box12132_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram7_run0 0 0 1 10 (61190385250311) false).map Grid.toRows)
private def box12132_13_gram7_left : Option (Grid 12) := box12132_13_gram7_leftRows.map Grid.ofRows
private theorem box12132_13_gram7_left_eq : splitChild? row12132Orientation.signs box12132_13_gram7_run0 0 0 1 10 (61190385250311) false = box12132_13_gram7_left := by decide +kernel

private def box12132_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram7_run0 0 0 1 10 (61190385250311) true).map Grid.toRows)
private def box12132_13_gram7_right : Option (Grid 12) := box12132_13_gram7_rightRows.map Grid.ofRows
private theorem box12132_13_gram7_right_eq : splitChild? row12132Orientation.signs box12132_13_gram7_run0 0 0 1 10 (61190385250311) true = box12132_13_gram7_right := by decide +kernel

private def box12132_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram7_left.bind (run row12132Orientation.signs 9 0x91a791a4a19497a171a991a791a4975475a1))).map Grid.toRows)
private def box12132_13_gram8_run0 : Option (Grid 12) := box12132_13_gram8_run0Rows.map Grid.ofRows
private theorem box12132_13_gram8_run0_eq : (box12132_13_gram7_left.bind (run row12132Orientation.signs 9 0x91a791a4a19497a171a991a791a4975475a1)) = box12132_13_gram8_run0 := by decide +kernel

private theorem box12132_13_gram8_run : box12132_13_gram7_left.bind (run row12132Orientation.signs 9 0x91a791a4a19497a171a991a791a4975475a1) = box12132_13_gram8_run0 :=
  box12132_13_gram8_run0_eq

def box12132_13_gram8 : Tree 12 := .close 9 0x91a791a4a19497a171a991a791a4975475a1
private theorem box12132_13_gram8_checked : box12132_13_gram8.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box12132_13_gram8_run (by decide +kernel)

private def box12132_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram7_right.bind (run row12132Orientation.signs 11 0x30a993a790a4a09490a340a19751a051405151a0a150))).map Grid.toRows)
private def box12132_13_gram9_run0 : Option (Grid 12) := box12132_13_gram9_run0Rows.map Grid.ofRows
private theorem box12132_13_gram9_run0_eq : (box12132_13_gram7_right.bind (run row12132Orientation.signs 11 0x30a993a790a4a09490a340a19751a051405151a0a150)) = box12132_13_gram9_run0 := by decide +kernel

private theorem box12132_13_gram9_run : box12132_13_gram7_right.bind (run row12132Orientation.signs 11 0x30a993a790a4a09490a340a19751a051405151a0a150) = box12132_13_gram9_run0 :=
  box12132_13_gram9_run0_eq

def box12132_13_gram9 : Tree 12 := .close 11 0x30a993a790a4a09490a340a19751a051405151a0a150
private theorem box12132_13_gram9_checked : box12132_13_gram9.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram7_right = true :=
  Tree.checkToFrom_close_eq box12132_13_gram9_run (by decide +kernel)

def box12132_13_gram7 : Tree 12 := .split 30 0x91a4a09393a0a15093a790a3a093975191a4a1509054a09393a0541093a790549751504140315410431091a4a154a043403154104310504140314310 1 10 (61190385250311) box12132_13_gram8 box12132_13_gram9
private theorem box12132_13_gram7_checked : box12132_13_gram7.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box12132_13_gram7_run box12132_13_gram7_left_eq box12132_13_gram7_right_eq box12132_13_gram8_checked box12132_13_gram9_checked

def box12132_13_gram5 : Tree 12 := .split 2 0xa0514051 3 10 (-163640562402262) box12132_13_gram6 box12132_13_gram7
private theorem box12132_13_gram5_checked : box12132_13_gram5.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box12132_13_gram5_run box12132_13_gram5_left_eq box12132_13_gram5_right_eq box12132_13_gram6_checked box12132_13_gram7_checked

def box12132_13_gram3 : Tree 12 := .split 6 0x403143104031431040314310 1 5 (-117038515287372) box12132_13_gram4 box12132_13_gram5
private theorem box12132_13_gram3_checked : box12132_13_gram3.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box12132_13_gram3_run box12132_13_gram3_left_eq box12132_13_gram3_right_eq box12132_13_gram4_checked box12132_13_gram5_checked

private def box12132_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram2_right.bind (run row12132Orientation.signs 6 0x403143104031431040314310))).map Grid.toRows)
private def box12132_13_gram10_run0 : Option (Grid 12) := box12132_13_gram10_run0Rows.map Grid.ofRows
private theorem box12132_13_gram10_run0_eq : (box12132_13_gram2_right.bind (run row12132Orientation.signs 6 0x403143104031431040314310)) = box12132_13_gram10_run0 := by decide +kernel

private theorem box12132_13_gram10_run : box12132_13_gram2_right.bind (run row12132Orientation.signs 6 0x403143104031431040314310) = box12132_13_gram10_run0 :=
  box12132_13_gram10_run0_eq

private def box12132_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram10_run0 0 0 1 5 (-117038515287372) false).map Grid.toRows)
private def box12132_13_gram10_left : Option (Grid 12) := box12132_13_gram10_leftRows.map Grid.ofRows
private theorem box12132_13_gram10_left_eq : splitChild? row12132Orientation.signs box12132_13_gram10_run0 0 0 1 5 (-117038515287372) false = box12132_13_gram10_left := by decide +kernel

private def box12132_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram10_run0 0 0 1 5 (-117038515287372) true).map Grid.toRows)
private def box12132_13_gram10_right : Option (Grid 12) := box12132_13_gram10_rightRows.map Grid.ofRows
private theorem box12132_13_gram10_right_eq : splitChild? row12132Orientation.signs box12132_13_gram10_run0 0 0 1 5 (-117038515287372) true = box12132_13_gram10_right := by decide +kernel

private def box12132_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram10_left.bind (run row12132Orientation.signs 1 0x5041))).map Grid.toRows)
private def box12132_13_gram11_run0 : Option (Grid 12) := box12132_13_gram11_run0Rows.map Grid.ofRows
private theorem box12132_13_gram11_run0_eq : (box12132_13_gram10_left.bind (run row12132Orientation.signs 1 0x5041)) = box12132_13_gram11_run0 := by decide +kernel

private theorem box12132_13_gram11_run : box12132_13_gram10_left.bind (run row12132Orientation.signs 1 0x5041) = box12132_13_gram11_run0 :=
  box12132_13_gram11_run0_eq

def box12132_13_gram11 : Tree 12 := .close 1 0x5041
private theorem box12132_13_gram11_checked : box12132_13_gram11.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box12132_13_gram11_run (by decide +kernel)

private def box12132_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram10_right.bind (run row12132Orientation.signs 12 0x403143104031215043105041403143104031431042514051))).map Grid.toRows)
private def box12132_13_gram12_run0 : Option (Grid 12) := box12132_13_gram12_run0Rows.map Grid.ofRows
private theorem box12132_13_gram12_run0_eq : (box12132_13_gram10_right.bind (run row12132Orientation.signs 12 0x403143104031215043105041403143104031431042514051)) = box12132_13_gram12_run0 := by decide +kernel

private theorem box12132_13_gram12_run : box12132_13_gram10_right.bind (run row12132Orientation.signs 12 0x403143104031215043105041403143104031431042514051) = box12132_13_gram12_run0 :=
  box12132_13_gram12_run0_eq

private def box12132_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram12_run0 0 0 3 10 (-73001715535640) false).map Grid.toRows)
private def box12132_13_gram12_left : Option (Grid 12) := box12132_13_gram12_leftRows.map Grid.ofRows
private theorem box12132_13_gram12_left_eq : splitChild? row12132Orientation.signs box12132_13_gram12_run0 0 0 3 10 (-73001715535640) false = box12132_13_gram12_left := by decide +kernel

private def box12132_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram12_run0 0 0 3 10 (-73001715535640) true).map Grid.toRows)
private def box12132_13_gram12_right : Option (Grid 12) := box12132_13_gram12_rightRows.map Grid.ofRows
private theorem box12132_13_gram12_right_eq : splitChild? row12132Orientation.signs box12132_13_gram12_run0 0 0 3 10 (-73001715535640) true = box12132_13_gram12_right := by decide +kernel

private def box12132_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram12_left.bind (run row12132Orientation.signs 6 0x93a7975191a4a15490545410))).map Grid.toRows)
private def box12132_13_gram13_run0 : Option (Grid 12) := box12132_13_gram13_run0Rows.map Grid.ofRows
private theorem box12132_13_gram13_run0_eq : (box12132_13_gram12_left.bind (run row12132Orientation.signs 6 0x93a7975191a4a15490545410)) = box12132_13_gram13_run0 := by decide +kernel

private theorem box12132_13_gram13_run : box12132_13_gram12_left.bind (run row12132Orientation.signs 6 0x93a7975191a4a15490545410) = box12132_13_gram13_run0 :=
  box12132_13_gram13_run0_eq

private def box12132_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram13_run0 0 0 1 10 (70081899696461) false).map Grid.toRows)
private def box12132_13_gram13_left : Option (Grid 12) := box12132_13_gram13_leftRows.map Grid.ofRows
private theorem box12132_13_gram13_left_eq : splitChild? row12132Orientation.signs box12132_13_gram13_run0 0 0 1 10 (70081899696461) false = box12132_13_gram13_left := by decide +kernel

private def box12132_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram13_run0 0 0 1 10 (70081899696461) true).map Grid.toRows)
private def box12132_13_gram13_right : Option (Grid 12) := box12132_13_gram13_rightRows.map Grid.ofRows
private theorem box12132_13_gram13_right_eq : splitChild? row12132Orientation.signs box12132_13_gram13_run0 0 0 1 10 (70081899696461) true = box12132_13_gram13_right := by decide +kernel

private def box12132_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram13_left.bind (run row12132Orientation.signs 9 0x71a991a791a4a19497a171a991a7975191a4))).map Grid.toRows)
private def box12132_13_gram14_run0 : Option (Grid 12) := box12132_13_gram14_run0Rows.map Grid.ofRows
private theorem box12132_13_gram14_run0_eq : (box12132_13_gram13_left.bind (run row12132Orientation.signs 9 0x71a991a791a4a19497a171a991a7975191a4)) = box12132_13_gram14_run0 := by decide +kernel

private theorem box12132_13_gram14_run : box12132_13_gram13_left.bind (run row12132Orientation.signs 9 0x71a991a791a4a19497a171a991a7975191a4) = box12132_13_gram14_run0 :=
  box12132_13_gram14_run0_eq

def box12132_13_gram14 : Tree 12 := .close 9 0x71a991a791a4a19497a171a991a7975191a4
private theorem box12132_13_gram14_checked : box12132_13_gram14.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram13_left = true :=
  Tree.checkToFrom_close_eq box12132_13_gram14_run (by decide +kernel)

private def box12132_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram13_right.bind (run row12132Orientation.signs 5 0xa930931091a490a3a051))).map Grid.toRows)
private def box12132_13_gram15_run0 : Option (Grid 12) := box12132_13_gram15_run0Rows.map Grid.ofRows
private theorem box12132_13_gram15_run0_eq : (box12132_13_gram13_right.bind (run row12132Orientation.signs 5 0xa930931091a490a3a051)) = box12132_13_gram15_run0 := by decide +kernel

private theorem box12132_13_gram15_run : box12132_13_gram13_right.bind (run row12132Orientation.signs 5 0xa930931091a490a3a051) = box12132_13_gram15_run0 :=
  box12132_13_gram15_run0_eq

def box12132_13_gram15 : Tree 12 := .close 5 0xa930931091a490a3a051
private theorem box12132_13_gram15_checked : box12132_13_gram15.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram13_right = true :=
  Tree.checkToFrom_close_eq box12132_13_gram15_run (by decide +kernel)

def box12132_13_gram13 : Tree 12 := .split 6 0x93a7975191a4a15490545410 1 10 (70081899696461) box12132_13_gram14 box12132_13_gram15
private theorem box12132_13_gram13_checked : box12132_13_gram13.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram12_left = true :=
  Tree.checkToFrom_split_eq box12132_13_gram13_run box12132_13_gram13_left_eq box12132_13_gram13_right_eq box12132_13_gram14_checked box12132_13_gram15_checked

private def box12132_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram12_right.bind (run row12132Orientation.signs 32 0x4210217472a342a3a2734273a243724342713241214072a3a243724342713240421072a3a243724342714031215032404310421072a3a2437243427150414031215032404310421072a3724350414031324043104210))).map Grid.toRows)
private def box12132_13_gram16_run0 : Option (Grid 12) := box12132_13_gram16_run0Rows.map Grid.ofRows
private theorem box12132_13_gram16_run0_eq : (box12132_13_gram12_right.bind (run row12132Orientation.signs 32 0x4210217472a342a3a2734273a243724342713241214072a3a243724342713240421072a3a243724342714031215032404310421072a3a2437243427150414031215032404310421072a3724350414031324043104210)) = box12132_13_gram16_run0 := by decide +kernel

private def box12132_13_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram16_run0.bind (run row12132Orientation.signs 11 0x4210217472a342a3a2734273a2437243427132412140))).map Grid.toRows)
private def box12132_13_gram16_run32 : Option (Grid 12) := box12132_13_gram16_run32Rows.map Grid.ofRows
private theorem box12132_13_gram16_run32_eq : (box12132_13_gram16_run0.bind (run row12132Orientation.signs 11 0x4210217472a342a3a2734273a2437243427132412140)) = box12132_13_gram16_run32 := by decide +kernel

private theorem box12132_13_gram16_run : box12132_13_gram12_right.bind (run row12132Orientation.signs 43 0x4210217472a342a3a2734273a243724342713241214072a3a243724342713240421072a3a243724342714031215032404310421072a3a2437243427150414031215032404310421072a3724350414031324043104210) = box12132_13_gram16_run32 :=
  run_from_eq row12132Orientation.signs 32 11 0x4210217472a342a3a2734273a243724342713241214072a3a243724342713240421072a3a243724342714031215032404310421072a3a2437243427150414031215032404310421072a3724350414031324043104210 box12132_13_gram16_run0_eq (box12132_13_gram16_run32_eq)

def box12132_13_gram16 : Tree 12 := .close 43 0x4210217472a342a3a2734273a243724342713241214072a3a243724342713240421072a3a243724342714031215032404310421072a3a2437243427150414031215032404310421072a3724350414031324043104210
private theorem box12132_13_gram16_checked : box12132_13_gram16.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram12_right = true :=
  Tree.checkToFrom_close_eq box12132_13_gram16_run (by decide +kernel)

def box12132_13_gram12 : Tree 12 := .split 12 0x403143104031215043105041403143104031431042514051 3 10 (-73001715535640) box12132_13_gram13 box12132_13_gram16
private theorem box12132_13_gram12_checked : box12132_13_gram12.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box12132_13_gram12_run box12132_13_gram12_left_eq box12132_13_gram12_right_eq box12132_13_gram13_checked box12132_13_gram16_checked

def box12132_13_gram10 : Tree 12 := .split 6 0x403143104031431040314310 1 5 (-117038515287372) box12132_13_gram11 box12132_13_gram12
private theorem box12132_13_gram10_checked : box12132_13_gram10.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box12132_13_gram10_run box12132_13_gram10_left_eq box12132_13_gram10_right_eq box12132_13_gram11_checked box12132_13_gram12_checked

def box12132_13_gram2 : Tree 12 := .split 5 0x9041403175a1a2514051 3 10 (-118321138968951) box12132_13_gram3 box12132_13_gram10
private theorem box12132_13_gram2_checked : box12132_13_gram2.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box12132_13_gram2_run box12132_13_gram2_left_eq box12132_13_gram2_right_eq box12132_13_gram3_checked box12132_13_gram10_checked

private theorem box12132_13_gram17_run : box12132_13_gram1_right.bind (run row12132Orientation.signs 0 0x0) = box12132_13_gram1_right :=
  run_from_zero row12132Orientation.signs 0 box12132_13_gram1_right

private def box12132_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram1_right 0 0 3 10 (-118321138968951) false).map Grid.toRows)
private def box12132_13_gram17_left : Option (Grid 12) := box12132_13_gram17_leftRows.map Grid.ofRows
private theorem box12132_13_gram17_left_eq : splitChild? row12132Orientation.signs box12132_13_gram1_right 0 0 3 10 (-118321138968951) false = box12132_13_gram17_left := by decide +kernel

private def box12132_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram1_right 0 0 3 10 (-118321138968951) true).map Grid.toRows)
private def box12132_13_gram17_right : Option (Grid 12) := box12132_13_gram17_rightRows.map Grid.ofRows
private theorem box12132_13_gram17_right_eq : splitChild? row12132Orientation.signs box12132_13_gram1_right 0 0 3 10 (-118321138968951) true = box12132_13_gram17_right := by decide +kernel

private def box12132_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram17_left.bind (run row12132Orientation.signs 3 0x975191a4a173))).map Grid.toRows)
private def box12132_13_gram18_run0 : Option (Grid 12) := box12132_13_gram18_run0Rows.map Grid.ofRows
private theorem box12132_13_gram18_run0_eq : (box12132_13_gram17_left.bind (run row12132Orientation.signs 3 0x975191a4a173)) = box12132_13_gram18_run0 := by decide +kernel

private theorem box12132_13_gram18_run : box12132_13_gram17_left.bind (run row12132Orientation.signs 3 0x975191a4a173) = box12132_13_gram18_run0 :=
  box12132_13_gram18_run0_eq

private def box12132_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram18_run0 0 0 1 10 (80658422805933) false).map Grid.toRows)
private def box12132_13_gram18_left : Option (Grid 12) := box12132_13_gram18_leftRows.map Grid.ofRows
private theorem box12132_13_gram18_left_eq : splitChild? row12132Orientation.signs box12132_13_gram18_run0 0 0 1 10 (80658422805933) false = box12132_13_gram18_left := by decide +kernel

private def box12132_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram18_run0 0 0 1 10 (80658422805933) true).map Grid.toRows)
private def box12132_13_gram18_right : Option (Grid 12) := box12132_13_gram18_rightRows.map Grid.ofRows
private theorem box12132_13_gram18_right_eq : splitChild? row12132Orientation.signs box12132_13_gram18_run0 0 0 1 10 (80658422805933) true = box12132_13_gram18_right := by decide +kernel

private def box12132_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram18_left.bind (run row12132Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12132_13_gram19_run0 : Option (Grid 12) := box12132_13_gram19_run0Rows.map Grid.ofRows
private theorem box12132_13_gram19_run0_eq : (box12132_13_gram18_left.bind (run row12132Orientation.signs 1 0x91a4)) = box12132_13_gram19_run0 := by decide +kernel

private theorem box12132_13_gram19_run : box12132_13_gram18_left.bind (run row12132Orientation.signs 1 0x91a4) = box12132_13_gram19_run0 :=
  box12132_13_gram19_run0_eq

private def box12132_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram19_run0 0 0 1 5 (-23896086395102) false).map Grid.toRows)
private def box12132_13_gram19_left : Option (Grid 12) := box12132_13_gram19_leftRows.map Grid.ofRows
private theorem box12132_13_gram19_left_eq : splitChild? row12132Orientation.signs box12132_13_gram19_run0 0 0 1 5 (-23896086395102) false = box12132_13_gram19_left := by decide +kernel

private def box12132_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram19_run0 0 0 1 5 (-23896086395102) true).map Grid.toRows)
private def box12132_13_gram19_right : Option (Grid 12) := box12132_13_gram19_rightRows.map Grid.ofRows
private theorem box12132_13_gram19_right_eq : splitChild? row12132Orientation.signs box12132_13_gram19_run0 0 0 1 5 (-23896086395102) true = box12132_13_gram19_right := by decide +kernel

private def box12132_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram19_left.bind (run row12132Orientation.signs 12 0x519791a4a19497a195a175a171a991a791a4a19491a79751))).map Grid.toRows)
private def box12132_13_gram20_run0 : Option (Grid 12) := box12132_13_gram20_run0Rows.map Grid.ofRows
private theorem box12132_13_gram20_run0_eq : (box12132_13_gram19_left.bind (run row12132Orientation.signs 12 0x519791a4a19497a195a175a171a991a791a4a19491a79751)) = box12132_13_gram20_run0 := by decide +kernel

private theorem box12132_13_gram20_run : box12132_13_gram19_left.bind (run row12132Orientation.signs 12 0x519791a4a19497a195a175a171a991a791a4a19491a79751) = box12132_13_gram20_run0 :=
  box12132_13_gram20_run0_eq

def box12132_13_gram20 : Tree 12 := .close 12 0x519791a4a19497a195a175a171a991a791a4a19491a79751
private theorem box12132_13_gram20_checked : box12132_13_gram20.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram19_left = true :=
  Tree.checkToFrom_close_eq box12132_13_gram20_run (by decide +kernel)

private def box12132_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram19_right.bind (run row12132Orientation.signs 10 0x519791a4a19497a175a191a791a4a19491a79751))).map Grid.toRows)
private def box12132_13_gram21_run0 : Option (Grid 12) := box12132_13_gram21_run0Rows.map Grid.ofRows
private theorem box12132_13_gram21_run0_eq : (box12132_13_gram19_right.bind (run row12132Orientation.signs 10 0x519791a4a19497a175a191a791a4a19491a79751)) = box12132_13_gram21_run0 := by decide +kernel

private theorem box12132_13_gram21_run : box12132_13_gram19_right.bind (run row12132Orientation.signs 10 0x519791a4a19497a175a191a791a4a19491a79751) = box12132_13_gram21_run0 :=
  box12132_13_gram21_run0_eq

def box12132_13_gram21 : Tree 12 := .close 10 0x519791a4a19497a175a191a791a4a19491a79751
private theorem box12132_13_gram21_checked : box12132_13_gram21.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram19_right = true :=
  Tree.checkToFrom_close_eq box12132_13_gram21_run (by decide +kernel)

def box12132_13_gram19 : Tree 12 := .split 1 0x91a4 1 5 (-23896086395102) box12132_13_gram20 box12132_13_gram21
private theorem box12132_13_gram19_checked : box12132_13_gram19.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram18_left = true :=
  Tree.checkToFrom_split_eq box12132_13_gram19_run box12132_13_gram19_left_eq box12132_13_gram19_right_eq box12132_13_gram20_checked box12132_13_gram21_checked

private def box12132_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram18_right.bind (run row12132Orientation.signs 7 0x93a793a1a391975193a791a4a371))).map Grid.toRows)
private def box12132_13_gram22_run0 : Option (Grid 12) := box12132_13_gram22_run0Rows.map Grid.ofRows
private theorem box12132_13_gram22_run0_eq : (box12132_13_gram18_right.bind (run row12132Orientation.signs 7 0x93a793a1a391975193a791a4a371)) = box12132_13_gram22_run0 := by decide +kernel

private theorem box12132_13_gram22_run : box12132_13_gram18_right.bind (run row12132Orientation.signs 7 0x93a793a1a391975193a791a4a371) = box12132_13_gram22_run0 :=
  box12132_13_gram22_run0_eq

def box12132_13_gram22 : Tree 12 := .close 7 0x93a793a1a391975193a791a4a371
private theorem box12132_13_gram22_checked : box12132_13_gram22.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram18_right = true :=
  Tree.checkToFrom_close_eq box12132_13_gram22_run (by decide +kernel)

def box12132_13_gram18 : Tree 12 := .split 3 0x975191a4a173 1 10 (80658422805933) box12132_13_gram19 box12132_13_gram22
private theorem box12132_13_gram18_checked : box12132_13_gram18.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram17_left = true :=
  Tree.checkToFrom_split_eq box12132_13_gram18_run box12132_13_gram18_left_eq box12132_13_gram18_right_eq box12132_13_gram19_checked box12132_13_gram22_checked

private theorem box12132_13_gram23_run : box12132_13_gram17_right.bind (run row12132Orientation.signs 0 0x0) = box12132_13_gram17_right :=
  run_from_zero row12132Orientation.signs 0 box12132_13_gram17_right

private def box12132_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram17_right 0 0 1 10 (91327094261273) false).map Grid.toRows)
private def box12132_13_gram23_left : Option (Grid 12) := box12132_13_gram23_leftRows.map Grid.ofRows
private theorem box12132_13_gram23_left_eq : splitChild? row12132Orientation.signs box12132_13_gram17_right 0 0 1 10 (91327094261273) false = box12132_13_gram23_left := by decide +kernel

private def box12132_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram17_right 0 0 1 10 (91327094261273) true).map Grid.toRows)
private def box12132_13_gram23_right : Option (Grid 12) := box12132_13_gram23_rightRows.map Grid.ofRows
private theorem box12132_13_gram23_right_eq : splitChild? row12132Orientation.signs box12132_13_gram17_right 0 0 1 10 (91327094261273) true = box12132_13_gram23_right := by decide +kernel

private def box12132_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram23_left.bind (run row12132Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12132_13_gram24_run0 : Option (Grid 12) := box12132_13_gram24_run0Rows.map Grid.ofRows
private theorem box12132_13_gram24_run0_eq : (box12132_13_gram23_left.bind (run row12132Orientation.signs 1 0x91a4)) = box12132_13_gram24_run0 := by decide +kernel

private theorem box12132_13_gram24_run : box12132_13_gram23_left.bind (run row12132Orientation.signs 1 0x91a4) = box12132_13_gram24_run0 :=
  box12132_13_gram24_run0_eq

private def box12132_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram24_run0 0 0 1 5 (-23896086395102) false).map Grid.toRows)
private def box12132_13_gram24_left : Option (Grid 12) := box12132_13_gram24_leftRows.map Grid.ofRows
private theorem box12132_13_gram24_left_eq : splitChild? row12132Orientation.signs box12132_13_gram24_run0 0 0 1 5 (-23896086395102) false = box12132_13_gram24_left := by decide +kernel

private def box12132_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram24_run0 0 0 1 5 (-23896086395102) true).map Grid.toRows)
private def box12132_13_gram24_right : Option (Grid 12) := box12132_13_gram24_rightRows.map Grid.ofRows
private theorem box12132_13_gram24_right_eq : splitChild? row12132Orientation.signs box12132_13_gram24_run0 0 0 1 5 (-23896086395102) true = box12132_13_gram24_right := by decide +kernel

private def box12132_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram24_left.bind (run row12132Orientation.signs 3 0x9751a0514051))).map Grid.toRows)
private def box12132_13_gram25_run0 : Option (Grid 12) := box12132_13_gram25_run0Rows.map Grid.ofRows
private theorem box12132_13_gram25_run0_eq : (box12132_13_gram24_left.bind (run row12132Orientation.signs 3 0x9751a0514051)) = box12132_13_gram25_run0 := by decide +kernel

private theorem box12132_13_gram25_run : box12132_13_gram24_left.bind (run row12132Orientation.signs 3 0x9751a0514051) = box12132_13_gram25_run0 :=
  box12132_13_gram25_run0_eq

private def box12132_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram25_run0 0 0 3 10 (-73001715535640) false).map Grid.toRows)
private def box12132_13_gram25_left : Option (Grid 12) := box12132_13_gram25_leftRows.map Grid.ofRows
private theorem box12132_13_gram25_left_eq : splitChild? row12132Orientation.signs box12132_13_gram25_run0 0 0 3 10 (-73001715535640) false = box12132_13_gram25_left := by decide +kernel

private def box12132_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram25_run0 0 0 3 10 (-73001715535640) true).map Grid.toRows)
private def box12132_13_gram25_right : Option (Grid 12) := box12132_13_gram25_rightRows.map Grid.ofRows
private theorem box12132_13_gram25_right_eq : splitChild? row12132Orientation.signs box12132_13_gram25_run0 0 0 3 10 (-73001715535640) true = box12132_13_gram25_right := by decide +kernel

private def box12132_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram25_left.bind (run row12132Orientation.signs 2 0x40314310))).map Grid.toRows)
private def box12132_13_gram26_run0 : Option (Grid 12) := box12132_13_gram26_run0Rows.map Grid.ofRows
private theorem box12132_13_gram26_run0_eq : (box12132_13_gram25_left.bind (run row12132Orientation.signs 2 0x40314310)) = box12132_13_gram26_run0 := by decide +kernel

private theorem box12132_13_gram26_run : box12132_13_gram25_left.bind (run row12132Orientation.signs 2 0x40314310) = box12132_13_gram26_run0 :=
  box12132_13_gram26_run0_eq

private def box12132_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram26_run0 0 0 1 10 (59504693181800) false).map Grid.toRows)
private def box12132_13_gram26_left : Option (Grid 12) := box12132_13_gram26_leftRows.map Grid.ofRows
private theorem box12132_13_gram26_left_eq : splitChild? row12132Orientation.signs box12132_13_gram26_run0 0 0 1 10 (59504693181800) false = box12132_13_gram26_left := by decide +kernel

private def box12132_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram26_run0 0 0 1 10 (59504693181800) true).map Grid.toRows)
private def box12132_13_gram26_right : Option (Grid 12) := box12132_13_gram26_rightRows.map Grid.ofRows
private theorem box12132_13_gram26_right_eq : splitChild? row12132Orientation.signs box12132_13_gram26_run0 0 0 1 10 (59504693181800) true = box12132_13_gram26_right := by decide +kernel

private def box12132_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram26_left.bind (run row12132Orientation.signs 11 0x407170414031431071a991a791a497a170a140a1a031))).map Grid.toRows)
private def box12132_13_gram27_run0 : Option (Grid 12) := box12132_13_gram27_run0Rows.map Grid.ofRows
private theorem box12132_13_gram27_run0_eq : (box12132_13_gram26_left.bind (run row12132Orientation.signs 11 0x407170414031431071a991a791a497a170a140a1a031)) = box12132_13_gram27_run0 := by decide +kernel

private theorem box12132_13_gram27_run : box12132_13_gram26_left.bind (run row12132Orientation.signs 11 0x407170414031431071a991a791a497a170a140a1a031) = box12132_13_gram27_run0 :=
  box12132_13_gram27_run0_eq

def box12132_13_gram27 : Tree 12 := .close 11 0x407170414031431071a991a791a497a170a140a1a031
private theorem box12132_13_gram27_checked : box12132_13_gram27.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram26_left = true :=
  Tree.checkToFrom_close_eq box12132_13_gram27_run (by decide +kernel)

private def box12132_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram26_right.bind (run row12132Orientation.signs 5 0x97a1975171a991a791a4))).map Grid.toRows)
private def box12132_13_gram28_run0 : Option (Grid 12) := box12132_13_gram28_run0Rows.map Grid.ofRows
private theorem box12132_13_gram28_run0_eq : (box12132_13_gram26_right.bind (run row12132Orientation.signs 5 0x97a1975171a991a791a4)) = box12132_13_gram28_run0 := by decide +kernel

private theorem box12132_13_gram28_run : box12132_13_gram26_right.bind (run row12132Orientation.signs 5 0x97a1975171a991a791a4) = box12132_13_gram28_run0 :=
  box12132_13_gram28_run0_eq

def box12132_13_gram28 : Tree 12 := .close 5 0x97a1975171a991a791a4
private theorem box12132_13_gram28_checked : box12132_13_gram28.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram26_right = true :=
  Tree.checkToFrom_close_eq box12132_13_gram28_run (by decide +kernel)

def box12132_13_gram26 : Tree 12 := .split 2 0x40314310 1 10 (59504693181800) box12132_13_gram27 box12132_13_gram28
private theorem box12132_13_gram26_checked : box12132_13_gram26.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram25_left = true :=
  Tree.checkToFrom_split_eq box12132_13_gram26_run box12132_13_gram26_left_eq box12132_13_gram26_right_eq box12132_13_gram27_checked box12132_13_gram28_checked

private def box12132_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram25_right.bind (run row12132Orientation.signs 1 0x4031))).map Grid.toRows)
private def box12132_13_gram29_run0 : Option (Grid 12) := box12132_13_gram29_run0Rows.map Grid.ofRows
private theorem box12132_13_gram29_run0_eq : (box12132_13_gram25_right.bind (run row12132Orientation.signs 1 0x4031)) = box12132_13_gram29_run0 := by decide +kernel

private theorem box12132_13_gram29_run : box12132_13_gram25_right.bind (run row12132Orientation.signs 1 0x4031) = box12132_13_gram29_run0 :=
  box12132_13_gram29_run0_eq

private def box12132_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram29_run0 0 0 1 10 (59504693181800) false).map Grid.toRows)
private def box12132_13_gram29_left : Option (Grid 12) := box12132_13_gram29_leftRows.map Grid.ofRows
private theorem box12132_13_gram29_left_eq : splitChild? row12132Orientation.signs box12132_13_gram29_run0 0 0 1 10 (59504693181800) false = box12132_13_gram29_left := by decide +kernel

private def box12132_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram29_run0 0 0 1 10 (59504693181800) true).map Grid.toRows)
private def box12132_13_gram29_right : Option (Grid 12) := box12132_13_gram29_rightRows.map Grid.ofRows
private theorem box12132_13_gram29_right_eq : splitChild? row12132Orientation.signs box12132_13_gram29_run0 0 0 1 10 (59504693181800) true = box12132_13_gram29_right := by decide +kernel

private def box12132_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram29_left.bind (run row12132Orientation.signs 4 0x4031431040a1a031))).map Grid.toRows)
private def box12132_13_gram30_run0 : Option (Grid 12) := box12132_13_gram30_run0Rows.map Grid.ofRows
private theorem box12132_13_gram30_run0_eq : (box12132_13_gram29_left.bind (run row12132Orientation.signs 4 0x4031431040a1a031)) = box12132_13_gram30_run0 := by decide +kernel

private theorem box12132_13_gram30_run : box12132_13_gram29_left.bind (run row12132Orientation.signs 4 0x4031431040a1a031) = box12132_13_gram30_run0 :=
  box12132_13_gram30_run0_eq

def box12132_13_gram30 : Tree 12 := .close 4 0x4031431040a1a031
private theorem box12132_13_gram30_checked : box12132_13_gram30.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram29_left = true :=
  Tree.checkToFrom_close_eq box12132_13_gram30_run (by decide +kernel)

private def box12132_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram29_right.bind (run row12132Orientation.signs 5 0x97a1975171a991a791a4))).map Grid.toRows)
private def box12132_13_gram31_run0 : Option (Grid 12) := box12132_13_gram31_run0Rows.map Grid.ofRows
private theorem box12132_13_gram31_run0_eq : (box12132_13_gram29_right.bind (run row12132Orientation.signs 5 0x97a1975171a991a791a4)) = box12132_13_gram31_run0 := by decide +kernel

private theorem box12132_13_gram31_run : box12132_13_gram29_right.bind (run row12132Orientation.signs 5 0x97a1975171a991a791a4) = box12132_13_gram31_run0 :=
  box12132_13_gram31_run0_eq

def box12132_13_gram31 : Tree 12 := .close 5 0x97a1975171a991a791a4
private theorem box12132_13_gram31_checked : box12132_13_gram31.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram29_right = true :=
  Tree.checkToFrom_close_eq box12132_13_gram31_run (by decide +kernel)

def box12132_13_gram29 : Tree 12 := .split 1 0x4031 1 10 (59504693181800) box12132_13_gram30 box12132_13_gram31
private theorem box12132_13_gram29_checked : box12132_13_gram29.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram25_right = true :=
  Tree.checkToFrom_split_eq box12132_13_gram29_run box12132_13_gram29_left_eq box12132_13_gram29_right_eq box12132_13_gram30_checked box12132_13_gram31_checked

def box12132_13_gram25 : Tree 12 := .split 3 0x9751a0514051 3 10 (-73001715535640) box12132_13_gram26 box12132_13_gram29
private theorem box12132_13_gram25_checked : box12132_13_gram25.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram24_left = true :=
  Tree.checkToFrom_split_eq box12132_13_gram25_run box12132_13_gram25_left_eq box12132_13_gram25_right_eq box12132_13_gram26_checked box12132_13_gram29_checked

private def box12132_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram24_right.bind (run row12132Orientation.signs 1 0x9751))).map Grid.toRows)
private def box12132_13_gram32_run0 : Option (Grid 12) := box12132_13_gram32_run0Rows.map Grid.ofRows
private theorem box12132_13_gram32_run0_eq : (box12132_13_gram24_right.bind (run row12132Orientation.signs 1 0x9751)) = box12132_13_gram32_run0 := by decide +kernel

private theorem box12132_13_gram32_run : box12132_13_gram24_right.bind (run row12132Orientation.signs 1 0x9751) = box12132_13_gram32_run0 :=
  box12132_13_gram32_run0_eq

private def box12132_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram32_run0 0 0 3 10 (-73001715535640) false).map Grid.toRows)
private def box12132_13_gram32_left : Option (Grid 12) := box12132_13_gram32_leftRows.map Grid.ofRows
private theorem box12132_13_gram32_left_eq : splitChild? row12132Orientation.signs box12132_13_gram32_run0 0 0 3 10 (-73001715535640) false = box12132_13_gram32_left := by decide +kernel

private def box12132_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram32_run0 0 0 3 10 (-73001715535640) true).map Grid.toRows)
private def box12132_13_gram32_right : Option (Grid 12) := box12132_13_gram32_rightRows.map Grid.ofRows
private theorem box12132_13_gram32_right_eq : splitChild? row12132Orientation.signs box12132_13_gram32_run0 0 0 3 10 (-73001715535640) true = box12132_13_gram32_right := by decide +kernel

private theorem box12132_13_gram33_run : box12132_13_gram32_left.bind (run row12132Orientation.signs 0 0x0) = box12132_13_gram32_left :=
  run_from_zero row12132Orientation.signs 0 box12132_13_gram32_left

private def box12132_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram32_left 0 0 1 10 (59504693181800) false).map Grid.toRows)
private def box12132_13_gram33_left : Option (Grid 12) := box12132_13_gram33_leftRows.map Grid.ofRows
private theorem box12132_13_gram33_left_eq : splitChild? row12132Orientation.signs box12132_13_gram32_left 0 0 1 10 (59504693181800) false = box12132_13_gram33_left := by decide +kernel

private def box12132_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram32_left 0 0 1 10 (59504693181800) true).map Grid.toRows)
private def box12132_13_gram33_right : Option (Grid 12) := box12132_13_gram33_rightRows.map Grid.ofRows
private theorem box12132_13_gram33_right_eq : splitChild? row12132Orientation.signs box12132_13_gram32_left 0 0 1 10 (59504693181800) true = box12132_13_gram33_right := by decide +kernel

private def box12132_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram33_left.bind (run row12132Orientation.signs 6 0xa37171a991a7719591a475a1))).map Grid.toRows)
private def box12132_13_gram34_run0 : Option (Grid 12) := box12132_13_gram34_run0Rows.map Grid.ofRows
private theorem box12132_13_gram34_run0_eq : (box12132_13_gram33_left.bind (run row12132Orientation.signs 6 0xa37171a991a7719591a475a1)) = box12132_13_gram34_run0 := by decide +kernel

private theorem box12132_13_gram34_run : box12132_13_gram33_left.bind (run row12132Orientation.signs 6 0xa37171a991a7719591a475a1) = box12132_13_gram34_run0 :=
  box12132_13_gram34_run0_eq

def box12132_13_gram34 : Tree 12 := .close 6 0xa37171a991a7719591a475a1
private theorem box12132_13_gram34_checked : box12132_13_gram34.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram33_left = true :=
  Tree.checkToFrom_close_eq box12132_13_gram34_run (by decide +kernel)

private def box12132_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram33_right.bind (run row12132Orientation.signs 5 0x917591a4517475a154a1))).map Grid.toRows)
private def box12132_13_gram35_run0 : Option (Grid 12) := box12132_13_gram35_run0Rows.map Grid.ofRows
private theorem box12132_13_gram35_run0_eq : (box12132_13_gram33_right.bind (run row12132Orientation.signs 5 0x917591a4517475a154a1)) = box12132_13_gram35_run0 := by decide +kernel

private theorem box12132_13_gram35_run : box12132_13_gram33_right.bind (run row12132Orientation.signs 5 0x917591a4517475a154a1) = box12132_13_gram35_run0 :=
  box12132_13_gram35_run0_eq

def box12132_13_gram35 : Tree 12 := .close 5 0x917591a4517475a154a1
private theorem box12132_13_gram35_checked : box12132_13_gram35.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram33_right = true :=
  Tree.checkToFrom_close_eq box12132_13_gram35_run (by decide +kernel)

def box12132_13_gram33 : Tree 12 := .split 0 0x0 1 10 (59504693181800) box12132_13_gram34 box12132_13_gram35
private theorem box12132_13_gram33_checked : box12132_13_gram33.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram32_left = true :=
  Tree.checkToFrom_split_eq box12132_13_gram33_run box12132_13_gram33_left_eq box12132_13_gram33_right_eq box12132_13_gram34_checked box12132_13_gram35_checked

private theorem box12132_13_gram36_run : box12132_13_gram32_right.bind (run row12132Orientation.signs 0 0x0) = box12132_13_gram32_right :=
  run_from_zero row12132Orientation.signs 0 box12132_13_gram32_right

private def box12132_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram32_right 0 0 1 10 (59504693181800) false).map Grid.toRows)
private def box12132_13_gram36_left : Option (Grid 12) := box12132_13_gram36_leftRows.map Grid.ofRows
private theorem box12132_13_gram36_left_eq : splitChild? row12132Orientation.signs box12132_13_gram32_right 0 0 1 10 (59504693181800) false = box12132_13_gram36_left := by decide +kernel

private def box12132_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram32_right 0 0 1 10 (59504693181800) true).map Grid.toRows)
private def box12132_13_gram36_right : Option (Grid 12) := box12132_13_gram36_rightRows.map Grid.ofRows
private theorem box12132_13_gram36_right_eq : splitChild? row12132Orientation.signs box12132_13_gram32_right 0 0 1 10 (59504693181800) true = box12132_13_gram36_right := by decide +kernel

private def box12132_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram36_left.bind (run row12132Orientation.signs 4 0xa37575a375a153a1))).map Grid.toRows)
private def box12132_13_gram37_run0 : Option (Grid 12) := box12132_13_gram37_run0Rows.map Grid.ofRows
private theorem box12132_13_gram37_run0_eq : (box12132_13_gram36_left.bind (run row12132Orientation.signs 4 0xa37575a375a153a1)) = box12132_13_gram37_run0 := by decide +kernel

private theorem box12132_13_gram37_run : box12132_13_gram36_left.bind (run row12132Orientation.signs 4 0xa37575a375a153a1) = box12132_13_gram37_run0 :=
  box12132_13_gram37_run0_eq

def box12132_13_gram37 : Tree 12 := .close 4 0xa37575a375a153a1
private theorem box12132_13_gram37_checked : box12132_13_gram37.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram36_left = true :=
  Tree.checkToFrom_close_eq box12132_13_gram37_run (by decide +kernel)

private def box12132_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram36_right.bind (run row12132Orientation.signs 5 0x917591a4517475a154a1))).map Grid.toRows)
private def box12132_13_gram38_run0 : Option (Grid 12) := box12132_13_gram38_run0Rows.map Grid.ofRows
private theorem box12132_13_gram38_run0_eq : (box12132_13_gram36_right.bind (run row12132Orientation.signs 5 0x917591a4517475a154a1)) = box12132_13_gram38_run0 := by decide +kernel

private theorem box12132_13_gram38_run : box12132_13_gram36_right.bind (run row12132Orientation.signs 5 0x917591a4517475a154a1) = box12132_13_gram38_run0 :=
  box12132_13_gram38_run0_eq

def box12132_13_gram38 : Tree 12 := .close 5 0x917591a4517475a154a1
private theorem box12132_13_gram38_checked : box12132_13_gram38.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram36_right = true :=
  Tree.checkToFrom_close_eq box12132_13_gram38_run (by decide +kernel)

def box12132_13_gram36 : Tree 12 := .split 0 0x0 1 10 (59504693181800) box12132_13_gram37 box12132_13_gram38
private theorem box12132_13_gram36_checked : box12132_13_gram36.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram32_right = true :=
  Tree.checkToFrom_split_eq box12132_13_gram36_run box12132_13_gram36_left_eq box12132_13_gram36_right_eq box12132_13_gram37_checked box12132_13_gram38_checked

def box12132_13_gram32 : Tree 12 := .split 1 0x9751 3 10 (-73001715535640) box12132_13_gram33 box12132_13_gram36
private theorem box12132_13_gram32_checked : box12132_13_gram32.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram24_right = true :=
  Tree.checkToFrom_split_eq box12132_13_gram32_run box12132_13_gram32_left_eq box12132_13_gram32_right_eq box12132_13_gram33_checked box12132_13_gram36_checked

def box12132_13_gram24 : Tree 12 := .split 1 0x91a4 1 5 (-23896086395102) box12132_13_gram25 box12132_13_gram32
private theorem box12132_13_gram24_checked : box12132_13_gram24.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram23_left = true :=
  Tree.checkToFrom_split_eq box12132_13_gram24_run box12132_13_gram24_left_eq box12132_13_gram24_right_eq box12132_13_gram25_checked box12132_13_gram32_checked

private def box12132_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram23_right.bind (run row12132Orientation.signs 7 0x97a19751a194759191a4a19491a4))).map Grid.toRows)
private def box12132_13_gram39_run0 : Option (Grid 12) := box12132_13_gram39_run0Rows.map Grid.ofRows
private theorem box12132_13_gram39_run0_eq : (box12132_13_gram23_right.bind (run row12132Orientation.signs 7 0x97a19751a194759191a4a19491a4)) = box12132_13_gram39_run0 := by decide +kernel

private theorem box12132_13_gram39_run : box12132_13_gram23_right.bind (run row12132Orientation.signs 7 0x97a19751a194759191a4a19491a4) = box12132_13_gram39_run0 :=
  box12132_13_gram39_run0_eq

def box12132_13_gram39 : Tree 12 := .close 7 0x97a19751a194759191a4a19491a4
private theorem box12132_13_gram39_checked : box12132_13_gram39.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram23_right = true :=
  Tree.checkToFrom_close_eq box12132_13_gram39_run (by decide +kernel)

def box12132_13_gram23 : Tree 12 := .split 0 0x0 1 10 (91327094261273) box12132_13_gram24 box12132_13_gram39
private theorem box12132_13_gram23_checked : box12132_13_gram23.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram17_right = true :=
  Tree.checkToFrom_split_eq box12132_13_gram23_run box12132_13_gram23_left_eq box12132_13_gram23_right_eq box12132_13_gram24_checked box12132_13_gram39_checked

def box12132_13_gram17 : Tree 12 := .split 0 0x0 3 10 (-118321138968951) box12132_13_gram18 box12132_13_gram23
private theorem box12132_13_gram17_checked : box12132_13_gram17.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box12132_13_gram17_run box12132_13_gram17_left_eq box12132_13_gram17_right_eq box12132_13_gram18_checked box12132_13_gram23_checked

def box12132_13_gram1 : Tree 12 := .split 0 0x0 1 5 (-70467300841237) box12132_13_gram2 box12132_13_gram17
private theorem box12132_13_gram1_checked : box12132_13_gram1.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box12132_13_gram1_run box12132_13_gram1_left_eq box12132_13_gram1_right_eq box12132_13_gram2_checked box12132_13_gram17_checked

private theorem box12132_13_gram40_run : box12132_13_gram0_right.bind (run row12132Orientation.signs 0 0x0) = box12132_13_gram0_right :=
  run_from_zero row12132Orientation.signs 0 box12132_13_gram0_right

private def box12132_13_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram0_right 0 0 1 5 (115817556943303) false).map Grid.toRows)
private def box12132_13_gram40_left : Option (Grid 12) := box12132_13_gram40_leftRows.map Grid.ofRows
private theorem box12132_13_gram40_left_eq : splitChild? row12132Orientation.signs box12132_13_gram0_right 0 0 1 5 (115817556943303) false = box12132_13_gram40_left := by decide +kernel

private def box12132_13_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram0_right 0 0 1 5 (115817556943303) true).map Grid.toRows)
private def box12132_13_gram40_right : Option (Grid 12) := box12132_13_gram40_rightRows.map Grid.ofRows
private theorem box12132_13_gram40_right_eq : splitChild? row12132Orientation.signs box12132_13_gram0_right 0 0 1 5 (115817556943303) true = box12132_13_gram40_right := by decide +kernel

private theorem box12132_13_gram41_run : box12132_13_gram40_left.bind (run row12132Orientation.signs 0 0x0) = box12132_13_gram40_left :=
  run_from_zero row12132Orientation.signs 0 box12132_13_gram40_left

private def box12132_13_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram40_left 0 0 3 10 (-118321138968951) false).map Grid.toRows)
private def box12132_13_gram41_left : Option (Grid 12) := box12132_13_gram41_leftRows.map Grid.ofRows
private theorem box12132_13_gram41_left_eq : splitChild? row12132Orientation.signs box12132_13_gram40_left 0 0 3 10 (-118321138968951) false = box12132_13_gram41_left := by decide +kernel

private def box12132_13_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram40_left 0 0 3 10 (-118321138968951) true).map Grid.toRows)
private def box12132_13_gram41_right : Option (Grid 12) := box12132_13_gram41_rightRows.map Grid.ofRows
private theorem box12132_13_gram41_right_eq : splitChild? row12132Orientation.signs box12132_13_gram40_left 0 0 3 10 (-118321138968951) true = box12132_13_gram41_right := by decide +kernel

private theorem box12132_13_gram42_run : box12132_13_gram41_left.bind (run row12132Orientation.signs 0 0x0) = box12132_13_gram41_left :=
  run_from_zero row12132Orientation.signs 0 box12132_13_gram41_left

private def box12132_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram41_left 0 0 1 10 (80658422805933) false).map Grid.toRows)
private def box12132_13_gram42_left : Option (Grid 12) := box12132_13_gram42_leftRows.map Grid.ofRows
private theorem box12132_13_gram42_left_eq : splitChild? row12132Orientation.signs box12132_13_gram41_left 0 0 1 10 (80658422805933) false = box12132_13_gram42_left := by decide +kernel

private def box12132_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram41_left 0 0 1 10 (80658422805933) true).map Grid.toRows)
private def box12132_13_gram42_right : Option (Grid 12) := box12132_13_gram42_rightRows.map Grid.ofRows
private theorem box12132_13_gram42_right_eq : splitChild? row12132Orientation.signs box12132_13_gram41_left 0 0 1 10 (80658422805933) true = box12132_13_gram42_right := by decide +kernel

private theorem box12132_13_gram43_run : box12132_13_gram42_left.bind (run row12132Orientation.signs 0 0x0) = box12132_13_gram42_left :=
  run_from_zero row12132Orientation.signs 0 box12132_13_gram42_left

private def box12132_13_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram42_left 0 0 1 5 (69246342497168) false).map Grid.toRows)
private def box12132_13_gram43_left : Option (Grid 12) := box12132_13_gram43_leftRows.map Grid.ofRows
private theorem box12132_13_gram43_left_eq : splitChild? row12132Orientation.signs box12132_13_gram42_left 0 0 1 5 (69246342497168) false = box12132_13_gram43_left := by decide +kernel

private def box12132_13_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram42_left 0 0 1 5 (69246342497168) true).map Grid.toRows)
private def box12132_13_gram43_right : Option (Grid 12) := box12132_13_gram43_rightRows.map Grid.ofRows
private theorem box12132_13_gram43_right_eq : splitChild? row12132Orientation.signs box12132_13_gram42_left 0 0 1 5 (69246342497168) true = box12132_13_gram43_right := by decide +kernel

private theorem box12132_13_gram44_run : box12132_13_gram43_left.bind (run row12132Orientation.signs 0 0x0) = box12132_13_gram43_left :=
  run_from_zero row12132Orientation.signs 0 box12132_13_gram43_left

private def box12132_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram43_left 0 0 3 10 (-163640562402262) false).map Grid.toRows)
private def box12132_13_gram44_left : Option (Grid 12) := box12132_13_gram44_leftRows.map Grid.ofRows
private theorem box12132_13_gram44_left_eq : splitChild? row12132Orientation.signs box12132_13_gram43_left 0 0 3 10 (-163640562402262) false = box12132_13_gram44_left := by decide +kernel

private def box12132_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram43_left 0 0 3 10 (-163640562402262) true).map Grid.toRows)
private def box12132_13_gram44_right : Option (Grid 12) := box12132_13_gram44_rightRows.map Grid.ofRows
private theorem box12132_13_gram44_right_eq : splitChild? row12132Orientation.signs box12132_13_gram43_left 0 0 3 10 (-163640562402262) true = box12132_13_gram44_right := by decide +kernel

private def box12132_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram44_left.bind (run row12132Orientation.signs 11 0x91a7a19791a4a19497a171a991a797a575a191a4a173))).map Grid.toRows)
private def box12132_13_gram45_run0 : Option (Grid 12) := box12132_13_gram45_run0Rows.map Grid.ofRows
private theorem box12132_13_gram45_run0_eq : (box12132_13_gram44_left.bind (run row12132Orientation.signs 11 0x91a7a19791a4a19497a171a991a797a575a191a4a173)) = box12132_13_gram45_run0 := by decide +kernel

private theorem box12132_13_gram45_run : box12132_13_gram44_left.bind (run row12132Orientation.signs 11 0x91a7a19791a4a19497a171a991a797a575a191a4a173) = box12132_13_gram45_run0 :=
  box12132_13_gram45_run0_eq

def box12132_13_gram45 : Tree 12 := .close 11 0x91a7a19791a4a19497a171a991a797a575a191a4a173
private theorem box12132_13_gram45_checked : box12132_13_gram45.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram44_left = true :=
  Tree.checkToFrom_close_eq box12132_13_gram45_run (by decide +kernel)

private theorem box12132_13_gram46_run : box12132_13_gram44_right.bind (run row12132Orientation.signs 0 0x0) = box12132_13_gram44_right :=
  run_from_zero row12132Orientation.signs 0 box12132_13_gram44_right

private def box12132_13_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram44_right 0 0 1 10 (54170357454130) false).map Grid.toRows)
private def box12132_13_gram46_left : Option (Grid 12) := box12132_13_gram46_leftRows.map Grid.ofRows
private theorem box12132_13_gram46_left_eq : splitChild? row12132Orientation.signs box12132_13_gram44_right 0 0 1 10 (54170357454130) false = box12132_13_gram46_left := by decide +kernel

private def box12132_13_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram44_right 0 0 1 10 (54170357454130) true).map Grid.toRows)
private def box12132_13_gram46_right : Option (Grid 12) := box12132_13_gram46_rightRows.map Grid.ofRows
private theorem box12132_13_gram46_right_eq : splitChild? row12132Orientation.signs box12132_13_gram44_right 0 0 1 10 (54170357454130) true = box12132_13_gram46_right := by decide +kernel

private def box12132_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram46_left.bind (run row12132Orientation.signs 7 0xa971975171a991a797a591a475a1))).map Grid.toRows)
private def box12132_13_gram47_run0 : Option (Grid 12) := box12132_13_gram47_run0Rows.map Grid.ofRows
private theorem box12132_13_gram47_run0_eq : (box12132_13_gram46_left.bind (run row12132Orientation.signs 7 0xa971975171a991a797a591a475a1)) = box12132_13_gram47_run0 := by decide +kernel

private theorem box12132_13_gram47_run : box12132_13_gram46_left.bind (run row12132Orientation.signs 7 0xa971975171a991a797a591a475a1) = box12132_13_gram47_run0 :=
  box12132_13_gram47_run0_eq

def box12132_13_gram47 : Tree 12 := .close 7 0xa971975171a991a797a591a475a1
private theorem box12132_13_gram47_checked : box12132_13_gram47.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram46_left = true :=
  Tree.checkToFrom_close_eq box12132_13_gram47_run (by decide +kernel)

private def box12132_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram46_right.bind (run row12132Orientation.signs 3 0x517475a154a1))).map Grid.toRows)
private def box12132_13_gram48_run0 : Option (Grid 12) := box12132_13_gram48_run0Rows.map Grid.ofRows
private theorem box12132_13_gram48_run0_eq : (box12132_13_gram46_right.bind (run row12132Orientation.signs 3 0x517475a154a1)) = box12132_13_gram48_run0 := by decide +kernel

private theorem box12132_13_gram48_run : box12132_13_gram46_right.bind (run row12132Orientation.signs 3 0x517475a154a1) = box12132_13_gram48_run0 :=
  box12132_13_gram48_run0_eq

def box12132_13_gram48 : Tree 12 := .close 3 0x517475a154a1
private theorem box12132_13_gram48_checked : box12132_13_gram48.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram46_right = true :=
  Tree.checkToFrom_close_eq box12132_13_gram48_run (by decide +kernel)

def box12132_13_gram46 : Tree 12 := .split 0 0x0 1 10 (54170357454130) box12132_13_gram47 box12132_13_gram48
private theorem box12132_13_gram46_checked : box12132_13_gram46.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram44_right = true :=
  Tree.checkToFrom_split_eq box12132_13_gram46_run box12132_13_gram46_left_eq box12132_13_gram46_right_eq box12132_13_gram47_checked box12132_13_gram48_checked

def box12132_13_gram44 : Tree 12 := .split 0 0x0 3 10 (-163640562402262) box12132_13_gram45 box12132_13_gram46
private theorem box12132_13_gram44_checked : box12132_13_gram44.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram43_left = true :=
  Tree.checkToFrom_split_eq box12132_13_gram44_run box12132_13_gram44_left_eq box12132_13_gram44_right_eq box12132_13_gram45_checked box12132_13_gram46_checked

private theorem box12132_13_gram49_run : box12132_13_gram43_right.bind (run row12132Orientation.signs 0 0x0) = box12132_13_gram43_right :=
  run_from_zero row12132Orientation.signs 0 box12132_13_gram43_right

private def box12132_13_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram43_right 0 0 3 10 (-163640562402262) false).map Grid.toRows)
private def box12132_13_gram49_left : Option (Grid 12) := box12132_13_gram49_leftRows.map Grid.ofRows
private theorem box12132_13_gram49_left_eq : splitChild? row12132Orientation.signs box12132_13_gram43_right 0 0 3 10 (-163640562402262) false = box12132_13_gram49_left := by decide +kernel

private def box12132_13_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram43_right 0 0 3 10 (-163640562402262) true).map Grid.toRows)
private def box12132_13_gram49_right : Option (Grid 12) := box12132_13_gram49_rightRows.map Grid.ofRows
private theorem box12132_13_gram49_right_eq : splitChild? row12132Orientation.signs box12132_13_gram43_right 0 0 3 10 (-163640562402262) true = box12132_13_gram49_right := by decide +kernel

private def box12132_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram49_left.bind (run row12132Orientation.signs 8 0x75a354a1531053a791a4a17350a2a031))).map Grid.toRows)
private def box12132_13_gram50_run0 : Option (Grid 12) := box12132_13_gram50_run0Rows.map Grid.ofRows
private theorem box12132_13_gram50_run0_eq : (box12132_13_gram49_left.bind (run row12132Orientation.signs 8 0x75a354a1531053a791a4a17350a2a031)) = box12132_13_gram50_run0 := by decide +kernel

private theorem box12132_13_gram50_run : box12132_13_gram49_left.bind (run row12132Orientation.signs 8 0x75a354a1531053a791a4a17350a2a031) = box12132_13_gram50_run0 :=
  box12132_13_gram50_run0_eq

private def box12132_13_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram50_run0 0 0 1 5 (92531949720235) false).map Grid.toRows)
private def box12132_13_gram50_left : Option (Grid 12) := box12132_13_gram50_leftRows.map Grid.ofRows
private theorem box12132_13_gram50_left_eq : splitChild? row12132Orientation.signs box12132_13_gram50_run0 0 0 1 5 (92531949720235) false = box12132_13_gram50_left := by decide +kernel

private def box12132_13_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram50_run0 0 0 1 5 (92531949720235) true).map Grid.toRows)
private def box12132_13_gram50_right : Option (Grid 12) := box12132_13_gram50_rightRows.map Grid.ofRows
private theorem box12132_13_gram50_right_eq : splitChild? row12132Orientation.signs box12132_13_gram50_run0 0 0 1 5 (92531949720235) true = box12132_13_gram50_right := by decide +kernel

private def box12132_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram50_left.bind (run row12132Orientation.signs 16 0xa1977195917595a491a4a1945174957154719751754171a991a797a5517475a1))).map Grid.toRows)
private def box12132_13_gram51_run0 : Option (Grid 12) := box12132_13_gram51_run0Rows.map Grid.ofRows
private theorem box12132_13_gram51_run0_eq : (box12132_13_gram50_left.bind (run row12132Orientation.signs 16 0xa1977195917595a491a4a1945174957154719751754171a991a797a5517475a1)) = box12132_13_gram51_run0 := by decide +kernel

private theorem box12132_13_gram51_run : box12132_13_gram50_left.bind (run row12132Orientation.signs 16 0xa1977195917595a491a4a1945174957154719751754171a991a797a5517475a1) = box12132_13_gram51_run0 :=
  box12132_13_gram51_run0_eq

def box12132_13_gram51 : Tree 12 := .close 16 0xa1977195917595a491a4a1945174957154719751754171a991a797a5517475a1
private theorem box12132_13_gram51_checked : box12132_13_gram51.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram50_left = true :=
  Tree.checkToFrom_close_eq box12132_13_gram51_run (by decide +kernel)

private def box12132_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram50_right.bind (run row12132Orientation.signs 3 0x53a775415310))).map Grid.toRows)
private def box12132_13_gram52_run0 : Option (Grid 12) := box12132_13_gram52_run0Rows.map Grid.ofRows
private theorem box12132_13_gram52_run0_eq : (box12132_13_gram50_right.bind (run row12132Orientation.signs 3 0x53a775415310)) = box12132_13_gram52_run0 := by decide +kernel

private theorem box12132_13_gram52_run : box12132_13_gram50_right.bind (run row12132Orientation.signs 3 0x53a775415310) = box12132_13_gram52_run0 :=
  box12132_13_gram52_run0_eq

def box12132_13_gram52 : Tree 12 := .close 3 0x53a775415310
private theorem box12132_13_gram52_checked : box12132_13_gram52.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram50_right = true :=
  Tree.checkToFrom_close_eq box12132_13_gram52_run (by decide +kernel)

def box12132_13_gram50 : Tree 12 := .split 8 0x75a354a1531053a791a4a17350a2a031 1 5 (92531949720235) box12132_13_gram51 box12132_13_gram52
private theorem box12132_13_gram50_checked : box12132_13_gram50.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram49_left = true :=
  Tree.checkToFrom_split_eq box12132_13_gram50_run box12132_13_gram50_left_eq box12132_13_gram50_right_eq box12132_13_gram51_checked box12132_13_gram52_checked

private theorem box12132_13_gram53_run : box12132_13_gram49_right.bind (run row12132Orientation.signs 0 0x0) = box12132_13_gram49_right :=
  run_from_zero row12132Orientation.signs 0 box12132_13_gram49_right

private def box12132_13_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram49_right 0 0 1 10 (54170357454130) false).map Grid.toRows)
private def box12132_13_gram53_left : Option (Grid 12) := box12132_13_gram53_leftRows.map Grid.ofRows
private theorem box12132_13_gram53_left_eq : splitChild? row12132Orientation.signs box12132_13_gram49_right 0 0 1 10 (54170357454130) false = box12132_13_gram53_left := by decide +kernel

private def box12132_13_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram49_right 0 0 1 10 (54170357454130) true).map Grid.toRows)
private def box12132_13_gram53_right : Option (Grid 12) := box12132_13_gram53_rightRows.map Grid.ofRows
private theorem box12132_13_gram53_right_eq : splitChild? row12132Orientation.signs box12132_13_gram49_right 0 0 1 10 (54170357454130) true = box12132_13_gram53_right := by decide +kernel

private def box12132_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram53_left.bind (run row12132Orientation.signs 15 0xa971975171a991a797a5517475a175a353212130321021a591a454a1a251))).map Grid.toRows)
private def box12132_13_gram54_run0 : Option (Grid 12) := box12132_13_gram54_run0Rows.map Grid.ofRows
private theorem box12132_13_gram54_run0_eq : (box12132_13_gram53_left.bind (run row12132Orientation.signs 15 0xa971975171a991a797a5517475a175a353212130321021a591a454a1a251)) = box12132_13_gram54_run0 := by decide +kernel

private theorem box12132_13_gram54_run : box12132_13_gram53_left.bind (run row12132Orientation.signs 15 0xa971975171a991a797a5517475a175a353212130321021a591a454a1a251) = box12132_13_gram54_run0 :=
  box12132_13_gram54_run0_eq

def box12132_13_gram54 : Tree 12 := .close 15 0xa971975171a991a797a5517475a175a353212130321021a591a454a1a251
private theorem box12132_13_gram54_checked : box12132_13_gram54.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram53_left = true :=
  Tree.checkToFrom_close_eq box12132_13_gram54_run (by decide +kernel)

private def box12132_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram53_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4))).map Grid.toRows)
private def box12132_13_gram55_run0 : Option (Grid 12) := box12132_13_gram55_run0Rows.map Grid.ofRows
private theorem box12132_13_gram55_run0_eq : (box12132_13_gram53_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4)) = box12132_13_gram55_run0 := by decide +kernel

private theorem box12132_13_gram55_run : box12132_13_gram53_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4) = box12132_13_gram55_run0 :=
  box12132_13_gram55_run0_eq

def box12132_13_gram55 : Tree 12 := .close 4 0x705275a1759191a4
private theorem box12132_13_gram55_checked : box12132_13_gram55.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram53_right = true :=
  Tree.checkToFrom_close_eq box12132_13_gram55_run (by decide +kernel)

def box12132_13_gram53 : Tree 12 := .split 0 0x0 1 10 (54170357454130) box12132_13_gram54 box12132_13_gram55
private theorem box12132_13_gram53_checked : box12132_13_gram53.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram49_right = true :=
  Tree.checkToFrom_split_eq box12132_13_gram53_run box12132_13_gram53_left_eq box12132_13_gram53_right_eq box12132_13_gram54_checked box12132_13_gram55_checked

def box12132_13_gram49 : Tree 12 := .split 0 0x0 3 10 (-163640562402262) box12132_13_gram50 box12132_13_gram53
private theorem box12132_13_gram49_checked : box12132_13_gram49.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram43_right = true :=
  Tree.checkToFrom_split_eq box12132_13_gram49_run box12132_13_gram49_left_eq box12132_13_gram49_right_eq box12132_13_gram50_checked box12132_13_gram53_checked

def box12132_13_gram43 : Tree 12 := .split 0 0x0 1 5 (69246342497168) box12132_13_gram44 box12132_13_gram49
private theorem box12132_13_gram43_checked : box12132_13_gram43.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram42_left = true :=
  Tree.checkToFrom_split_eq box12132_13_gram43_run box12132_13_gram43_left_eq box12132_13_gram43_right_eq box12132_13_gram44_checked box12132_13_gram49_checked

private def box12132_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram42_right.bind (run row12132Orientation.signs 8 0xa1b991a4ba94a194b1a3b49393a191a4))).map Grid.toRows)
private def box12132_13_gram56_run0 : Option (Grid 12) := box12132_13_gram56_run0Rows.map Grid.ofRows
private theorem box12132_13_gram56_run0_eq : (box12132_13_gram42_right.bind (run row12132Orientation.signs 8 0xa1b991a4ba94a194b1a3b49393a191a4)) = box12132_13_gram56_run0 := by decide +kernel

private theorem box12132_13_gram56_run : box12132_13_gram42_right.bind (run row12132Orientation.signs 8 0xa1b991a4ba94a194b1a3b49393a191a4) = box12132_13_gram56_run0 :=
  box12132_13_gram56_run0_eq

def box12132_13_gram56 : Tree 12 := .close 8 0xa1b991a4ba94a194b1a3b49393a191a4
private theorem box12132_13_gram56_checked : box12132_13_gram56.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram42_right = true :=
  Tree.checkToFrom_close_eq box12132_13_gram56_run (by decide +kernel)

def box12132_13_gram42 : Tree 12 := .split 0 0x0 1 10 (80658422805933) box12132_13_gram43 box12132_13_gram56
private theorem box12132_13_gram42_checked : box12132_13_gram42.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram41_left = true :=
  Tree.checkToFrom_split_eq box12132_13_gram42_run box12132_13_gram42_left_eq box12132_13_gram42_right_eq box12132_13_gram43_checked box12132_13_gram56_checked

private theorem box12132_13_gram57_run : box12132_13_gram41_right.bind (run row12132Orientation.signs 0 0x0) = box12132_13_gram41_right :=
  run_from_zero row12132Orientation.signs 0 box12132_13_gram41_right

private def box12132_13_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram41_right 0 0 1 10 (91611540871397) false).map Grid.toRows)
private def box12132_13_gram57_left : Option (Grid 12) := box12132_13_gram57_leftRows.map Grid.ofRows
private theorem box12132_13_gram57_left_eq : splitChild? row12132Orientation.signs box12132_13_gram41_right 0 0 1 10 (91611540871397) false = box12132_13_gram57_left := by decide +kernel

private def box12132_13_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram41_right 0 0 1 10 (91611540871397) true).map Grid.toRows)
private def box12132_13_gram57_right : Option (Grid 12) := box12132_13_gram57_rightRows.map Grid.ofRows
private theorem box12132_13_gram57_right_eq : splitChild? row12132Orientation.signs box12132_13_gram41_right 0 0 1 10 (91611540871397) true = box12132_13_gram57_right := by decide +kernel

private theorem box12132_13_gram58_run : box12132_13_gram57_left.bind (run row12132Orientation.signs 0 0x0) = box12132_13_gram57_left :=
  run_from_zero row12132Orientation.signs 0 box12132_13_gram57_left

private def box12132_13_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram57_left 0 0 1 5 (69246342497168) false).map Grid.toRows)
private def box12132_13_gram58_left : Option (Grid 12) := box12132_13_gram58_leftRows.map Grid.ofRows
private theorem box12132_13_gram58_left_eq : splitChild? row12132Orientation.signs box12132_13_gram57_left 0 0 1 5 (69246342497168) false = box12132_13_gram58_left := by decide +kernel

private def box12132_13_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram57_left 0 0 1 5 (69246342497168) true).map Grid.toRows)
private def box12132_13_gram58_right : Option (Grid 12) := box12132_13_gram58_rightRows.map Grid.ofRows
private theorem box12132_13_gram58_right_eq : splitChild? row12132Orientation.signs box12132_13_gram57_left 0 0 1 5 (69246342497168) true = box12132_13_gram58_right := by decide +kernel

private theorem box12132_13_gram59_run : box12132_13_gram58_left.bind (run row12132Orientation.signs 0 0x0) = box12132_13_gram58_left :=
  run_from_zero row12132Orientation.signs 0 box12132_13_gram58_left

private def box12132_13_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram58_left 0 0 3 10 (-73001715535640) false).map Grid.toRows)
private def box12132_13_gram59_left : Option (Grid 12) := box12132_13_gram59_leftRows.map Grid.ofRows
private theorem box12132_13_gram59_left_eq : splitChild? row12132Orientation.signs box12132_13_gram58_left 0 0 3 10 (-73001715535640) false = box12132_13_gram59_left := by decide +kernel

private def box12132_13_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram58_left 0 0 3 10 (-73001715535640) true).map Grid.toRows)
private def box12132_13_gram59_right : Option (Grid 12) := box12132_13_gram59_rightRows.map Grid.ofRows
private theorem box12132_13_gram59_right_eq : splitChild? row12132Orientation.signs box12132_13_gram58_left 0 0 3 10 (-73001715535640) true = box12132_13_gram59_right := by decide +kernel

private theorem box12132_13_gram60_run : box12132_13_gram59_left.bind (run row12132Orientation.signs 0 0x0) = box12132_13_gram59_left :=
  run_from_zero row12132Orientation.signs 0 box12132_13_gram59_left

private def box12132_13_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram59_left 0 0 1 10 (59646916486862) false).map Grid.toRows)
private def box12132_13_gram60_left : Option (Grid 12) := box12132_13_gram60_leftRows.map Grid.ofRows
private theorem box12132_13_gram60_left_eq : splitChild? row12132Orientation.signs box12132_13_gram59_left 0 0 1 10 (59646916486862) false = box12132_13_gram60_left := by decide +kernel

private def box12132_13_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram59_left 0 0 1 10 (59646916486862) true).map Grid.toRows)
private def box12132_13_gram60_right : Option (Grid 12) := box12132_13_gram60_rightRows.map Grid.ofRows
private theorem box12132_13_gram60_right_eq : splitChild? row12132Orientation.signs box12132_13_gram59_left 0 0 1 10 (59646916486862) true = box12132_13_gram60_right := by decide +kernel

private def box12132_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram60_left.bind (run row12132Orientation.signs 7 0xa37171a991a797a5719591a475a1))).map Grid.toRows)
private def box12132_13_gram61_run0 : Option (Grid 12) := box12132_13_gram61_run0Rows.map Grid.ofRows
private theorem box12132_13_gram61_run0_eq : (box12132_13_gram60_left.bind (run row12132Orientation.signs 7 0xa37171a991a797a5719591a475a1)) = box12132_13_gram61_run0 := by decide +kernel

private theorem box12132_13_gram61_run : box12132_13_gram60_left.bind (run row12132Orientation.signs 7 0xa37171a991a797a5719591a475a1) = box12132_13_gram61_run0 :=
  box12132_13_gram61_run0_eq

def box12132_13_gram61 : Tree 12 := .close 7 0xa37171a991a797a5719591a475a1
private theorem box12132_13_gram61_checked : box12132_13_gram61.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram60_left = true :=
  Tree.checkToFrom_close_eq box12132_13_gram61_run (by decide +kernel)

private def box12132_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram60_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4))).map Grid.toRows)
private def box12132_13_gram62_run0 : Option (Grid 12) := box12132_13_gram62_run0Rows.map Grid.ofRows
private theorem box12132_13_gram62_run0_eq : (box12132_13_gram60_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4)) = box12132_13_gram62_run0 := by decide +kernel

private theorem box12132_13_gram62_run : box12132_13_gram60_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4) = box12132_13_gram62_run0 :=
  box12132_13_gram62_run0_eq

def box12132_13_gram62 : Tree 12 := .close 4 0x705275a1759191a4
private theorem box12132_13_gram62_checked : box12132_13_gram62.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram60_right = true :=
  Tree.checkToFrom_close_eq box12132_13_gram62_run (by decide +kernel)

def box12132_13_gram60 : Tree 12 := .split 0 0x0 1 10 (59646916486862) box12132_13_gram61 box12132_13_gram62
private theorem box12132_13_gram60_checked : box12132_13_gram60.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram59_left = true :=
  Tree.checkToFrom_split_eq box12132_13_gram60_run box12132_13_gram60_left_eq box12132_13_gram60_right_eq box12132_13_gram61_checked box12132_13_gram62_checked

private theorem box12132_13_gram63_run : box12132_13_gram59_right.bind (run row12132Orientation.signs 0 0x0) = box12132_13_gram59_right :=
  run_from_zero row12132Orientation.signs 0 box12132_13_gram59_right

private def box12132_13_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram59_right 0 0 1 10 (59646916486862) false).map Grid.toRows)
private def box12132_13_gram63_left : Option (Grid 12) := box12132_13_gram63_leftRows.map Grid.ofRows
private theorem box12132_13_gram63_left_eq : splitChild? row12132Orientation.signs box12132_13_gram59_right 0 0 1 10 (59646916486862) false = box12132_13_gram63_left := by decide +kernel

private def box12132_13_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram59_right 0 0 1 10 (59646916486862) true).map Grid.toRows)
private def box12132_13_gram63_right : Option (Grid 12) := box12132_13_gram63_rightRows.map Grid.ofRows
private theorem box12132_13_gram63_right_eq : splitChild? row12132Orientation.signs box12132_13_gram59_right 0 0 1 10 (59646916486862) true = box12132_13_gram63_right := by decide +kernel

private def box12132_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram63_left.bind (run row12132Orientation.signs 3 0x53a775a153a1))).map Grid.toRows)
private def box12132_13_gram64_run0 : Option (Grid 12) := box12132_13_gram64_run0Rows.map Grid.ofRows
private theorem box12132_13_gram64_run0_eq : (box12132_13_gram63_left.bind (run row12132Orientation.signs 3 0x53a775a153a1)) = box12132_13_gram64_run0 := by decide +kernel

private theorem box12132_13_gram64_run : box12132_13_gram63_left.bind (run row12132Orientation.signs 3 0x53a775a153a1) = box12132_13_gram64_run0 :=
  box12132_13_gram64_run0_eq

def box12132_13_gram64 : Tree 12 := .close 3 0x53a775a153a1
private theorem box12132_13_gram64_checked : box12132_13_gram64.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram63_left = true :=
  Tree.checkToFrom_close_eq box12132_13_gram64_run (by decide +kernel)

private def box12132_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram63_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4))).map Grid.toRows)
private def box12132_13_gram65_run0 : Option (Grid 12) := box12132_13_gram65_run0Rows.map Grid.ofRows
private theorem box12132_13_gram65_run0_eq : (box12132_13_gram63_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4)) = box12132_13_gram65_run0 := by decide +kernel

private theorem box12132_13_gram65_run : box12132_13_gram63_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4) = box12132_13_gram65_run0 :=
  box12132_13_gram65_run0_eq

def box12132_13_gram65 : Tree 12 := .close 4 0x705275a1759191a4
private theorem box12132_13_gram65_checked : box12132_13_gram65.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram63_right = true :=
  Tree.checkToFrom_close_eq box12132_13_gram65_run (by decide +kernel)

def box12132_13_gram63 : Tree 12 := .split 0 0x0 1 10 (59646916486862) box12132_13_gram64 box12132_13_gram65
private theorem box12132_13_gram63_checked : box12132_13_gram63.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram59_right = true :=
  Tree.checkToFrom_split_eq box12132_13_gram63_run box12132_13_gram63_left_eq box12132_13_gram63_right_eq box12132_13_gram64_checked box12132_13_gram65_checked

def box12132_13_gram59 : Tree 12 := .split 0 0x0 3 10 (-73001715535640) box12132_13_gram60 box12132_13_gram63
private theorem box12132_13_gram59_checked : box12132_13_gram59.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram58_left = true :=
  Tree.checkToFrom_split_eq box12132_13_gram59_run box12132_13_gram59_left_eq box12132_13_gram59_right_eq box12132_13_gram60_checked box12132_13_gram63_checked

private theorem box12132_13_gram66_run : box12132_13_gram58_right.bind (run row12132Orientation.signs 0 0x0) = box12132_13_gram58_right :=
  run_from_zero row12132Orientation.signs 0 box12132_13_gram58_right

private def box12132_13_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram58_right 0 0 3 10 (-73001715535640) false).map Grid.toRows)
private def box12132_13_gram66_left : Option (Grid 12) := box12132_13_gram66_leftRows.map Grid.ofRows
private theorem box12132_13_gram66_left_eq : splitChild? row12132Orientation.signs box12132_13_gram58_right 0 0 3 10 (-73001715535640) false = box12132_13_gram66_left := by decide +kernel

private def box12132_13_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram58_right 0 0 3 10 (-73001715535640) true).map Grid.toRows)
private def box12132_13_gram66_right : Option (Grid 12) := box12132_13_gram66_rightRows.map Grid.ofRows
private theorem box12132_13_gram66_right_eq : splitChild? row12132Orientation.signs box12132_13_gram58_right 0 0 3 10 (-73001715535640) true = box12132_13_gram66_right := by decide +kernel

private theorem box12132_13_gram67_run : box12132_13_gram66_left.bind (run row12132Orientation.signs 0 0x0) = box12132_13_gram66_left :=
  run_from_zero row12132Orientation.signs 0 box12132_13_gram66_left

private def box12132_13_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram66_left 0 0 1 10 (59646916486862) false).map Grid.toRows)
private def box12132_13_gram67_left : Option (Grid 12) := box12132_13_gram67_leftRows.map Grid.ofRows
private theorem box12132_13_gram67_left_eq : splitChild? row12132Orientation.signs box12132_13_gram66_left 0 0 1 10 (59646916486862) false = box12132_13_gram67_left := by decide +kernel

private def box12132_13_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram66_left 0 0 1 10 (59646916486862) true).map Grid.toRows)
private def box12132_13_gram67_right : Option (Grid 12) := box12132_13_gram67_rightRows.map Grid.ofRows
private theorem box12132_13_gram67_right_eq : splitChild? row12132Orientation.signs box12132_13_gram66_left 0 0 1 10 (59646916486862) true = box12132_13_gram67_right := by decide +kernel

private def box12132_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram67_left.bind (run row12132Orientation.signs 11 0x312021a532a1a251a231213032102130321021a5a251))).map Grid.toRows)
private def box12132_13_gram68_run0 : Option (Grid 12) := box12132_13_gram68_run0Rows.map Grid.ofRows
private theorem box12132_13_gram68_run0_eq : (box12132_13_gram67_left.bind (run row12132Orientation.signs 11 0x312021a532a1a251a231213032102130321021a5a251)) = box12132_13_gram68_run0 := by decide +kernel

private theorem box12132_13_gram68_run : box12132_13_gram67_left.bind (run row12132Orientation.signs 11 0x312021a532a1a251a231213032102130321021a5a251) = box12132_13_gram68_run0 :=
  box12132_13_gram68_run0_eq

def box12132_13_gram68 : Tree 12 := .close 11 0x312021a532a1a251a231213032102130321021a5a251
private theorem box12132_13_gram68_checked : box12132_13_gram68.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram67_left = true :=
  Tree.checkToFrom_close_eq box12132_13_gram68_run (by decide +kernel)

private def box12132_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram67_right.bind (run row12132Orientation.signs 32 0x705275a17591975151a771a575a37591539193a751a775a397a295a17591539192512130321093a753a751a775a3215397a295a175915391925193a753a751a797a295a175919751925192a591a4a251))).map Grid.toRows)
private def box12132_13_gram69_run0 : Option (Grid 12) := box12132_13_gram69_run0Rows.map Grid.ofRows
private theorem box12132_13_gram69_run0_eq : (box12132_13_gram67_right.bind (run row12132Orientation.signs 32 0x705275a17591975151a771a575a37591539193a751a775a397a295a17591539192512130321093a753a751a775a3215397a295a175915391925193a753a751a797a295a175919751925192a591a4a251)) = box12132_13_gram69_run0 := by decide +kernel

private def box12132_13_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram69_run0.bind (run row12132Orientation.signs 8 0x705275a17591975151a771a575a37591))).map Grid.toRows)
private def box12132_13_gram69_run32 : Option (Grid 12) := box12132_13_gram69_run32Rows.map Grid.ofRows
private theorem box12132_13_gram69_run32_eq : (box12132_13_gram69_run0.bind (run row12132Orientation.signs 8 0x705275a17591975151a771a575a37591)) = box12132_13_gram69_run32 := by decide +kernel

private theorem box12132_13_gram69_run : box12132_13_gram67_right.bind (run row12132Orientation.signs 40 0x705275a17591975151a771a575a37591539193a751a775a397a295a17591539192512130321093a753a751a775a3215397a295a175915391925193a753a751a797a295a175919751925192a591a4a251) = box12132_13_gram69_run32 :=
  run_from_eq row12132Orientation.signs 32 8 0x705275a17591975151a771a575a37591539193a751a775a397a295a17591539192512130321093a753a751a775a3215397a295a175915391925193a753a751a797a295a175919751925192a591a4a251 box12132_13_gram69_run0_eq (box12132_13_gram69_run32_eq)

def box12132_13_gram69 : Tree 12 := .close 40 0x705275a17591975151a771a575a37591539193a751a775a397a295a17591539192512130321093a753a751a775a3215397a295a175915391925193a753a751a797a295a175919751925192a591a4a251
private theorem box12132_13_gram69_checked : box12132_13_gram69.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram67_right = true :=
  Tree.checkToFrom_close_eq box12132_13_gram69_run (by decide +kernel)

def box12132_13_gram67 : Tree 12 := .split 0 0x0 1 10 (59646916486862) box12132_13_gram68 box12132_13_gram69
private theorem box12132_13_gram67_checked : box12132_13_gram67.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram66_left = true :=
  Tree.checkToFrom_split_eq box12132_13_gram67_run box12132_13_gram67_left_eq box12132_13_gram67_right_eq box12132_13_gram68_checked box12132_13_gram69_checked

private theorem box12132_13_gram70_run : box12132_13_gram66_right.bind (run row12132Orientation.signs 0 0x0) = box12132_13_gram66_right :=
  run_from_zero row12132Orientation.signs 0 box12132_13_gram66_right

private def box12132_13_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram66_right 0 0 1 10 (59646916486862) false).map Grid.toRows)
private def box12132_13_gram70_left : Option (Grid 12) := box12132_13_gram70_leftRows.map Grid.ofRows
private theorem box12132_13_gram70_left_eq : splitChild? row12132Orientation.signs box12132_13_gram66_right 0 0 1 10 (59646916486862) false = box12132_13_gram70_left := by decide +kernel

private def box12132_13_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram66_right 0 0 1 10 (59646916486862) true).map Grid.toRows)
private def box12132_13_gram70_right : Option (Grid 12) := box12132_13_gram70_rightRows.map Grid.ofRows
private theorem box12132_13_gram70_right_eq : splitChild? row12132Orientation.signs box12132_13_gram66_right 0 0 1 10 (59646916486862) true = box12132_13_gram70_right := by decide +kernel

private def box12132_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram70_left.bind (run row12132Orientation.signs 4 0x312021a532a1a251))).map Grid.toRows)
private def box12132_13_gram71_run0 : Option (Grid 12) := box12132_13_gram71_run0Rows.map Grid.ofRows
private theorem box12132_13_gram71_run0_eq : (box12132_13_gram70_left.bind (run row12132Orientation.signs 4 0x312021a532a1a251)) = box12132_13_gram71_run0 := by decide +kernel

private theorem box12132_13_gram71_run : box12132_13_gram70_left.bind (run row12132Orientation.signs 4 0x312021a532a1a251) = box12132_13_gram71_run0 :=
  box12132_13_gram71_run0_eq

def box12132_13_gram71 : Tree 12 := .close 4 0x312021a532a1a251
private theorem box12132_13_gram71_checked : box12132_13_gram71.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram70_left = true :=
  Tree.checkToFrom_close_eq box12132_13_gram71_run (by decide +kernel)

private def box12132_13_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram70_right.bind (run row12132Orientation.signs 2 0x975191a4))).map Grid.toRows)
private def box12132_13_gram72_run0 : Option (Grid 12) := box12132_13_gram72_run0Rows.map Grid.ofRows
private theorem box12132_13_gram72_run0_eq : (box12132_13_gram70_right.bind (run row12132Orientation.signs 2 0x975191a4)) = box12132_13_gram72_run0 := by decide +kernel

private theorem box12132_13_gram72_run : box12132_13_gram70_right.bind (run row12132Orientation.signs 2 0x975191a4) = box12132_13_gram72_run0 :=
  box12132_13_gram72_run0_eq

private def box12132_13_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram72_run0 0 0 3 10 (-50342003818984) false).map Grid.toRows)
private def box12132_13_gram72_left : Option (Grid 12) := box12132_13_gram72_leftRows.map Grid.ofRows
private theorem box12132_13_gram72_left_eq : splitChild? row12132Orientation.signs box12132_13_gram72_run0 0 0 3 10 (-50342003818984) false = box12132_13_gram72_left := by decide +kernel

private def box12132_13_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram72_run0 0 0 3 10 (-50342003818984) true).map Grid.toRows)
private def box12132_13_gram72_right : Option (Grid 12) := box12132_13_gram72_rightRows.map Grid.ofRows
private theorem box12132_13_gram72_right_eq : splitChild? row12132Orientation.signs box12132_13_gram72_run0 0 0 3 10 (-50342003818984) true = box12132_13_gram72_right := by decide +kernel

private def box12132_13_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram72_left.bind (run row12132Orientation.signs 8 0xa07370a3a031a09393a1903193a793a1))).map Grid.toRows)
private def box12132_13_gram73_run0 : Option (Grid 12) := box12132_13_gram73_run0Rows.map Grid.ofRows
private theorem box12132_13_gram73_run0_eq : (box12132_13_gram72_left.bind (run row12132Orientation.signs 8 0xa07370a3a031a09393a1903193a793a1)) = box12132_13_gram73_run0 := by decide +kernel

private theorem box12132_13_gram73_run : box12132_13_gram72_left.bind (run row12132Orientation.signs 8 0xa07370a3a031a09393a1903193a793a1) = box12132_13_gram73_run0 :=
  box12132_13_gram73_run0_eq

def box12132_13_gram73 : Tree 12 := .close 8 0xa07370a3a031a09393a1903193a793a1
private theorem box12132_13_gram73_checked : box12132_13_gram73.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram72_left = true :=
  Tree.checkToFrom_close_eq box12132_13_gram73_run (by decide +kernel)

private def box12132_13_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram72_right.bind (run row12132Orientation.signs 5 0xa320a031a051503153a1))).map Grid.toRows)
private def box12132_13_gram74_run0 : Option (Grid 12) := box12132_13_gram74_run0Rows.map Grid.ofRows
private theorem box12132_13_gram74_run0_eq : (box12132_13_gram72_right.bind (run row12132Orientation.signs 5 0xa320a031a051503153a1)) = box12132_13_gram74_run0 := by decide +kernel

private theorem box12132_13_gram74_run : box12132_13_gram72_right.bind (run row12132Orientation.signs 5 0xa320a031a051503153a1) = box12132_13_gram74_run0 :=
  box12132_13_gram74_run0_eq

def box12132_13_gram74 : Tree 12 := .close 5 0xa320a031a051503153a1
private theorem box12132_13_gram74_checked : box12132_13_gram74.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram72_right = true :=
  Tree.checkToFrom_close_eq box12132_13_gram74_run (by decide +kernel)

def box12132_13_gram72 : Tree 12 := .split 2 0x975191a4 3 10 (-50342003818984) box12132_13_gram73 box12132_13_gram74
private theorem box12132_13_gram72_checked : box12132_13_gram72.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram70_right = true :=
  Tree.checkToFrom_split_eq box12132_13_gram72_run box12132_13_gram72_left_eq box12132_13_gram72_right_eq box12132_13_gram73_checked box12132_13_gram74_checked

def box12132_13_gram70 : Tree 12 := .split 0 0x0 1 10 (59646916486862) box12132_13_gram71 box12132_13_gram72
private theorem box12132_13_gram70_checked : box12132_13_gram70.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram66_right = true :=
  Tree.checkToFrom_split_eq box12132_13_gram70_run box12132_13_gram70_left_eq box12132_13_gram70_right_eq box12132_13_gram71_checked box12132_13_gram72_checked

def box12132_13_gram66 : Tree 12 := .split 0 0x0 3 10 (-73001715535640) box12132_13_gram67 box12132_13_gram70
private theorem box12132_13_gram66_checked : box12132_13_gram66.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram58_right = true :=
  Tree.checkToFrom_split_eq box12132_13_gram66_run box12132_13_gram66_left_eq box12132_13_gram66_right_eq box12132_13_gram67_checked box12132_13_gram70_checked

def box12132_13_gram58 : Tree 12 := .split 0 0x0 1 5 (69246342497168) box12132_13_gram59 box12132_13_gram66
private theorem box12132_13_gram58_checked : box12132_13_gram58.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram57_left = true :=
  Tree.checkToFrom_split_eq box12132_13_gram58_run box12132_13_gram58_left_eq box12132_13_gram58_right_eq box12132_13_gram59_checked box12132_13_gram66_checked

private def box12132_13_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram57_right.bind (run row12132Orientation.signs 8 0x7052759197a195a1a19491a4a19491a4))).map Grid.toRows)
private def box12132_13_gram75_run0 : Option (Grid 12) := box12132_13_gram75_run0Rows.map Grid.ofRows
private theorem box12132_13_gram75_run0_eq : (box12132_13_gram57_right.bind (run row12132Orientation.signs 8 0x7052759197a195a1a19491a4a19491a4)) = box12132_13_gram75_run0 := by decide +kernel

private theorem box12132_13_gram75_run : box12132_13_gram57_right.bind (run row12132Orientation.signs 8 0x7052759197a195a1a19491a4a19491a4) = box12132_13_gram75_run0 :=
  box12132_13_gram75_run0_eq

def box12132_13_gram75 : Tree 12 := .close 8 0x7052759197a195a1a19491a4a19491a4
private theorem box12132_13_gram75_checked : box12132_13_gram75.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram57_right = true :=
  Tree.checkToFrom_close_eq box12132_13_gram75_run (by decide +kernel)

def box12132_13_gram57 : Tree 12 := .split 0 0x0 1 10 (91611540871397) box12132_13_gram58 box12132_13_gram75
private theorem box12132_13_gram57_checked : box12132_13_gram57.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram41_right = true :=
  Tree.checkToFrom_split_eq box12132_13_gram57_run box12132_13_gram57_left_eq box12132_13_gram57_right_eq box12132_13_gram58_checked box12132_13_gram75_checked

def box12132_13_gram41 : Tree 12 := .split 0 0x0 3 10 (-118321138968951) box12132_13_gram42 box12132_13_gram57
private theorem box12132_13_gram41_checked : box12132_13_gram41.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram40_left = true :=
  Tree.checkToFrom_split_eq box12132_13_gram41_run box12132_13_gram41_left_eq box12132_13_gram41_right_eq box12132_13_gram42_checked box12132_13_gram57_checked

private def box12132_13_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram40_right.bind (run row12132Orientation.signs 9 0x321051322130321021303210213032102153))).map Grid.toRows)
private def box12132_13_gram76_run0 : Option (Grid 12) := box12132_13_gram76_run0Rows.map Grid.ofRows
private theorem box12132_13_gram76_run0_eq : (box12132_13_gram40_right.bind (run row12132Orientation.signs 9 0x321051322130321021303210213032102153)) = box12132_13_gram76_run0 := by decide +kernel

private theorem box12132_13_gram76_run : box12132_13_gram40_right.bind (run row12132Orientation.signs 9 0x321051322130321021303210213032102153) = box12132_13_gram76_run0 :=
  box12132_13_gram76_run0_eq

private def box12132_13_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram76_run0 0 0 3 10 (-118321138968951) false).map Grid.toRows)
private def box12132_13_gram76_left : Option (Grid 12) := box12132_13_gram76_leftRows.map Grid.ofRows
private theorem box12132_13_gram76_left_eq : splitChild? row12132Orientation.signs box12132_13_gram76_run0 0 0 3 10 (-118321138968951) false = box12132_13_gram76_left := by decide +kernel

private def box12132_13_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram76_run0 0 0 3 10 (-118321138968951) true).map Grid.toRows)
private def box12132_13_gram76_right : Option (Grid 12) := box12132_13_gram76_rightRows.map Grid.ofRows
private theorem box12132_13_gram76_right_eq : splitChild? row12132Orientation.signs box12132_13_gram76_run0 0 0 3 10 (-118321138968951) true = box12132_13_gram76_right := by decide +kernel

private theorem box12132_13_gram77_run : box12132_13_gram76_left.bind (run row12132Orientation.signs 0 0x0) = box12132_13_gram76_left :=
  run_from_zero row12132Orientation.signs 0 box12132_13_gram76_left

private def box12132_13_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram76_left 0 0 1 10 (80658422805933) false).map Grid.toRows)
private def box12132_13_gram77_left : Option (Grid 12) := box12132_13_gram77_leftRows.map Grid.ofRows
private theorem box12132_13_gram77_left_eq : splitChild? row12132Orientation.signs box12132_13_gram76_left 0 0 1 10 (80658422805933) false = box12132_13_gram77_left := by decide +kernel

private def box12132_13_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram76_left 0 0 1 10 (80658422805933) true).map Grid.toRows)
private def box12132_13_gram77_right : Option (Grid 12) := box12132_13_gram77_rightRows.map Grid.ofRows
private theorem box12132_13_gram77_right_eq : splitChild? row12132Orientation.signs box12132_13_gram76_left 0 0 1 10 (80658422805933) true = box12132_13_gram77_right := by decide +kernel

private def box12132_13_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram77_left.bind (run row12132Orientation.signs 1 0x81a5))).map Grid.toRows)
private def box12132_13_gram78_run0 : Option (Grid 12) := box12132_13_gram78_run0Rows.map Grid.ofRows
private theorem box12132_13_gram78_run0_eq : (box12132_13_gram77_left.bind (run row12132Orientation.signs 1 0x81a5)) = box12132_13_gram78_run0 := by decide +kernel

private theorem box12132_13_gram78_run : box12132_13_gram77_left.bind (run row12132Orientation.signs 1 0x81a5) = box12132_13_gram78_run0 :=
  box12132_13_gram78_run0_eq

private def box12132_13_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram78_run0 0 0 3 10 (-163640562402262) false).map Grid.toRows)
private def box12132_13_gram78_left : Option (Grid 12) := box12132_13_gram78_leftRows.map Grid.ofRows
private theorem box12132_13_gram78_left_eq : splitChild? row12132Orientation.signs box12132_13_gram78_run0 0 0 3 10 (-163640562402262) false = box12132_13_gram78_left := by decide +kernel

private def box12132_13_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram78_run0 0 0 3 10 (-163640562402262) true).map Grid.toRows)
private def box12132_13_gram78_right : Option (Grid 12) := box12132_13_gram78_rightRows.map Grid.ofRows
private theorem box12132_13_gram78_right_eq : splitChild? row12132Orientation.signs box12132_13_gram78_run0 0 0 3 10 (-163640562402262) true = box12132_13_gram78_right := by decide +kernel

private def box12132_13_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram78_left.bind (run row12132Orientation.signs 13 0x30744031743043104073704343a17081403187a3a17343a1a831))).map Grid.toRows)
private def box12132_13_gram79_run0 : Option (Grid 12) := box12132_13_gram79_run0Rows.map Grid.ofRows
private theorem box12132_13_gram79_run0_eq : (box12132_13_gram78_left.bind (run row12132Orientation.signs 13 0x30744031743043104073704343a17081403187a3a17343a1a831)) = box12132_13_gram79_run0 := by decide +kernel

private theorem box12132_13_gram79_run : box12132_13_gram78_left.bind (run row12132Orientation.signs 13 0x30744031743043104073704343a17081403187a3a17343a1a831) = box12132_13_gram79_run0 :=
  box12132_13_gram79_run0_eq

def box12132_13_gram79 : Tree 12 := .close 13 0x30744031743043104073704343a17081403187a3a17343a1a831
private theorem box12132_13_gram79_checked : box12132_13_gram79.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram78_left = true :=
  Tree.checkToFrom_close_eq box12132_13_gram79_run (by decide +kernel)

private theorem box12132_13_gram80_run : box12132_13_gram78_right.bind (run row12132Orientation.signs 0 0x0) = box12132_13_gram78_right :=
  run_from_zero row12132Orientation.signs 0 box12132_13_gram78_right

private def box12132_13_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram78_right 0 0 1 5 (160701294766096) false).map Grid.toRows)
private def box12132_13_gram80_left : Option (Grid 12) := box12132_13_gram80_leftRows.map Grid.ofRows
private theorem box12132_13_gram80_left_eq : splitChild? row12132Orientation.signs box12132_13_gram78_right 0 0 1 5 (160701294766096) false = box12132_13_gram80_left := by decide +kernel

private def box12132_13_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram78_right 0 0 1 5 (160701294766096) true).map Grid.toRows)
private def box12132_13_gram80_right : Option (Grid 12) := box12132_13_gram80_rightRows.map Grid.ofRows
private theorem box12132_13_gram80_right_eq : splitChild? row12132Orientation.signs box12132_13_gram78_right 0 0 1 5 (160701294766096) true = box12132_13_gram80_right := by decide +kernel

private def box12132_13_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram80_left.bind (run row12132Orientation.signs 20 0x91a7975375a1932193a797a593a592a491a475a3a15292a142a1a251425153212130321021a5a251))).map Grid.toRows)
private def box12132_13_gram81_run0 : Option (Grid 12) := box12132_13_gram81_run0Rows.map Grid.ofRows
private theorem box12132_13_gram81_run0_eq : (box12132_13_gram80_left.bind (run row12132Orientation.signs 20 0x91a7975375a1932193a797a593a592a491a475a3a15292a142a1a251425153212130321021a5a251)) = box12132_13_gram81_run0 := by decide +kernel

private theorem box12132_13_gram81_run : box12132_13_gram80_left.bind (run row12132Orientation.signs 20 0x91a7975375a1932193a797a593a592a491a475a3a15292a142a1a251425153212130321021a5a251) = box12132_13_gram81_run0 :=
  box12132_13_gram81_run0_eq

def box12132_13_gram81 : Tree 12 := .close 20 0x91a7975375a1932193a797a593a592a491a475a3a15292a142a1a251425153212130321021a5a251
private theorem box12132_13_gram81_checked : box12132_13_gram81.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram80_left = true :=
  Tree.checkToFrom_close_eq box12132_13_gram81_run (by decide +kernel)

private def box12132_13_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram80_right.bind (run row12132Orientation.signs 3 0x53a775315321))).map Grid.toRows)
private def box12132_13_gram82_run0 : Option (Grid 12) := box12132_13_gram82_run0Rows.map Grid.ofRows
private theorem box12132_13_gram82_run0_eq : (box12132_13_gram80_right.bind (run row12132Orientation.signs 3 0x53a775315321)) = box12132_13_gram82_run0 := by decide +kernel

private theorem box12132_13_gram82_run : box12132_13_gram80_right.bind (run row12132Orientation.signs 3 0x53a775315321) = box12132_13_gram82_run0 :=
  box12132_13_gram82_run0_eq

def box12132_13_gram82 : Tree 12 := .close 3 0x53a775315321
private theorem box12132_13_gram82_checked : box12132_13_gram82.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram80_right = true :=
  Tree.checkToFrom_close_eq box12132_13_gram82_run (by decide +kernel)

def box12132_13_gram80 : Tree 12 := .split 0 0x0 1 5 (160701294766096) box12132_13_gram81 box12132_13_gram82
private theorem box12132_13_gram80_checked : box12132_13_gram80.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram78_right = true :=
  Tree.checkToFrom_split_eq box12132_13_gram80_run box12132_13_gram80_left_eq box12132_13_gram80_right_eq box12132_13_gram81_checked box12132_13_gram82_checked

def box12132_13_gram78 : Tree 12 := .split 1 0x81a5 3 10 (-163640562402262) box12132_13_gram79 box12132_13_gram80
private theorem box12132_13_gram78_checked : box12132_13_gram78.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram77_left = true :=
  Tree.checkToFrom_split_eq box12132_13_gram78_run box12132_13_gram78_left_eq box12132_13_gram78_right_eq box12132_13_gram79_checked box12132_13_gram80_checked

private def box12132_13_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram77_right.bind (run row12132Orientation.signs 8 0xa1b991a4ba94a194b1a3b49393a191a4))).map Grid.toRows)
private def box12132_13_gram83_run0 : Option (Grid 12) := box12132_13_gram83_run0Rows.map Grid.ofRows
private theorem box12132_13_gram83_run0_eq : (box12132_13_gram77_right.bind (run row12132Orientation.signs 8 0xa1b991a4ba94a194b1a3b49393a191a4)) = box12132_13_gram83_run0 := by decide +kernel

private theorem box12132_13_gram83_run : box12132_13_gram77_right.bind (run row12132Orientation.signs 8 0xa1b991a4ba94a194b1a3b49393a191a4) = box12132_13_gram83_run0 :=
  box12132_13_gram83_run0_eq

def box12132_13_gram83 : Tree 12 := .close 8 0xa1b991a4ba94a194b1a3b49393a191a4
private theorem box12132_13_gram83_checked : box12132_13_gram83.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram77_right = true :=
  Tree.checkToFrom_close_eq box12132_13_gram83_run (by decide +kernel)

def box12132_13_gram77 : Tree 12 := .split 0 0x0 1 10 (80658422805933) box12132_13_gram78 box12132_13_gram83
private theorem box12132_13_gram77_checked : box12132_13_gram77.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram76_left = true :=
  Tree.checkToFrom_split_eq box12132_13_gram77_run box12132_13_gram77_left_eq box12132_13_gram77_right_eq box12132_13_gram78_checked box12132_13_gram83_checked

private theorem box12132_13_gram84_run : box12132_13_gram76_right.bind (run row12132Orientation.signs 0 0x0) = box12132_13_gram76_right :=
  run_from_zero row12132Orientation.signs 0 box12132_13_gram76_right

private def box12132_13_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram76_right 0 0 1 10 (91611540871397) false).map Grid.toRows)
private def box12132_13_gram84_left : Option (Grid 12) := box12132_13_gram84_leftRows.map Grid.ofRows
private theorem box12132_13_gram84_left_eq : splitChild? row12132Orientation.signs box12132_13_gram76_right 0 0 1 10 (91611540871397) false = box12132_13_gram84_left := by decide +kernel

private def box12132_13_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram76_right 0 0 1 10 (91611540871397) true).map Grid.toRows)
private def box12132_13_gram84_right : Option (Grid 12) := box12132_13_gram84_rightRows.map Grid.ofRows
private theorem box12132_13_gram84_right_eq : splitChild? row12132Orientation.signs box12132_13_gram76_right 0 0 1 10 (91611540871397) true = box12132_13_gram84_right := by decide +kernel

private theorem box12132_13_gram85_run : box12132_13_gram84_left.bind (run row12132Orientation.signs 0 0x0) = box12132_13_gram84_left :=
  run_from_zero row12132Orientation.signs 0 box12132_13_gram84_left

private def box12132_13_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram84_left 0 0 3 10 (-73001715535640) false).map Grid.toRows)
private def box12132_13_gram85_left : Option (Grid 12) := box12132_13_gram85_leftRows.map Grid.ofRows
private theorem box12132_13_gram85_left_eq : splitChild? row12132Orientation.signs box12132_13_gram84_left 0 0 3 10 (-73001715535640) false = box12132_13_gram85_left := by decide +kernel

private def box12132_13_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram84_left 0 0 3 10 (-73001715535640) true).map Grid.toRows)
private def box12132_13_gram85_right : Option (Grid 12) := box12132_13_gram85_rightRows.map Grid.ofRows
private theorem box12132_13_gram85_right_eq : splitChild? row12132Orientation.signs box12132_13_gram84_left 0 0 3 10 (-73001715535640) true = box12132_13_gram85_right := by decide +kernel

private theorem box12132_13_gram86_run : box12132_13_gram85_left.bind (run row12132Orientation.signs 0 0x0) = box12132_13_gram85_left :=
  run_from_zero row12132Orientation.signs 0 box12132_13_gram85_left

private def box12132_13_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram85_left 0 0 1 5 (160701294766096) false).map Grid.toRows)
private def box12132_13_gram86_left : Option (Grid 12) := box12132_13_gram86_leftRows.map Grid.ofRows
private theorem box12132_13_gram86_left_eq : splitChild? row12132Orientation.signs box12132_13_gram85_left 0 0 1 5 (160701294766096) false = box12132_13_gram86_left := by decide +kernel

private def box12132_13_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_13_gram85_left 0 0 1 5 (160701294766096) true).map Grid.toRows)
private def box12132_13_gram86_right : Option (Grid 12) := box12132_13_gram86_rightRows.map Grid.ofRows
private theorem box12132_13_gram86_right_eq : splitChild? row12132Orientation.signs box12132_13_gram85_left 0 0 1 5 (160701294766096) true = box12132_13_gram86_right := by decide +kernel

private def box12132_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram86_left.bind (run row12132Orientation.signs 32 0x97a19731932171a991a79753a1527591932153212130321093a791a475a392a3a15293a19751a32153212130321093a791a475a3a25397a2a1529251a32153212130321092a491a4a253a15242a1a25153212130321021a5a2514251))).map Grid.toRows)
private def box12132_13_gram87_run0 : Option (Grid 12) := box12132_13_gram87_run0Rows.map Grid.ofRows
private theorem box12132_13_gram87_run0_eq : (box12132_13_gram86_left.bind (run row12132Orientation.signs 32 0x97a19731932171a991a79753a1527591932153212130321093a791a475a392a3a15293a19751a32153212130321093a791a475a3a25397a2a1529251a32153212130321092a491a4a253a15242a1a25153212130321021a5a2514251)) = box12132_13_gram87_run0 := by decide +kernel

private def box12132_13_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram87_run0.bind (run row12132Orientation.signs 14 0x97a19731932171a991a79753a1527591932153212130321093a791a4))).map Grid.toRows)
private def box12132_13_gram87_run32 : Option (Grid 12) := box12132_13_gram87_run32Rows.map Grid.ofRows
private theorem box12132_13_gram87_run32_eq : (box12132_13_gram87_run0.bind (run row12132Orientation.signs 14 0x97a19731932171a991a79753a1527591932153212130321093a791a4)) = box12132_13_gram87_run32 := by decide +kernel

private theorem box12132_13_gram87_run : box12132_13_gram86_left.bind (run row12132Orientation.signs 46 0x97a19731932171a991a79753a1527591932153212130321093a791a475a392a3a15293a19751a32153212130321093a791a475a3a25397a2a1529251a32153212130321092a491a4a253a15242a1a25153212130321021a5a2514251) = box12132_13_gram87_run32 :=
  run_from_eq row12132Orientation.signs 32 14 0x97a19731932171a991a79753a1527591932153212130321093a791a475a392a3a15293a19751a32153212130321093a791a475a3a25397a2a1529251a32153212130321092a491a4a253a15242a1a25153212130321021a5a2514251 box12132_13_gram87_run0_eq (box12132_13_gram87_run32_eq)

def box12132_13_gram87 : Tree 12 := .close 46 0x97a19731932171a991a79753a1527591932153212130321093a791a475a392a3a15293a19751a32153212130321093a791a475a3a25397a2a1529251a32153212130321092a491a4a253a15242a1a25153212130321021a5a2514251
private theorem box12132_13_gram87_checked : box12132_13_gram87.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram86_left = true :=
  Tree.checkToFrom_close_eq box12132_13_gram87_run (by decide +kernel)

private def box12132_13_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram86_right.bind (run row12132Orientation.signs 2 0x31202153))).map Grid.toRows)
private def box12132_13_gram88_run0 : Option (Grid 12) := box12132_13_gram88_run0Rows.map Grid.ofRows
private theorem box12132_13_gram88_run0_eq : (box12132_13_gram86_right.bind (run row12132Orientation.signs 2 0x31202153)) = box12132_13_gram88_run0 := by decide +kernel

private theorem box12132_13_gram88_run : box12132_13_gram86_right.bind (run row12132Orientation.signs 2 0x31202153) = box12132_13_gram88_run0 :=
  box12132_13_gram88_run0_eq

def box12132_13_gram88 : Tree 12 := .close 2 0x31202153
private theorem box12132_13_gram88_checked : box12132_13_gram88.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram86_right = true :=
  Tree.checkToFrom_close_eq box12132_13_gram88_run (by decide +kernel)

def box12132_13_gram86 : Tree 12 := .split 0 0x0 1 5 (160701294766096) box12132_13_gram87 box12132_13_gram88
private theorem box12132_13_gram86_checked : box12132_13_gram86.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram85_left = true :=
  Tree.checkToFrom_split_eq box12132_13_gram86_run box12132_13_gram86_left_eq box12132_13_gram86_right_eq box12132_13_gram87_checked box12132_13_gram88_checked

private def box12132_13_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram85_right.bind (run row12132Orientation.signs 9 0xa532a231a32153212130321021a5a152a231))).map Grid.toRows)
private def box12132_13_gram89_run0 : Option (Grid 12) := box12132_13_gram89_run0Rows.map Grid.ofRows
private theorem box12132_13_gram89_run0_eq : (box12132_13_gram85_right.bind (run row12132Orientation.signs 9 0xa532a231a32153212130321021a5a152a231)) = box12132_13_gram89_run0 := by decide +kernel

private theorem box12132_13_gram89_run : box12132_13_gram85_right.bind (run row12132Orientation.signs 9 0xa532a231a32153212130321021a5a152a231) = box12132_13_gram89_run0 :=
  box12132_13_gram89_run0_eq

def box12132_13_gram89 : Tree 12 := .close 9 0xa532a231a32153212130321021a5a152a231
private theorem box12132_13_gram89_checked : box12132_13_gram89.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram85_right = true :=
  Tree.checkToFrom_close_eq box12132_13_gram89_run (by decide +kernel)

def box12132_13_gram85 : Tree 12 := .split 0 0x0 3 10 (-73001715535640) box12132_13_gram86 box12132_13_gram89
private theorem box12132_13_gram85_checked : box12132_13_gram85.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram84_left = true :=
  Tree.checkToFrom_split_eq box12132_13_gram85_run box12132_13_gram85_left_eq box12132_13_gram85_right_eq box12132_13_gram86_checked box12132_13_gram89_checked

private def box12132_13_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_13_gram84_right.bind (run row12132Orientation.signs 28 0x753275917291923153212130321093a792a521a591a4a19497a193a192a1a2512130321021a591a4a19451322130321021a591a4a19491a4))).map Grid.toRows)
private def box12132_13_gram90_run0 : Option (Grid 12) := box12132_13_gram90_run0Rows.map Grid.ofRows
private theorem box12132_13_gram90_run0_eq : (box12132_13_gram84_right.bind (run row12132Orientation.signs 28 0x753275917291923153212130321093a792a521a591a4a19497a193a192a1a2512130321021a591a4a19451322130321021a591a4a19491a4)) = box12132_13_gram90_run0 := by decide +kernel

private theorem box12132_13_gram90_run : box12132_13_gram84_right.bind (run row12132Orientation.signs 28 0x753275917291923153212130321093a792a521a591a4a19497a193a192a1a2512130321021a591a4a19451322130321021a591a4a19491a4) = box12132_13_gram90_run0 :=
  box12132_13_gram90_run0_eq

def box12132_13_gram90 : Tree 12 := .close 28 0x753275917291923153212130321093a792a521a591a4a19497a193a192a1a2512130321021a591a4a19451322130321021a591a4a19491a4
private theorem box12132_13_gram90_checked : box12132_13_gram90.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram84_right = true :=
  Tree.checkToFrom_close_eq box12132_13_gram90_run (by decide +kernel)

def box12132_13_gram84 : Tree 12 := .split 0 0x0 1 10 (91611540871397) box12132_13_gram85 box12132_13_gram90
private theorem box12132_13_gram84_checked : box12132_13_gram84.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram76_right = true :=
  Tree.checkToFrom_split_eq box12132_13_gram84_run box12132_13_gram84_left_eq box12132_13_gram84_right_eq box12132_13_gram85_checked box12132_13_gram90_checked

def box12132_13_gram76 : Tree 12 := .split 9 0x321051322130321021303210213032102153 3 10 (-118321138968951) box12132_13_gram77 box12132_13_gram84
private theorem box12132_13_gram76_checked : box12132_13_gram76.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram40_right = true :=
  Tree.checkToFrom_split_eq box12132_13_gram76_run box12132_13_gram76_left_eq box12132_13_gram76_right_eq box12132_13_gram77_checked box12132_13_gram84_checked

def box12132_13_gram40 : Tree 12 := .split 0 0x0 1 5 (115817556943303) box12132_13_gram41 box12132_13_gram76
private theorem box12132_13_gram40_checked : box12132_13_gram40.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box12132_13_gram40_run box12132_13_gram40_left_eq box12132_13_gram40_right_eq box12132_13_gram41_checked box12132_13_gram76_checked

def box12132_13_gram0 : Tree 12 := .split 12 0x21303210a1942130321091a4a19421303210a89551a42130 1 5 (22675128051033) box12132_13_gram1 box12132_13_gram40
private theorem box12132_13_gram0_checked : box12132_13_gram0.checkToFrom row12132Orientation.signs (fun _ => false) box12132_13_start = true :=
  Tree.checkToFrom_split_eq box12132_13_gram0_run box12132_13_gram0_left_eq box12132_13_gram0_right_eq box12132_13_gram1_checked box12132_13_gram40_checked

def box12132_13 : CoherenceTree 12 := .box box12132_13_gram0

theorem box12132_13_checked : box12132_13.withAngles row12132Pattern row12132Orientation.signs row12132Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12132Pattern) (s := row12132Orientation.signs) (cuts := row12132Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box12132_13_gram0)
    box12132_13_start_eq box12132_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
