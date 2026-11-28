module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12095Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12095Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12095 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12095_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12095Pattern row12095Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box12095_5_start : Option (Grid 12) := box12095_5_startRows.map Grid.ofRows
private theorem box12095_5_start_eq : (some (angleStart row12095Pattern row12095Cuts (205635062673177, 206004498580110))) = box12095_5_start := by decide +kernel

private def box12095_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_5_start.bind (run row12095Orientation.signs 6 0xb0737083b38787b3b387b083))).map Grid.toRows)
private def box12095_5_gram0_run0 : Option (Grid 12) := box12095_5_gram0_run0Rows.map Grid.ofRows
private theorem box12095_5_gram0_run0_eq : (box12095_5_start.bind (run row12095Orientation.signs 6 0xb0737083b38787b3b387b083)) = box12095_5_gram0_run0 := by decide +kernel

private theorem box12095_5_gram0_run : box12095_5_start.bind (run row12095Orientation.signs 6 0xb0737083b38787b3b387b083) = box12095_5_gram0_run0 :=
  box12095_5_gram0_run0_eq

private def box12095_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_5_gram0_run0 0 0 3 4 (112494026408898) false).map Grid.toRows)
private def box12095_5_gram0_left : Option (Grid 12) := box12095_5_gram0_leftRows.map Grid.ofRows
private theorem box12095_5_gram0_left_eq : splitChild? row12095Orientation.signs box12095_5_gram0_run0 0 0 3 4 (112494026408898) false = box12095_5_gram0_left := by decide +kernel

private def box12095_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_5_gram0_run0 0 0 3 4 (112494026408898) true).map Grid.toRows)
private def box12095_5_gram0_right : Option (Grid 12) := box12095_5_gram0_rightRows.map Grid.ofRows
private theorem box12095_5_gram0_right_eq : splitChild? row12095Orientation.signs box12095_5_gram0_run0 0 0 3 4 (112494026408898) true = box12095_5_gram0_right := by decide +kernel

private theorem box12095_5_gram1_run : box12095_5_gram0_left.bind (run row12095Orientation.signs 0 0x0) = box12095_5_gram0_left :=
  run_from_zero row12095Orientation.signs 0 box12095_5_gram0_left

private def box12095_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_5_gram0_left 0 0 4 11 (-116895269938491) false).map Grid.toRows)
private def box12095_5_gram1_left : Option (Grid 12) := box12095_5_gram1_leftRows.map Grid.ofRows
private theorem box12095_5_gram1_left_eq : splitChild? row12095Orientation.signs box12095_5_gram0_left 0 0 4 11 (-116895269938491) false = box12095_5_gram1_left := by decide +kernel

private def box12095_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_5_gram0_left 0 0 4 11 (-116895269938491) true).map Grid.toRows)
private def box12095_5_gram1_right : Option (Grid 12) := box12095_5_gram1_rightRows.map Grid.ofRows
private theorem box12095_5_gram1_right_eq : splitChild? row12095Orientation.signs box12095_5_gram0_left 0 0 4 11 (-116895269938491) true = box12095_5_gram1_right := by decide +kernel

private theorem box12095_5_gram2_run : box12095_5_gram1_left.bind (run row12095Orientation.signs 0 0x0) = box12095_5_gram1_left :=
  run_from_zero row12095Orientation.signs 0 box12095_5_gram1_left

private def box12095_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_5_gram1_left 0 0 3 11 (78129442494635) false).map Grid.toRows)
private def box12095_5_gram2_left : Option (Grid 12) := box12095_5_gram2_leftRows.map Grid.ofRows
private theorem box12095_5_gram2_left_eq : splitChild? row12095Orientation.signs box12095_5_gram1_left 0 0 3 11 (78129442494635) false = box12095_5_gram2_left := by decide +kernel

private def box12095_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_5_gram1_left 0 0 3 11 (78129442494635) true).map Grid.toRows)
private def box12095_5_gram2_right : Option (Grid 12) := box12095_5_gram2_rightRows.map Grid.ofRows
private theorem box12095_5_gram2_right_eq : splitChild? row12095Orientation.signs box12095_5_gram1_left 0 0 3 11 (78129442494635) true = box12095_5_gram2_right := by decide +kernel

private def box12095_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_5_gram2_left.bind (run row12095Orientation.signs 3 0x708387b3b073))).map Grid.toRows)
private def box12095_5_gram3_run0 : Option (Grid 12) := box12095_5_gram3_run0Rows.map Grid.ofRows
private theorem box12095_5_gram3_run0_eq : (box12095_5_gram2_left.bind (run row12095Orientation.signs 3 0x708387b3b073)) = box12095_5_gram3_run0 := by decide +kernel

private theorem box12095_5_gram3_run : box12095_5_gram2_left.bind (run row12095Orientation.signs 3 0x708387b3b073) = box12095_5_gram3_run0 :=
  box12095_5_gram3_run0_eq

private def box12095_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_5_gram3_run0 0 0 3 4 (65738790323292) false).map Grid.toRows)
private def box12095_5_gram3_left : Option (Grid 12) := box12095_5_gram3_leftRows.map Grid.ofRows
private theorem box12095_5_gram3_left_eq : splitChild? row12095Orientation.signs box12095_5_gram3_run0 0 0 3 4 (65738790323292) false = box12095_5_gram3_left := by decide +kernel

private def box12095_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_5_gram3_run0 0 0 3 4 (65738790323292) true).map Grid.toRows)
private def box12095_5_gram3_right : Option (Grid 12) := box12095_5_gram3_rightRows.map Grid.ofRows
private theorem box12095_5_gram3_right_eq : splitChild? row12095Orientation.signs box12095_5_gram3_run0 0 0 3 4 (65738790323292) true = box12095_5_gram3_right := by decide +kernel

private def box12095_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_5_gram3_left.bind (run row12095Orientation.signs 3 0x639493644031))).map Grid.toRows)
private def box12095_5_gram4_run0 : Option (Grid 12) := box12095_5_gram4_run0Rows.map Grid.ofRows
private theorem box12095_5_gram4_run0_eq : (box12095_5_gram3_left.bind (run row12095Orientation.signs 3 0x639493644031)) = box12095_5_gram4_run0 := by decide +kernel

private theorem box12095_5_gram4_run : box12095_5_gram3_left.bind (run row12095Orientation.signs 3 0x639493644031) = box12095_5_gram4_run0 :=
  box12095_5_gram4_run0_eq

private def box12095_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_5_gram4_run0 0 0 4 11 (-161449884259301) false).map Grid.toRows)
private def box12095_5_gram4_left : Option (Grid 12) := box12095_5_gram4_leftRows.map Grid.ofRows
private theorem box12095_5_gram4_left_eq : splitChild? row12095Orientation.signs box12095_5_gram4_run0 0 0 4 11 (-161449884259301) false = box12095_5_gram4_left := by decide +kernel

private def box12095_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_5_gram4_run0 0 0 4 11 (-161449884259301) true).map Grid.toRows)
private def box12095_5_gram4_right : Option (Grid 12) := box12095_5_gram4_rightRows.map Grid.ofRows
private theorem box12095_5_gram4_right_eq : splitChild? row12095Orientation.signs box12095_5_gram4_run0 0 0 4 11 (-161449884259301) true = box12095_5_gram4_right := by decide +kernel

private theorem box12095_5_gram5_run : box12095_5_gram4_left.bind (run row12095Orientation.signs 0 0x0) = box12095_5_gram4_left :=
  run_from_zero row12095Orientation.signs 0 box12095_5_gram4_left

private def box12095_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_5_gram4_left 0 0 3 11 (48556498366160) false).map Grid.toRows)
private def box12095_5_gram5_left : Option (Grid 12) := box12095_5_gram5_leftRows.map Grid.ofRows
private theorem box12095_5_gram5_left_eq : splitChild? row12095Orientation.signs box12095_5_gram4_left 0 0 3 11 (48556498366160) false = box12095_5_gram5_left := by decide +kernel

private def box12095_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_5_gram4_left 0 0 3 11 (48556498366160) true).map Grid.toRows)
private def box12095_5_gram5_right : Option (Grid 12) := box12095_5_gram5_rightRows.map Grid.ofRows
private theorem box12095_5_gram5_right_eq : splitChild? row12095Orientation.signs box12095_5_gram4_left 0 0 3 11 (48556498366160) true = box12095_5_gram5_right := by decide +kernel

private def box12095_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_5_gram5_left.bind (run row12095Orientation.signs 14 0x8076869484b3b84387b18431b18081b3b194b1838173914393b4b073))).map Grid.toRows)
private def box12095_5_gram6_run0 : Option (Grid 12) := box12095_5_gram6_run0Rows.map Grid.ofRows
private theorem box12095_5_gram6_run0_eq : (box12095_5_gram5_left.bind (run row12095Orientation.signs 14 0x8076869484b3b84387b18431b18081b3b194b1838173914393b4b073)) = box12095_5_gram6_run0 := by decide +kernel

private theorem box12095_5_gram6_run : box12095_5_gram5_left.bind (run row12095Orientation.signs 14 0x8076869484b3b84387b18431b18081b3b194b1838173914393b4b073) = box12095_5_gram6_run0 :=
  box12095_5_gram6_run0_eq

def box12095_5_gram6 : Tree 12 := .close 14 0x8076869484b3b84387b18431b18081b3b194b1838173914393b4b073
private theorem box12095_5_gram6_checked : box12095_5_gram6.checkToFrom row12095Orientation.signs (fun _ => false) box12095_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box12095_5_gram6_run (by decide +kernel)

private def box12095_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_5_gram5_right.bind (run row12095Orientation.signs 5 0x84b0b073708387b3b083))).map Grid.toRows)
private def box12095_5_gram7_run0 : Option (Grid 12) := box12095_5_gram7_run0Rows.map Grid.ofRows
private theorem box12095_5_gram7_run0_eq : (box12095_5_gram5_right.bind (run row12095Orientation.signs 5 0x84b0b073708387b3b083)) = box12095_5_gram7_run0 := by decide +kernel

private theorem box12095_5_gram7_run : box12095_5_gram5_right.bind (run row12095Orientation.signs 5 0x84b0b073708387b3b083) = box12095_5_gram7_run0 :=
  box12095_5_gram7_run0_eq

private def box12095_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_5_gram7_run0 0 0 3 4 (42361172280489) false).map Grid.toRows)
private def box12095_5_gram7_left : Option (Grid 12) := box12095_5_gram7_leftRows.map Grid.ofRows
private theorem box12095_5_gram7_left_eq : splitChild? row12095Orientation.signs box12095_5_gram7_run0 0 0 3 4 (42361172280489) false = box12095_5_gram7_left := by decide +kernel

private def box12095_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_5_gram7_run0 0 0 3 4 (42361172280489) true).map Grid.toRows)
private def box12095_5_gram7_right : Option (Grid 12) := box12095_5_gram7_rightRows.map Grid.ofRows
private theorem box12095_5_gram7_right_eq : splitChild? row12095Orientation.signs box12095_5_gram7_run0 0 0 3 4 (42361172280489) true = box12095_5_gram7_right := by decide +kernel

private def box12095_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_5_gram7_left.bind (run row12095Orientation.signs 3 0x439893b484b3))).map Grid.toRows)
private def box12095_5_gram8_run0 : Option (Grid 12) := box12095_5_gram8_run0Rows.map Grid.ofRows
private theorem box12095_5_gram8_run0_eq : (box12095_5_gram7_left.bind (run row12095Orientation.signs 3 0x439893b484b3)) = box12095_5_gram8_run0 := by decide +kernel

private theorem box12095_5_gram8_run : box12095_5_gram7_left.bind (run row12095Orientation.signs 3 0x439893b484b3) = box12095_5_gram8_run0 :=
  box12095_5_gram8_run0_eq

def box12095_5_gram8 : Tree 12 := .close 3 0x439893b484b3
private theorem box12095_5_gram8_checked : box12095_5_gram8.checkToFrom row12095Orientation.signs (fun _ => false) box12095_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box12095_5_gram8_run (by decide +kernel)

private def box12095_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_5_gram7_right.bind (run row12095Orientation.signs 5 0xb09490b3b04390414031))).map Grid.toRows)
private def box12095_5_gram9_run0 : Option (Grid 12) := box12095_5_gram9_run0Rows.map Grid.ofRows
private theorem box12095_5_gram9_run0_eq : (box12095_5_gram7_right.bind (run row12095Orientation.signs 5 0xb09490b3b04390414031)) = box12095_5_gram9_run0 := by decide +kernel

private theorem box12095_5_gram9_run : box12095_5_gram7_right.bind (run row12095Orientation.signs 5 0xb09490b3b04390414031) = box12095_5_gram9_run0 :=
  box12095_5_gram9_run0_eq

def box12095_5_gram9 : Tree 12 := .close 5 0xb09490b3b04390414031
private theorem box12095_5_gram9_checked : box12095_5_gram9.checkToFrom row12095Orientation.signs (fun _ => false) box12095_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box12095_5_gram9_run (by decide +kernel)

def box12095_5_gram7 : Tree 12 := .split 5 0x84b0b073708387b3b083 3 4 (42361172280489) box12095_5_gram8 box12095_5_gram9
private theorem box12095_5_gram7_checked : box12095_5_gram7.checkToFrom row12095Orientation.signs (fun _ => false) box12095_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box12095_5_gram7_run box12095_5_gram7_left_eq box12095_5_gram7_right_eq box12095_5_gram8_checked box12095_5_gram9_checked

def box12095_5_gram5 : Tree 12 := .split 0 0x0 3 11 (48556498366160) box12095_5_gram6 box12095_5_gram7
private theorem box12095_5_gram5_checked : box12095_5_gram5.checkToFrom row12095Orientation.signs (fun _ => false) box12095_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box12095_5_gram5_run box12095_5_gram5_left_eq box12095_5_gram5_right_eq box12095_5_gram6_checked box12095_5_gram7_checked

private def box12095_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_5_gram4_right.bind (run row12095Orientation.signs 5 0xb394936464b963b4b643))).map Grid.toRows)
private def box12095_5_gram10_run0 : Option (Grid 12) := box12095_5_gram10_run0Rows.map Grid.ofRows
private theorem box12095_5_gram10_run0_eq : (box12095_5_gram4_right.bind (run row12095Orientation.signs 5 0xb394936464b963b4b643)) = box12095_5_gram10_run0 := by decide +kernel

private theorem box12095_5_gram10_run : box12095_5_gram4_right.bind (run row12095Orientation.signs 5 0xb394936464b963b4b643) = box12095_5_gram10_run0 :=
  box12095_5_gram10_run0_eq

def box12095_5_gram10 : Tree 12 := .close 5 0xb394936464b963b4b643
private theorem box12095_5_gram10_checked : box12095_5_gram10.checkToFrom row12095Orientation.signs (fun _ => false) box12095_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box12095_5_gram10_run (by decide +kernel)

def box12095_5_gram4 : Tree 12 := .split 3 0x639493644031 4 11 (-161449884259301) box12095_5_gram5 box12095_5_gram10
private theorem box12095_5_gram4_checked : box12095_5_gram4.checkToFrom row12095Orientation.signs (fun _ => false) box12095_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box12095_5_gram4_run box12095_5_gram4_left_eq box12095_5_gram4_right_eq box12095_5_gram5_checked box12095_5_gram10_checked

private def box12095_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_5_gram3_right.bind (run row12095Orientation.signs 1 0x4031))).map Grid.toRows)
private def box12095_5_gram11_run0 : Option (Grid 12) := box12095_5_gram11_run0Rows.map Grid.ofRows
private theorem box12095_5_gram11_run0_eq : (box12095_5_gram3_right.bind (run row12095Orientation.signs 1 0x4031)) = box12095_5_gram11_run0 := by decide +kernel

private theorem box12095_5_gram11_run : box12095_5_gram3_right.bind (run row12095Orientation.signs 1 0x4031) = box12095_5_gram11_run0 :=
  box12095_5_gram11_run0_eq

private def box12095_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_5_gram11_run0 0 0 4 11 (-161449884259301) false).map Grid.toRows)
private def box12095_5_gram11_left : Option (Grid 12) := box12095_5_gram11_leftRows.map Grid.ofRows
private theorem box12095_5_gram11_left_eq : splitChild? row12095Orientation.signs box12095_5_gram11_run0 0 0 4 11 (-161449884259301) false = box12095_5_gram11_left := by decide +kernel

private def box12095_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_5_gram11_run0 0 0 4 11 (-161449884259301) true).map Grid.toRows)
private def box12095_5_gram11_right : Option (Grid 12) := box12095_5_gram11_rightRows.map Grid.ofRows
private theorem box12095_5_gram11_right_eq : splitChild? row12095Orientation.signs box12095_5_gram11_run0 0 0 4 11 (-161449884259301) true = box12095_5_gram11_right := by decide +kernel

private theorem box12095_5_gram12_run : box12095_5_gram11_left.bind (run row12095Orientation.signs 0 0x0) = box12095_5_gram11_left :=
  run_from_zero row12095Orientation.signs 0 box12095_5_gram11_left

private def box12095_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_5_gram11_left 0 0 3 11 (48556498366160) false).map Grid.toRows)
private def box12095_5_gram12_left : Option (Grid 12) := box12095_5_gram12_leftRows.map Grid.ofRows
private theorem box12095_5_gram12_left_eq : splitChild? row12095Orientation.signs box12095_5_gram11_left 0 0 3 11 (48556498366160) false = box12095_5_gram12_left := by decide +kernel

private def box12095_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_5_gram11_left 0 0 3 11 (48556498366160) true).map Grid.toRows)
private def box12095_5_gram12_right : Option (Grid 12) := box12095_5_gram12_rightRows.map Grid.ofRows
private theorem box12095_5_gram12_right_eq : splitChild? row12095Orientation.signs box12095_5_gram11_left 0 0 3 11 (48556498366160) true = box12095_5_gram12_right := by decide +kernel

private def box12095_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_5_gram12_left.bind (run row12095Orientation.signs 2 0x84b0b073))).map Grid.toRows)
private def box12095_5_gram13_run0 : Option (Grid 12) := box12095_5_gram13_run0Rows.map Grid.ofRows
private theorem box12095_5_gram13_run0_eq : (box12095_5_gram12_left.bind (run row12095Orientation.signs 2 0x84b0b073)) = box12095_5_gram13_run0 := by decide +kernel

private theorem box12095_5_gram13_run : box12095_5_gram12_left.bind (run row12095Orientation.signs 2 0x84b0b073) = box12095_5_gram13_run0 :=
  box12095_5_gram13_run0_eq

private def box12095_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_5_gram13_run0 0 0 3 4 (89116408366095) false).map Grid.toRows)
private def box12095_5_gram13_left : Option (Grid 12) := box12095_5_gram13_leftRows.map Grid.ofRows
private theorem box12095_5_gram13_left_eq : splitChild? row12095Orientation.signs box12095_5_gram13_run0 0 0 3 4 (89116408366095) false = box12095_5_gram13_left := by decide +kernel

private def box12095_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_5_gram13_run0 0 0 3 4 (89116408366095) true).map Grid.toRows)
private def box12095_5_gram13_right : Option (Grid 12) := box12095_5_gram13_rightRows.map Grid.ofRows
private theorem box12095_5_gram13_right_eq : splitChild? row12095Orientation.signs box12095_5_gram13_run0 0 0 3 4 (89116408366095) true = box12095_5_gram13_right := by decide +kernel

private def box12095_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_5_gram13_left.bind (run row12095Orientation.signs 3 0x439893b484b3))).map Grid.toRows)
private def box12095_5_gram14_run0 : Option (Grid 12) := box12095_5_gram14_run0Rows.map Grid.ofRows
private theorem box12095_5_gram14_run0_eq : (box12095_5_gram13_left.bind (run row12095Orientation.signs 3 0x439893b484b3)) = box12095_5_gram14_run0 := by decide +kernel

private theorem box12095_5_gram14_run : box12095_5_gram13_left.bind (run row12095Orientation.signs 3 0x439893b484b3) = box12095_5_gram14_run0 :=
  box12095_5_gram14_run0_eq

def box12095_5_gram14 : Tree 12 := .close 3 0x439893b484b3
private theorem box12095_5_gram14_checked : box12095_5_gram14.checkToFrom row12095Orientation.signs (fun _ => false) box12095_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box12095_5_gram14_run (by decide +kernel)

private def box12095_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_5_gram13_right.bind (run row12095Orientation.signs 8 0x809484b390b3b043431093b490414031))).map Grid.toRows)
private def box12095_5_gram15_run0 : Option (Grid 12) := box12095_5_gram15_run0Rows.map Grid.ofRows
private theorem box12095_5_gram15_run0_eq : (box12095_5_gram13_right.bind (run row12095Orientation.signs 8 0x809484b390b3b043431093b490414031)) = box12095_5_gram15_run0 := by decide +kernel

private theorem box12095_5_gram15_run : box12095_5_gram13_right.bind (run row12095Orientation.signs 8 0x809484b390b3b043431093b490414031) = box12095_5_gram15_run0 :=
  box12095_5_gram15_run0_eq

def box12095_5_gram15 : Tree 12 := .close 8 0x809484b390b3b043431093b490414031
private theorem box12095_5_gram15_checked : box12095_5_gram15.checkToFrom row12095Orientation.signs (fun _ => false) box12095_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box12095_5_gram15_run (by decide +kernel)

def box12095_5_gram13 : Tree 12 := .split 2 0x84b0b073 3 4 (89116408366095) box12095_5_gram14 box12095_5_gram15
private theorem box12095_5_gram13_checked : box12095_5_gram13.checkToFrom row12095Orientation.signs (fun _ => false) box12095_5_gram12_left = true :=
  Tree.checkToFrom_split_eq box12095_5_gram13_run box12095_5_gram13_left_eq box12095_5_gram13_right_eq box12095_5_gram14_checked box12095_5_gram15_checked

private def box12095_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_5_gram12_right.bind (run row12095Orientation.signs 32 0xb094b05490b35062605293b0654054bab5a890b450b4b05460545043a840b54054ba53b8b5a8a054a840b54054baa0545043b54054ba53b8b5a884b0a840b5409084a054b07390415480918470838173504384b053b887b3b083b073))).map Grid.toRows)
private def box12095_5_gram16_run0 : Option (Grid 12) := box12095_5_gram16_run0Rows.map Grid.ofRows
private theorem box12095_5_gram16_run0_eq : (box12095_5_gram12_right.bind (run row12095Orientation.signs 32 0xb094b05490b35062605293b0654054bab5a890b450b4b05460545043a840b54054ba53b8b5a8a054a840b54054baa0545043b54054ba53b8b5a884b0a840b5409084a054b07390415480918470838173504384b053b887b3b083b073)) = box12095_5_gram16_run0 := by decide +kernel

private def box12095_5_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_5_gram16_run0.bind (run row12095Orientation.signs 14 0xb094b05490b35062605293b0654054bab5a890b450b4b05460545043))).map Grid.toRows)
private def box12095_5_gram16_run32 : Option (Grid 12) := box12095_5_gram16_run32Rows.map Grid.ofRows
private theorem box12095_5_gram16_run32_eq : (box12095_5_gram16_run0.bind (run row12095Orientation.signs 14 0xb094b05490b35062605293b0654054bab5a890b450b4b05460545043)) = box12095_5_gram16_run32 := by decide +kernel

private theorem box12095_5_gram16_run : box12095_5_gram12_right.bind (run row12095Orientation.signs 46 0xb094b05490b35062605293b0654054bab5a890b450b4b05460545043a840b54054ba53b8b5a8a054a840b54054baa0545043b54054ba53b8b5a884b0a840b5409084a054b07390415480918470838173504384b053b887b3b083b073) = box12095_5_gram16_run32 :=
  run_from_eq row12095Orientation.signs 32 14 0xb094b05490b35062605293b0654054bab5a890b450b4b05460545043a840b54054ba53b8b5a8a054a840b54054baa0545043b54054ba53b8b5a884b0a840b5409084a054b07390415480918470838173504384b053b887b3b083b073 box12095_5_gram16_run0_eq (box12095_5_gram16_run32_eq)

def box12095_5_gram16 : Tree 12 := .close 46 0xb094b05490b35062605293b0654054bab5a890b450b4b05460545043a840b54054ba53b8b5a8a054a840b54054baa0545043b54054ba53b8b5a884b0a840b5409084a054b07390415480918470838173504384b053b887b3b083b073
private theorem box12095_5_gram16_checked : box12095_5_gram16.checkToFrom row12095Orientation.signs (fun _ => false) box12095_5_gram12_right = true :=
  Tree.checkToFrom_close_eq box12095_5_gram16_run (by decide +kernel)

def box12095_5_gram12 : Tree 12 := .split 0 0x0 3 11 (48556498366160) box12095_5_gram13 box12095_5_gram16
private theorem box12095_5_gram12_checked : box12095_5_gram12.checkToFrom row12095Orientation.signs (fun _ => false) box12095_5_gram11_left = true :=
  Tree.checkToFrom_split_eq box12095_5_gram12_run box12095_5_gram12_left_eq box12095_5_gram12_right_eq box12095_5_gram13_checked box12095_5_gram16_checked

private def box12095_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_5_gram11_right.bind (run row12095Orientation.signs 10 0xb843b480b84084ba439893b4a89484b384b0b840))).map Grid.toRows)
private def box12095_5_gram17_run0 : Option (Grid 12) := box12095_5_gram17_run0Rows.map Grid.ofRows
private theorem box12095_5_gram17_run0_eq : (box12095_5_gram11_right.bind (run row12095Orientation.signs 10 0xb843b480b84084ba439893b4a89484b384b0b840)) = box12095_5_gram17_run0 := by decide +kernel

private theorem box12095_5_gram17_run : box12095_5_gram11_right.bind (run row12095Orientation.signs 10 0xb843b480b84084ba439893b4a89484b384b0b840) = box12095_5_gram17_run0 :=
  box12095_5_gram17_run0_eq

def box12095_5_gram17 : Tree 12 := .close 10 0xb843b480b84084ba439893b4a89484b384b0b840
private theorem box12095_5_gram17_checked : box12095_5_gram17.checkToFrom row12095Orientation.signs (fun _ => false) box12095_5_gram11_right = true :=
  Tree.checkToFrom_close_eq box12095_5_gram17_run (by decide +kernel)

def box12095_5_gram11 : Tree 12 := .split 1 0x4031 4 11 (-161449884259301) box12095_5_gram12 box12095_5_gram17
private theorem box12095_5_gram11_checked : box12095_5_gram11.checkToFrom row12095Orientation.signs (fun _ => false) box12095_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box12095_5_gram11_run box12095_5_gram11_left_eq box12095_5_gram11_right_eq box12095_5_gram12_checked box12095_5_gram17_checked

def box12095_5_gram3 : Tree 12 := .split 3 0x708387b3b073 3 4 (65738790323292) box12095_5_gram4 box12095_5_gram11
private theorem box12095_5_gram3_checked : box12095_5_gram3.checkToFrom row12095Orientation.signs (fun _ => false) box12095_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box12095_5_gram3_run box12095_5_gram3_left_eq box12095_5_gram3_right_eq box12095_5_gram4_checked box12095_5_gram11_checked

private def box12095_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_5_gram2_right.bind (run row12095Orientation.signs 8 0xb073708363b7b38787b3b693b083b873))).map Grid.toRows)
private def box12095_5_gram18_run0 : Option (Grid 12) := box12095_5_gram18_run0Rows.map Grid.ofRows
private theorem box12095_5_gram18_run0_eq : (box12095_5_gram2_right.bind (run row12095Orientation.signs 8 0xb073708363b7b38787b3b693b083b873)) = box12095_5_gram18_run0 := by decide +kernel

private theorem box12095_5_gram18_run : box12095_5_gram2_right.bind (run row12095Orientation.signs 8 0xb073708363b7b38787b3b693b083b873) = box12095_5_gram18_run0 :=
  box12095_5_gram18_run0_eq

private def box12095_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_5_gram18_run0 0 0 3 4 (65738790323292) false).map Grid.toRows)
private def box12095_5_gram18_left : Option (Grid 12) := box12095_5_gram18_leftRows.map Grid.ofRows
private theorem box12095_5_gram18_left_eq : splitChild? row12095Orientation.signs box12095_5_gram18_run0 0 0 3 4 (65738790323292) false = box12095_5_gram18_left := by decide +kernel

private def box12095_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_5_gram18_run0 0 0 3 4 (65738790323292) true).map Grid.toRows)
private def box12095_5_gram18_right : Option (Grid 12) := box12095_5_gram18_rightRows.map Grid.ofRows
private theorem box12095_5_gram18_right_eq : splitChild? row12095Orientation.signs box12095_5_gram18_run0 0 0 3 4 (65738790323292) true = box12095_5_gram18_right := by decide +kernel

private def box12095_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_5_gram18_left.bind (run row12095Orientation.signs 1 0x4031))).map Grid.toRows)
private def box12095_5_gram19_run0 : Option (Grid 12) := box12095_5_gram19_run0Rows.map Grid.ofRows
private theorem box12095_5_gram19_run0_eq : (box12095_5_gram18_left.bind (run row12095Orientation.signs 1 0x4031)) = box12095_5_gram19_run0 := by decide +kernel

private theorem box12095_5_gram19_run : box12095_5_gram18_left.bind (run row12095Orientation.signs 1 0x4031) = box12095_5_gram19_run0 :=
  box12095_5_gram19_run0_eq

private def box12095_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_5_gram19_run0 0 0 4 11 (-161449884259301) false).map Grid.toRows)
private def box12095_5_gram19_left : Option (Grid 12) := box12095_5_gram19_leftRows.map Grid.ofRows
private theorem box12095_5_gram19_left_eq : splitChild? row12095Orientation.signs box12095_5_gram19_run0 0 0 4 11 (-161449884259301) false = box12095_5_gram19_left := by decide +kernel

private def box12095_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_5_gram19_run0 0 0 4 11 (-161449884259301) true).map Grid.toRows)
private def box12095_5_gram19_right : Option (Grid 12) := box12095_5_gram19_rightRows.map Grid.ofRows
private theorem box12095_5_gram19_right_eq : splitChild? row12095Orientation.signs box12095_5_gram19_run0 0 0 4 11 (-161449884259301) true = box12095_5_gram19_right := by decide +kernel

private theorem box12095_5_gram20_run : box12095_5_gram19_left.bind (run row12095Orientation.signs 0 0x0) = box12095_5_gram19_left :=
  run_from_zero row12095Orientation.signs 0 box12095_5_gram19_left

private def box12095_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_5_gram19_left 0 0 3 11 (106081522826949) false).map Grid.toRows)
private def box12095_5_gram20_left : Option (Grid 12) := box12095_5_gram20_leftRows.map Grid.ofRows
private theorem box12095_5_gram20_left_eq : splitChild? row12095Orientation.signs box12095_5_gram19_left 0 0 3 11 (106081522826949) false = box12095_5_gram20_left := by decide +kernel

private def box12095_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_5_gram19_left 0 0 3 11 (106081522826949) true).map Grid.toRows)
private def box12095_5_gram20_right : Option (Grid 12) := box12095_5_gram20_rightRows.map Grid.ofRows
private theorem box12095_5_gram20_right_eq : splitChild? row12095Orientation.signs box12095_5_gram19_left 0 0 3 11 (106081522826949) true = box12095_5_gram20_right := by decide +kernel

private def box12095_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_5_gram20_left.bind (run row12095Orientation.signs 1 0xb073))).map Grid.toRows)
private def box12095_5_gram21_run0 : Option (Grid 12) := box12095_5_gram21_run0Rows.map Grid.ofRows
private theorem box12095_5_gram21_run0_eq : (box12095_5_gram20_left.bind (run row12095Orientation.signs 1 0xb073)) = box12095_5_gram21_run0 := by decide +kernel

private theorem box12095_5_gram21_run : box12095_5_gram20_left.bind (run row12095Orientation.signs 1 0xb073) = box12095_5_gram21_run0 :=
  box12095_5_gram21_run0_eq

private def box12095_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_5_gram21_run0 0 0 3 4 (42361172280489) false).map Grid.toRows)
private def box12095_5_gram21_left : Option (Grid 12) := box12095_5_gram21_leftRows.map Grid.ofRows
private theorem box12095_5_gram21_left_eq : splitChild? row12095Orientation.signs box12095_5_gram21_run0 0 0 3 4 (42361172280489) false = box12095_5_gram21_left := by decide +kernel

private def box12095_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_5_gram21_run0 0 0 3 4 (42361172280489) true).map Grid.toRows)
private def box12095_5_gram21_right : Option (Grid 12) := box12095_5_gram21_rightRows.map Grid.ofRows
private theorem box12095_5_gram21_right_eq : splitChild? row12095Orientation.signs box12095_5_gram21_run0 0 0 3 4 (42361172280489) true = box12095_5_gram21_right := by decide +kernel

private def box12095_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_5_gram21_left.bind (run row12095Orientation.signs 4 0xb08440b3b0438431))).map Grid.toRows)
private def box12095_5_gram22_run0 : Option (Grid 12) := box12095_5_gram22_run0Rows.map Grid.ofRows
private theorem box12095_5_gram22_run0_eq : (box12095_5_gram21_left.bind (run row12095Orientation.signs 4 0xb08440b3b0438431)) = box12095_5_gram22_run0 := by decide +kernel

private theorem box12095_5_gram22_run : box12095_5_gram21_left.bind (run row12095Orientation.signs 4 0xb08440b3b0438431) = box12095_5_gram22_run0 :=
  box12095_5_gram22_run0_eq

def box12095_5_gram22 : Tree 12 := .close 4 0xb08440b3b0438431
private theorem box12095_5_gram22_checked : box12095_5_gram22.checkToFrom row12095Orientation.signs (fun _ => false) box12095_5_gram21_left = true :=
  Tree.checkToFrom_close_eq box12095_5_gram22_run (by decide +kernel)

private def box12095_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_5_gram21_right.bind (run row12095Orientation.signs 6 0xb094906490b3b04360434031))).map Grid.toRows)
private def box12095_5_gram23_run0 : Option (Grid 12) := box12095_5_gram23_run0Rows.map Grid.ofRows
private theorem box12095_5_gram23_run0_eq : (box12095_5_gram21_right.bind (run row12095Orientation.signs 6 0xb094906490b3b04360434031)) = box12095_5_gram23_run0 := by decide +kernel

private theorem box12095_5_gram23_run : box12095_5_gram21_right.bind (run row12095Orientation.signs 6 0xb094906490b3b04360434031) = box12095_5_gram23_run0 :=
  box12095_5_gram23_run0_eq

def box12095_5_gram23 : Tree 12 := .close 6 0xb094906490b3b04360434031
private theorem box12095_5_gram23_checked : box12095_5_gram23.checkToFrom row12095Orientation.signs (fun _ => false) box12095_5_gram21_right = true :=
  Tree.checkToFrom_close_eq box12095_5_gram23_run (by decide +kernel)

def box12095_5_gram21 : Tree 12 := .split 1 0xb073 3 4 (42361172280489) box12095_5_gram22 box12095_5_gram23
private theorem box12095_5_gram21_checked : box12095_5_gram21.checkToFrom row12095Orientation.signs (fun _ => false) box12095_5_gram20_left = true :=
  Tree.checkToFrom_split_eq box12095_5_gram21_run box12095_5_gram21_left_eq box12095_5_gram21_right_eq box12095_5_gram22_checked box12095_5_gram23_checked

private def box12095_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_5_gram20_right.bind (run row12095Orientation.signs 8 0x40b990b8b08787b380b3b083b873b073))).map Grid.toRows)
private def box12095_5_gram24_run0 : Option (Grid 12) := box12095_5_gram24_run0Rows.map Grid.ofRows
private theorem box12095_5_gram24_run0_eq : (box12095_5_gram20_right.bind (run row12095Orientation.signs 8 0x40b990b8b08787b380b3b083b873b073)) = box12095_5_gram24_run0 := by decide +kernel

private theorem box12095_5_gram24_run : box12095_5_gram20_right.bind (run row12095Orientation.signs 8 0x40b990b8b08787b380b3b083b873b073) = box12095_5_gram24_run0 :=
  box12095_5_gram24_run0_eq

def box12095_5_gram24 : Tree 12 := .close 8 0x40b990b8b08787b380b3b083b873b073
private theorem box12095_5_gram24_checked : box12095_5_gram24.checkToFrom row12095Orientation.signs (fun _ => false) box12095_5_gram20_right = true :=
  Tree.checkToFrom_close_eq box12095_5_gram24_run (by decide +kernel)

def box12095_5_gram20 : Tree 12 := .split 0 0x0 3 11 (106081522826949) box12095_5_gram21 box12095_5_gram24
private theorem box12095_5_gram20_checked : box12095_5_gram20.checkToFrom row12095Orientation.signs (fun _ => false) box12095_5_gram19_left = true :=
  Tree.checkToFrom_split_eq box12095_5_gram20_run box12095_5_gram20_left_eq box12095_5_gram20_right_eq box12095_5_gram21_checked box12095_5_gram24_checked

private def box12095_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_5_gram19_right.bind (run row12095Orientation.signs 6 0x8430431040b880b4408384b0))).map Grid.toRows)
private def box12095_5_gram25_run0 : Option (Grid 12) := box12095_5_gram25_run0Rows.map Grid.ofRows
private theorem box12095_5_gram25_run0_eq : (box12095_5_gram19_right.bind (run row12095Orientation.signs 6 0x8430431040b880b4408384b0)) = box12095_5_gram25_run0 := by decide +kernel

private theorem box12095_5_gram25_run : box12095_5_gram19_right.bind (run row12095Orientation.signs 6 0x8430431040b880b4408384b0) = box12095_5_gram25_run0 :=
  box12095_5_gram25_run0_eq

def box12095_5_gram25 : Tree 12 := .close 6 0x8430431040b880b4408384b0
private theorem box12095_5_gram25_checked : box12095_5_gram25.checkToFrom row12095Orientation.signs (fun _ => false) box12095_5_gram19_right = true :=
  Tree.checkToFrom_close_eq box12095_5_gram25_run (by decide +kernel)

def box12095_5_gram19 : Tree 12 := .split 1 0x4031 4 11 (-161449884259301) box12095_5_gram20 box12095_5_gram25
private theorem box12095_5_gram19_checked : box12095_5_gram19.checkToFrom row12095Orientation.signs (fun _ => false) box12095_5_gram18_left = true :=
  Tree.checkToFrom_split_eq box12095_5_gram19_run box12095_5_gram19_left_eq box12095_5_gram19_right_eq box12095_5_gram20_checked box12095_5_gram25_checked

private def box12095_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_5_gram18_right.bind (run row12095Orientation.signs 6 0x406360323260634060434031))).map Grid.toRows)
private def box12095_5_gram26_run0 : Option (Grid 12) := box12095_5_gram26_run0Rows.map Grid.ofRows
private theorem box12095_5_gram26_run0_eq : (box12095_5_gram18_right.bind (run row12095Orientation.signs 6 0x406360323260634060434031)) = box12095_5_gram26_run0 := by decide +kernel

private theorem box12095_5_gram26_run : box12095_5_gram18_right.bind (run row12095Orientation.signs 6 0x406360323260634060434031) = box12095_5_gram26_run0 :=
  box12095_5_gram26_run0_eq

def box12095_5_gram26 : Tree 12 := .close 6 0x406360323260634060434031
private theorem box12095_5_gram26_checked : box12095_5_gram26.checkToFrom row12095Orientation.signs (fun _ => false) box12095_5_gram18_right = true :=
  Tree.checkToFrom_close_eq box12095_5_gram26_run (by decide +kernel)

def box12095_5_gram18 : Tree 12 := .split 8 0xb073708363b7b38787b3b693b083b873 3 4 (65738790323292) box12095_5_gram19 box12095_5_gram26
private theorem box12095_5_gram18_checked : box12095_5_gram18.checkToFrom row12095Orientation.signs (fun _ => false) box12095_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box12095_5_gram18_run box12095_5_gram18_left_eq box12095_5_gram18_right_eq box12095_5_gram19_checked box12095_5_gram26_checked

def box12095_5_gram2 : Tree 12 := .split 0 0x0 3 11 (78129442494635) box12095_5_gram3 box12095_5_gram18
private theorem box12095_5_gram2_checked : box12095_5_gram2.checkToFrom row12095Orientation.signs (fun _ => false) box12095_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box12095_5_gram2_run box12095_5_gram2_left_eq box12095_5_gram2_right_eq box12095_5_gram3_checked box12095_5_gram18_checked

private def box12095_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_5_gram1_right.bind (run row12095Orientation.signs 12 0xb084403143104031431040314310403140b8b4a884ba84b9))).map Grid.toRows)
private def box12095_5_gram27_run0 : Option (Grid 12) := box12095_5_gram27_run0Rows.map Grid.ofRows
private theorem box12095_5_gram27_run0_eq : (box12095_5_gram1_right.bind (run row12095Orientation.signs 12 0xb084403143104031431040314310403140b8b4a884ba84b9)) = box12095_5_gram27_run0 := by decide +kernel

private theorem box12095_5_gram27_run : box12095_5_gram1_right.bind (run row12095Orientation.signs 12 0xb084403143104031431040314310403140b8b4a884ba84b9) = box12095_5_gram27_run0 :=
  box12095_5_gram27_run0_eq

private def box12095_5_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_5_gram27_run0 0 0 3 11 (78129442494635) false).map Grid.toRows)
private def box12095_5_gram27_left : Option (Grid 12) := box12095_5_gram27_leftRows.map Grid.ofRows
private theorem box12095_5_gram27_left_eq : splitChild? row12095Orientation.signs box12095_5_gram27_run0 0 0 3 11 (78129442494635) false = box12095_5_gram27_left := by decide +kernel

private def box12095_5_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_5_gram27_run0 0 0 3 11 (78129442494635) true).map Grid.toRows)
private def box12095_5_gram27_right : Option (Grid 12) := box12095_5_gram27_rightRows.map Grid.ofRows
private theorem box12095_5_gram27_right_eq : splitChild? row12095Orientation.signs box12095_5_gram27_run0 0 0 3 11 (78129442494635) true = box12095_5_gram27_right := by decide +kernel

private def box12095_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_5_gram27_left.bind (run row12095Orientation.signs 3 0x80b484b3b073))).map Grid.toRows)
private def box12095_5_gram28_run0 : Option (Grid 12) := box12095_5_gram28_run0Rows.map Grid.ofRows
private theorem box12095_5_gram28_run0_eq : (box12095_5_gram27_left.bind (run row12095Orientation.signs 3 0x80b484b3b073)) = box12095_5_gram28_run0 := by decide +kernel

private theorem box12095_5_gram28_run : box12095_5_gram27_left.bind (run row12095Orientation.signs 3 0x80b484b3b073) = box12095_5_gram28_run0 :=
  box12095_5_gram28_run0_eq

def box12095_5_gram28 : Tree 12 := .close 3 0x80b484b3b073
private theorem box12095_5_gram28_checked : box12095_5_gram28.checkToFrom row12095Orientation.signs (fun _ => false) box12095_5_gram27_left = true :=
  Tree.checkToFrom_close_eq box12095_5_gram28_run (by decide +kernel)

private def box12095_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_5_gram27_right.bind (run row12095Orientation.signs 1 0xb073))).map Grid.toRows)
private def box12095_5_gram29_run0 : Option (Grid 12) := box12095_5_gram29_run0Rows.map Grid.ofRows
private theorem box12095_5_gram29_run0_eq : (box12095_5_gram27_right.bind (run row12095Orientation.signs 1 0xb073)) = box12095_5_gram29_run0 := by decide +kernel

private theorem box12095_5_gram29_run : box12095_5_gram27_right.bind (run row12095Orientation.signs 1 0xb073) = box12095_5_gram29_run0 :=
  box12095_5_gram29_run0_eq

def box12095_5_gram29 : Tree 12 := .close 1 0xb073
private theorem box12095_5_gram29_checked : box12095_5_gram29.checkToFrom row12095Orientation.signs (fun _ => false) box12095_5_gram27_right = true :=
  Tree.checkToFrom_close_eq box12095_5_gram29_run (by decide +kernel)

def box12095_5_gram27 : Tree 12 := .split 12 0xb084403143104031431040314310403140b8b4a884ba84b9 3 11 (78129442494635) box12095_5_gram28 box12095_5_gram29
private theorem box12095_5_gram27_checked : box12095_5_gram27.checkToFrom row12095Orientation.signs (fun _ => false) box12095_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box12095_5_gram27_run box12095_5_gram27_left_eq box12095_5_gram27_right_eq box12095_5_gram28_checked box12095_5_gram29_checked

def box12095_5_gram1 : Tree 12 := .split 0 0x0 4 11 (-116895269938491) box12095_5_gram2 box12095_5_gram27
private theorem box12095_5_gram1_checked : box12095_5_gram1.checkToFrom row12095Orientation.signs (fun _ => false) box12095_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box12095_5_gram1_run box12095_5_gram1_left_eq box12095_5_gram1_right_eq box12095_5_gram2_checked box12095_5_gram27_checked

private def box12095_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_5_gram0_right.bind (run row12095Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12095_5_gram30_run0 : Option (Grid 12) := box12095_5_gram30_run0Rows.map Grid.ofRows
private theorem box12095_5_gram30_run0_eq : (box12095_5_gram0_right.bind (run row12095Orientation.signs 1 0x3041)) = box12095_5_gram30_run0 := by decide +kernel

private theorem box12095_5_gram30_run : box12095_5_gram0_right.bind (run row12095Orientation.signs 1 0x3041) = box12095_5_gram30_run0 :=
  box12095_5_gram30_run0_eq

def box12095_5_gram30 : Tree 12 := .close 1 0x3041
private theorem box12095_5_gram30_checked : box12095_5_gram30.checkToFrom row12095Orientation.signs (fun _ => false) box12095_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box12095_5_gram30_run (by decide +kernel)

def box12095_5_gram0 : Tree 12 := .split 6 0xb0737083b38787b3b387b083 3 4 (112494026408898) box12095_5_gram1 box12095_5_gram30
private theorem box12095_5_gram0_checked : box12095_5_gram0.checkToFrom row12095Orientation.signs (fun _ => false) box12095_5_start = true :=
  Tree.checkToFrom_split_eq box12095_5_gram0_run box12095_5_gram0_left_eq box12095_5_gram0_right_eq box12095_5_gram1_checked box12095_5_gram30_checked

def box12095_5 : CoherenceTree 12 := .box box12095_5_gram0

theorem box12095_5_checked : box12095_5.withAngles row12095Pattern row12095Orientation.signs row12095Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12095Pattern) (s := row12095Orientation.signs) (cuts := row12095Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box12095_5_gram0)
    box12095_5_start_eq box12095_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
