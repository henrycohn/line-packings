module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27793Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27793Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27793 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27793_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27793Pattern row27793Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box27793_2_start : Option (Grid 12) := box27793_2_startRows.map Grid.ofRows
private theorem box27793_2_start_eq : (some (angleStart row27793Pattern row27793Cuts (204526754952379, 204896190859312))) = box27793_2_start := by decide +kernel

private def box27793_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_2_start.bind (run row27793Orientation.signs 4 0xa78495a3a09384b1))).map Grid.toRows)
private def box27793_2_gram0_run0 : Option (Grid 12) := box27793_2_gram0_run0Rows.map Grid.ofRows
private theorem box27793_2_gram0_run0_eq : (box27793_2_start.bind (run row27793Orientation.signs 4 0xa78495a3a09384b1)) = box27793_2_gram0_run0 := by decide +kernel

private theorem box27793_2_gram0_run : box27793_2_start.bind (run row27793Orientation.signs 4 0xa78495a3a09384b1) = box27793_2_gram0_run0 :=
  box27793_2_gram0_run0_eq

private def box27793_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_2_gram0_run0 0 0 1 9 (123574500143394) false).map Grid.toRows)
private def box27793_2_gram0_left : Option (Grid 12) := box27793_2_gram0_leftRows.map Grid.ofRows
private theorem box27793_2_gram0_left_eq : splitChild? row27793Orientation.signs box27793_2_gram0_run0 0 0 1 9 (123574500143394) false = box27793_2_gram0_left := by decide +kernel

private def box27793_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_2_gram0_run0 0 0 1 9 (123574500143394) true).map Grid.toRows)
private def box27793_2_gram0_right : Option (Grid 12) := box27793_2_gram0_rightRows.map Grid.ofRows
private theorem box27793_2_gram0_right_eq : splitChild? row27793Orientation.signs box27793_2_gram0_run0 0 0 1 9 (123574500143394) true = box27793_2_gram0_right := by decide +kernel

private def box27793_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_2_gram0_left.bind (run row27793Orientation.signs 2 0xba71a193))).map Grid.toRows)
private def box27793_2_gram1_run0 : Option (Grid 12) := box27793_2_gram1_run0Rows.map Grid.ofRows
private theorem box27793_2_gram1_run0_eq : (box27793_2_gram0_left.bind (run row27793Orientation.signs 2 0xba71a193)) = box27793_2_gram1_run0 := by decide +kernel

private theorem box27793_2_gram1_run : box27793_2_gram0_left.bind (run row27793Orientation.signs 2 0xba71a193) = box27793_2_gram1_run0 :=
  box27793_2_gram1_run0_eq

private def box27793_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_2_gram1_run0 0 0 5 9 (-60113872190571) false).map Grid.toRows)
private def box27793_2_gram1_left : Option (Grid 12) := box27793_2_gram1_leftRows.map Grid.ofRows
private theorem box27793_2_gram1_left_eq : splitChild? row27793Orientation.signs box27793_2_gram1_run0 0 0 5 9 (-60113872190571) false = box27793_2_gram1_left := by decide +kernel

private def box27793_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_2_gram1_run0 0 0 5 9 (-60113872190571) true).map Grid.toRows)
private def box27793_2_gram1_right : Option (Grid 12) := box27793_2_gram1_rightRows.map Grid.ofRows
private theorem box27793_2_gram1_right_eq : splitChild? row27793Orientation.signs box27793_2_gram1_run0 0 0 5 9 (-60113872190571) true = box27793_2_gram1_right := by decide +kernel

private def box27793_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_2_gram1_left.bind (run row27793Orientation.signs 3 0xb365a653b695))).map Grid.toRows)
private def box27793_2_gram2_run0 : Option (Grid 12) := box27793_2_gram2_run0Rows.map Grid.ofRows
private theorem box27793_2_gram2_run0_eq : (box27793_2_gram1_left.bind (run row27793Orientation.signs 3 0xb365a653b695)) = box27793_2_gram2_run0 := by decide +kernel

private theorem box27793_2_gram2_run : box27793_2_gram1_left.bind (run row27793Orientation.signs 3 0xb365a653b695) = box27793_2_gram2_run0 :=
  box27793_2_gram2_run0_eq

private def box27793_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_2_gram2_run0 0 0 1 9 (82913654785435) false).map Grid.toRows)
private def box27793_2_gram2_left : Option (Grid 12) := box27793_2_gram2_leftRows.map Grid.ofRows
private theorem box27793_2_gram2_left_eq : splitChild? row27793Orientation.signs box27793_2_gram2_run0 0 0 1 9 (82913654785435) false = box27793_2_gram2_left := by decide +kernel

private def box27793_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_2_gram2_run0 0 0 1 9 (82913654785435) true).map Grid.toRows)
private def box27793_2_gram2_right : Option (Grid 12) := box27793_2_gram2_rightRows.map Grid.ofRows
private theorem box27793_2_gram2_right_eq : splitChild? row27793Orientation.signs box27793_2_gram2_run0 0 0 1 9 (82913654785435) true = box27793_2_gram2_right := by decide +kernel

private def box27793_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_2_gram2_left.bind (run row27793Orientation.signs 2 0xa7434391))).map Grid.toRows)
private def box27793_2_gram3_run0 : Option (Grid 12) := box27793_2_gram3_run0Rows.map Grid.ofRows
private theorem box27793_2_gram3_run0_eq : (box27793_2_gram2_left.bind (run row27793Orientation.signs 2 0xa7434391)) = box27793_2_gram3_run0 := by decide +kernel

private theorem box27793_2_gram3_run : box27793_2_gram2_left.bind (run row27793Orientation.signs 2 0xa7434391) = box27793_2_gram3_run0 :=
  box27793_2_gram3_run0_eq

def box27793_2_gram3 : Tree 12 := .close 2 0xa7434391
private theorem box27793_2_gram3_checked : box27793_2_gram3.checkToFrom row27793Orientation.signs (fun _ => false) box27793_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box27793_2_gram3_run (by decide +kernel)

private def box27793_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_2_gram2_right.bind (run row27793Orientation.signs 2 0x43919031))).map Grid.toRows)
private def box27793_2_gram4_run0 : Option (Grid 12) := box27793_2_gram4_run0Rows.map Grid.ofRows
private theorem box27793_2_gram4_run0_eq : (box27793_2_gram2_right.bind (run row27793Orientation.signs 2 0x43919031)) = box27793_2_gram4_run0 := by decide +kernel

private theorem box27793_2_gram4_run : box27793_2_gram2_right.bind (run row27793Orientation.signs 2 0x43919031) = box27793_2_gram4_run0 :=
  box27793_2_gram4_run0_eq

private def box27793_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_2_gram4_run0 0 0 5 9 (-82294043323914) false).map Grid.toRows)
private def box27793_2_gram4_left : Option (Grid 12) := box27793_2_gram4_leftRows.map Grid.ofRows
private theorem box27793_2_gram4_left_eq : splitChild? row27793Orientation.signs box27793_2_gram4_run0 0 0 5 9 (-82294043323914) false = box27793_2_gram4_left := by decide +kernel

private def box27793_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_2_gram4_run0 0 0 5 9 (-82294043323914) true).map Grid.toRows)
private def box27793_2_gram4_right : Option (Grid 12) := box27793_2_gram4_rightRows.map Grid.ofRows
private theorem box27793_2_gram4_right_eq : splitChild? row27793Orientation.signs box27793_2_gram4_run0 0 0 5 9 (-82294043323914) true = box27793_2_gram4_right := by decide +kernel

private def box27793_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_2_gram4_left.bind (run row27793Orientation.signs 24 0x5063607276b1709197419731503163b963a953a960a9b7a8a6b5b1a5ba95b695b395a1956195a09571a4a194a9535091))).map Grid.toRows)
private def box27793_2_gram5_run0 : Option (Grid 12) := box27793_2_gram5_run0Rows.map Grid.ofRows
private theorem box27793_2_gram5_run0_eq : (box27793_2_gram4_left.bind (run row27793Orientation.signs 24 0x5063607276b1709197419731503163b963a953a960a9b7a8a6b5b1a5ba95b695b395a1956195a09571a4a194a9535091)) = box27793_2_gram5_run0 := by decide +kernel

private theorem box27793_2_gram5_run : box27793_2_gram4_left.bind (run row27793Orientation.signs 24 0x5063607276b1709197419731503163b963a953a960a9b7a8a6b5b1a5ba95b695b395a1956195a09571a4a194a9535091) = box27793_2_gram5_run0 :=
  box27793_2_gram5_run0_eq

def box27793_2_gram5 : Tree 12 := .close 24 0x5063607276b1709197419731503163b963a953a960a9b7a8a6b5b1a5ba95b695b395a1956195a09571a4a194a9535091
private theorem box27793_2_gram5_checked : box27793_2_gram5.checkToFrom row27793Orientation.signs (fun _ => false) box27793_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box27793_2_gram5_run (by decide +kernel)

private def box27793_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_2_gram4_right.bind (run row27793Orientation.signs 15 0x76a3b083809198b17341b1a5ba6571a4a3b8b7a8a6b5ba95b695b395a195))).map Grid.toRows)
private def box27793_2_gram6_run0 : Option (Grid 12) := box27793_2_gram6_run0Rows.map Grid.ofRows
private theorem box27793_2_gram6_run0_eq : (box27793_2_gram4_right.bind (run row27793Orientation.signs 15 0x76a3b083809198b17341b1a5ba6571a4a3b8b7a8a6b5ba95b695b395a195)) = box27793_2_gram6_run0 := by decide +kernel

private theorem box27793_2_gram6_run : box27793_2_gram4_right.bind (run row27793Orientation.signs 15 0x76a3b083809198b17341b1a5ba6571a4a3b8b7a8a6b5ba95b695b395a195) = box27793_2_gram6_run0 :=
  box27793_2_gram6_run0_eq

private def box27793_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_2_gram6_run0 0 0 1 9 (103244077464414) false).map Grid.toRows)
private def box27793_2_gram6_left : Option (Grid 12) := box27793_2_gram6_leftRows.map Grid.ofRows
private theorem box27793_2_gram6_left_eq : splitChild? row27793Orientation.signs box27793_2_gram6_run0 0 0 1 9 (103244077464414) false = box27793_2_gram6_left := by decide +kernel

private def box27793_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_2_gram6_run0 0 0 1 9 (103244077464414) true).map Grid.toRows)
private def box27793_2_gram6_right : Option (Grid 12) := box27793_2_gram6_rightRows.map Grid.ofRows
private theorem box27793_2_gram6_right_eq : splitChild? row27793Orientation.signs box27793_2_gram6_run0 0 0 1 9 (103244077464414) true = box27793_2_gram6_right := by decide +kernel

private def box27793_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_2_gram6_left.bind (run row27793Orientation.signs 7 0x5096609560727091509197319031))).map Grid.toRows)
private def box27793_2_gram7_run0 : Option (Grid 12) := box27793_2_gram7_run0Rows.map Grid.ofRows
private theorem box27793_2_gram7_run0_eq : (box27793_2_gram6_left.bind (run row27793Orientation.signs 7 0x5096609560727091509197319031)) = box27793_2_gram7_run0 := by decide +kernel

private theorem box27793_2_gram7_run : box27793_2_gram6_left.bind (run row27793Orientation.signs 7 0x5096609560727091509197319031) = box27793_2_gram7_run0 :=
  box27793_2_gram7_run0_eq

def box27793_2_gram7 : Tree 12 := .close 7 0x5096609560727091509197319031
private theorem box27793_2_gram7_checked : box27793_2_gram7.checkToFrom row27793Orientation.signs (fun _ => false) box27793_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box27793_2_gram7_run (by decide +kernel)

private def box27793_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_2_gram6_right.bind (run row27793Orientation.signs 14 0xb96060b9b096b06550a46093a063607270b15491b091a09150919031))).map Grid.toRows)
private def box27793_2_gram8_run0 : Option (Grid 12) := box27793_2_gram8_run0Rows.map Grid.ofRows
private theorem box27793_2_gram8_run0_eq : (box27793_2_gram6_right.bind (run row27793Orientation.signs 14 0xb96060b9b096b06550a46093a063607270b15491b091a09150919031)) = box27793_2_gram8_run0 := by decide +kernel

private theorem box27793_2_gram8_run : box27793_2_gram6_right.bind (run row27793Orientation.signs 14 0xb96060b9b096b06550a46093a063607270b15491b091a09150919031) = box27793_2_gram8_run0 :=
  box27793_2_gram8_run0_eq

def box27793_2_gram8 : Tree 12 := .close 14 0xb96060b9b096b06550a46093a063607270b15491b091a09150919031
private theorem box27793_2_gram8_checked : box27793_2_gram8.checkToFrom row27793Orientation.signs (fun _ => false) box27793_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box27793_2_gram8_run (by decide +kernel)

def box27793_2_gram6 : Tree 12 := .split 15 0x76a3b083809198b17341b1a5ba6571a4a3b8b7a8a6b5ba95b695b395a195 1 9 (103244077464414) box27793_2_gram7 box27793_2_gram8
private theorem box27793_2_gram6_checked : box27793_2_gram6.checkToFrom row27793Orientation.signs (fun _ => false) box27793_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box27793_2_gram6_run box27793_2_gram6_left_eq box27793_2_gram6_right_eq box27793_2_gram7_checked box27793_2_gram8_checked

def box27793_2_gram4 : Tree 12 := .split 2 0x43919031 5 9 (-82294043323914) box27793_2_gram5 box27793_2_gram6
private theorem box27793_2_gram4_checked : box27793_2_gram4.checkToFrom row27793Orientation.signs (fun _ => false) box27793_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box27793_2_gram4_run box27793_2_gram4_left_eq box27793_2_gram4_right_eq box27793_2_gram5_checked box27793_2_gram6_checked

def box27793_2_gram2 : Tree 12 := .split 3 0xb365a653b695 1 9 (82913654785435) box27793_2_gram3 box27793_2_gram4
private theorem box27793_2_gram2_checked : box27793_2_gram2.checkToFrom row27793Orientation.signs (fun _ => false) box27793_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box27793_2_gram2_run box27793_2_gram2_left_eq box27793_2_gram2_right_eq box27793_2_gram3_checked box27793_2_gram4_checked

private def box27793_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_2_gram1_right.bind (run row27793Orientation.signs 2 0xb596b695))).map Grid.toRows)
private def box27793_2_gram9_run0 : Option (Grid 12) := box27793_2_gram9_run0Rows.map Grid.ofRows
private theorem box27793_2_gram9_run0_eq : (box27793_2_gram1_right.bind (run row27793Orientation.signs 2 0xb596b695)) = box27793_2_gram9_run0 := by decide +kernel

private theorem box27793_2_gram9_run : box27793_2_gram1_right.bind (run row27793Orientation.signs 2 0xb596b695) = box27793_2_gram9_run0 :=
  box27793_2_gram9_run0_eq

def box27793_2_gram9 : Tree 12 := .close 2 0xb596b695
private theorem box27793_2_gram9_checked : box27793_2_gram9.checkToFrom row27793Orientation.signs (fun _ => false) box27793_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box27793_2_gram9_run (by decide +kernel)

def box27793_2_gram1 : Tree 12 := .split 2 0xba71a193 5 9 (-60113872190571) box27793_2_gram2 box27793_2_gram9
private theorem box27793_2_gram1_checked : box27793_2_gram1.checkToFrom row27793Orientation.signs (fun _ => false) box27793_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27793_2_gram1_run box27793_2_gram1_left_eq box27793_2_gram1_right_eq box27793_2_gram2_checked box27793_2_gram9_checked

private theorem box27793_2_gram10_run : box27793_2_gram0_right.bind (run row27793Orientation.signs 0 0x0) = box27793_2_gram0_right :=
  run_from_zero row27793Orientation.signs 0 box27793_2_gram0_right

private def box27793_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_2_gram0_right 0 0 5 9 (-60113872190571) false).map Grid.toRows)
private def box27793_2_gram10_left : Option (Grid 12) := box27793_2_gram10_leftRows.map Grid.ofRows
private theorem box27793_2_gram10_left_eq : splitChild? row27793Orientation.signs box27793_2_gram0_right 0 0 5 9 (-60113872190571) false = box27793_2_gram10_left := by decide +kernel

private def box27793_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_2_gram0_right 0 0 5 9 (-60113872190571) true).map Grid.toRows)
private def box27793_2_gram10_right : Option (Grid 12) := box27793_2_gram10_rightRows.map Grid.ofRows
private theorem box27793_2_gram10_right_eq : splitChild? row27793Orientation.signs box27793_2_gram0_right 0 0 5 9 (-60113872190571) true = box27793_2_gram10_right := by decide +kernel

private def box27793_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_2_gram10_left.bind (run row27793Orientation.signs 7 0x97b176b1a031b695a19561959153))).map Grid.toRows)
private def box27793_2_gram11_run0 : Option (Grid 12) := box27793_2_gram11_run0Rows.map Grid.ofRows
private theorem box27793_2_gram11_run0_eq : (box27793_2_gram10_left.bind (run row27793Orientation.signs 7 0x97b176b1a031b695a19561959153)) = box27793_2_gram11_run0 := by decide +kernel

private theorem box27793_2_gram11_run : box27793_2_gram10_left.bind (run row27793Orientation.signs 7 0x97b176b1a031b695a19561959153) = box27793_2_gram11_run0 :=
  box27793_2_gram11_run0_eq

private def box27793_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_2_gram11_run0 0 0 1 9 (152105317241282) false).map Grid.toRows)
private def box27793_2_gram11_left : Option (Grid 12) := box27793_2_gram11_leftRows.map Grid.ofRows
private theorem box27793_2_gram11_left_eq : splitChild? row27793Orientation.signs box27793_2_gram11_run0 0 0 1 9 (152105317241282) false = box27793_2_gram11_left := by decide +kernel

private def box27793_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_2_gram11_run0 0 0 1 9 (152105317241282) true).map Grid.toRows)
private def box27793_2_gram11_right : Option (Grid 12) := box27793_2_gram11_rightRows.map Grid.ofRows
private theorem box27793_2_gram11_right_eq : splitChild? row27793Orientation.signs box27793_2_gram11_run0 0 0 1 9 (152105317241282) true = box27793_2_gram11_right := by decide +kernel

private def box27793_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_2_gram11_left.bind (run row27793Orientation.signs 14 0x706276b170b160b9b06571a460a3a193a0936072b091709150919031))).map Grid.toRows)
private def box27793_2_gram12_run0 : Option (Grid 12) := box27793_2_gram12_run0Rows.map Grid.ofRows
private theorem box27793_2_gram12_run0_eq : (box27793_2_gram11_left.bind (run row27793Orientation.signs 14 0x706276b170b160b9b06571a460a3a193a0936072b091709150919031)) = box27793_2_gram12_run0 := by decide +kernel

private theorem box27793_2_gram12_run : box27793_2_gram11_left.bind (run row27793Orientation.signs 14 0x706276b170b160b9b06571a460a3a193a0936072b091709150919031) = box27793_2_gram12_run0 :=
  box27793_2_gram12_run0_eq

def box27793_2_gram12 : Tree 12 := .close 14 0x706276b170b160b9b06571a460a3a193a0936072b091709150919031
private theorem box27793_2_gram12_checked : box27793_2_gram12.checkToFrom row27793Orientation.signs (fun _ => false) box27793_2_gram11_left = true :=
  Tree.checkToFrom_close_eq box27793_2_gram12_run (by decide +kernel)

private def box27793_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_2_gram11_right.bind (run row27793Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27793_2_gram13_run0 : Option (Grid 12) := box27793_2_gram13_run0Rows.map Grid.ofRows
private theorem box27793_2_gram13_run0_eq : (box27793_2_gram11_right.bind (run row27793Orientation.signs 1 0x9051)) = box27793_2_gram13_run0 := by decide +kernel

private theorem box27793_2_gram13_run : box27793_2_gram11_right.bind (run row27793Orientation.signs 1 0x9051) = box27793_2_gram13_run0 :=
  box27793_2_gram13_run0_eq

def box27793_2_gram13 : Tree 12 := .close 1 0x9051
private theorem box27793_2_gram13_checked : box27793_2_gram13.checkToFrom row27793Orientation.signs (fun _ => false) box27793_2_gram11_right = true :=
  Tree.checkToFrom_close_eq box27793_2_gram13_run (by decide +kernel)

def box27793_2_gram11 : Tree 12 := .split 7 0x97b176b1a031b695a19561959153 1 9 (152105317241282) box27793_2_gram12 box27793_2_gram13
private theorem box27793_2_gram11_checked : box27793_2_gram11.checkToFrom row27793Orientation.signs (fun _ => false) box27793_2_gram10_left = true :=
  Tree.checkToFrom_split_eq box27793_2_gram11_run box27793_2_gram11_left_eq box27793_2_gram11_right_eq box27793_2_gram12_checked box27793_2_gram13_checked

private def box27793_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_2_gram10_right.bind (run row27793Orientation.signs 2 0xb596b695))).map Grid.toRows)
private def box27793_2_gram14_run0 : Option (Grid 12) := box27793_2_gram14_run0Rows.map Grid.ofRows
private theorem box27793_2_gram14_run0_eq : (box27793_2_gram10_right.bind (run row27793Orientation.signs 2 0xb596b695)) = box27793_2_gram14_run0 := by decide +kernel

private theorem box27793_2_gram14_run : box27793_2_gram10_right.bind (run row27793Orientation.signs 2 0xb596b695) = box27793_2_gram14_run0 :=
  box27793_2_gram14_run0_eq

def box27793_2_gram14 : Tree 12 := .close 2 0xb596b695
private theorem box27793_2_gram14_checked : box27793_2_gram14.checkToFrom row27793Orientation.signs (fun _ => false) box27793_2_gram10_right = true :=
  Tree.checkToFrom_close_eq box27793_2_gram14_run (by decide +kernel)

def box27793_2_gram10 : Tree 12 := .split 0 0x0 5 9 (-60113872190571) box27793_2_gram11 box27793_2_gram14
private theorem box27793_2_gram10_checked : box27793_2_gram10.checkToFrom row27793Orientation.signs (fun _ => false) box27793_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27793_2_gram10_run box27793_2_gram10_left_eq box27793_2_gram10_right_eq box27793_2_gram11_checked box27793_2_gram14_checked

def box27793_2_gram0 : Tree 12 := .split 4 0xa78495a3a09384b1 1 9 (123574500143394) box27793_2_gram1 box27793_2_gram10
private theorem box27793_2_gram0_checked : box27793_2_gram0.checkToFrom row27793Orientation.signs (fun _ => false) box27793_2_start = true :=
  Tree.checkToFrom_split_eq box27793_2_gram0_run box27793_2_gram0_left_eq box27793_2_gram0_right_eq box27793_2_gram1_checked box27793_2_gram10_checked

def box27793_2 : CoherenceTree 12 := .box box27793_2_gram0

theorem box27793_2_checked : box27793_2.withAngles row27793Pattern row27793Orientation.signs row27793Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27793Pattern) (s := row27793Orientation.signs) (cuts := row27793Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box27793_2_gram0)
    box27793_2_start_eq box27793_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
