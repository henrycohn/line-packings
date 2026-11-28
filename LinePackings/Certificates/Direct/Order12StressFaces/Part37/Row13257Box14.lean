module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13257Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13257Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13257 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13257_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13257Pattern row13257Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box13257_14_start : Option (Grid 12) := box13257_14_startRows.map Grid.ofRows
private theorem box13257_14_start_eq : (some (angleStart row13257Pattern row13257Cuts (209329421742506, 209698857649439))) = box13257_14_start := by decide +kernel

private def box13257_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_14_start.bind (run row13257Orientation.signs 11 0x84a93210a8b996a586a597b496b461a4b674b1749764))).map Grid.toRows)
private def box13257_14_gram0_run0 : Option (Grid 12) := box13257_14_gram0_run0Rows.map Grid.ofRows
private theorem box13257_14_gram0_run0_eq : (box13257_14_start.bind (run row13257Orientation.signs 11 0x84a93210a8b996a586a597b496b461a4b674b1749764)) = box13257_14_gram0_run0 := by decide +kernel

private theorem box13257_14_gram0_run : box13257_14_start.bind (run row13257Orientation.signs 11 0x84a93210a8b996a586a597b496b461a4b674b1749764) = box13257_14_gram0_run0 :=
  box13257_14_gram0_run0_eq

private def box13257_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_14_gram0_run0 0 0 3 9 (119787614801520) false).map Grid.toRows)
private def box13257_14_gram0_left : Option (Grid 12) := box13257_14_gram0_leftRows.map Grid.ofRows
private theorem box13257_14_gram0_left_eq : splitChild? row13257Orientation.signs box13257_14_gram0_run0 0 0 3 9 (119787614801520) false = box13257_14_gram0_left := by decide +kernel

private def box13257_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_14_gram0_run0 0 0 3 9 (119787614801520) true).map Grid.toRows)
private def box13257_14_gram0_right : Option (Grid 12) := box13257_14_gram0_rightRows.map Grid.ofRows
private theorem box13257_14_gram0_right_eq : splitChild? row13257Orientation.signs box13257_14_gram0_run0 0 0 3 9 (119787614801520) true = box13257_14_gram0_right := by decide +kernel

private def box13257_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_14_gram0_left.bind (run row13257Orientation.signs 1 0x43b9))).map Grid.toRows)
private def box13257_14_gram1_run0 : Option (Grid 12) := box13257_14_gram1_run0Rows.map Grid.ofRows
private theorem box13257_14_gram1_run0_eq : (box13257_14_gram0_left.bind (run row13257Orientation.signs 1 0x43b9)) = box13257_14_gram1_run0 := by decide +kernel

private theorem box13257_14_gram1_run : box13257_14_gram0_left.bind (run row13257Orientation.signs 1 0x43b9) = box13257_14_gram1_run0 :=
  box13257_14_gram1_run0_eq

private def box13257_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_14_gram1_run0 0 0 3 4 (98860905736015) false).map Grid.toRows)
private def box13257_14_gram1_left : Option (Grid 12) := box13257_14_gram1_leftRows.map Grid.ofRows
private theorem box13257_14_gram1_left_eq : splitChild? row13257Orientation.signs box13257_14_gram1_run0 0 0 3 4 (98860905736015) false = box13257_14_gram1_left := by decide +kernel

private def box13257_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_14_gram1_run0 0 0 3 4 (98860905736015) true).map Grid.toRows)
private def box13257_14_gram1_right : Option (Grid 12) := box13257_14_gram1_rightRows.map Grid.ofRows
private theorem box13257_14_gram1_right_eq : splitChild? row13257Orientation.signs box13257_14_gram1_run0 0 0 3 4 (98860905736015) true = box13257_14_gram1_right := by decide +kernel

private theorem box13257_14_gram2_run : box13257_14_gram1_left.bind (run row13257Orientation.signs 0 0x0) = box13257_14_gram1_left :=
  run_from_zero row13257Orientation.signs 0 box13257_14_gram1_left

private def box13257_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_14_gram1_left 0 0 3 9 (74831993377561) false).map Grid.toRows)
private def box13257_14_gram2_left : Option (Grid 12) := box13257_14_gram2_leftRows.map Grid.ofRows
private theorem box13257_14_gram2_left_eq : splitChild? row13257Orientation.signs box13257_14_gram1_left 0 0 3 9 (74831993377561) false = box13257_14_gram2_left := by decide +kernel

private def box13257_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_14_gram1_left 0 0 3 9 (74831993377561) true).map Grid.toRows)
private def box13257_14_gram2_right : Option (Grid 12) := box13257_14_gram2_rightRows.map Grid.ofRows
private theorem box13257_14_gram2_right_eq : splitChild? row13257Orientation.signs box13257_14_gram1_left 0 0 3 9 (74831993377561) true = box13257_14_gram2_right := by decide +kernel

private def box13257_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_14_gram2_left.bind (run row13257Orientation.signs 9 0xa76575b995a8a89484a9a89484a9a8948493))).map Grid.toRows)
private def box13257_14_gram3_run0 : Option (Grid 12) := box13257_14_gram3_run0Rows.map Grid.ofRows
private theorem box13257_14_gram3_run0_eq : (box13257_14_gram2_left.bind (run row13257Orientation.signs 9 0xa76575b995a8a89484a9a89484a9a8948493)) = box13257_14_gram3_run0 := by decide +kernel

private theorem box13257_14_gram3_run : box13257_14_gram2_left.bind (run row13257Orientation.signs 9 0xa76575b995a8a89484a9a89484a9a8948493) = box13257_14_gram3_run0 :=
  box13257_14_gram3_run0_eq

private def box13257_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_14_gram3_run0 0 0 3 4 (64368638844808) false).map Grid.toRows)
private def box13257_14_gram3_left : Option (Grid 12) := box13257_14_gram3_leftRows.map Grid.ofRows
private theorem box13257_14_gram3_left_eq : splitChild? row13257Orientation.signs box13257_14_gram3_run0 0 0 3 4 (64368638844808) false = box13257_14_gram3_left := by decide +kernel

private def box13257_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_14_gram3_run0 0 0 3 4 (64368638844808) true).map Grid.toRows)
private def box13257_14_gram3_right : Option (Grid 12) := box13257_14_gram3_rightRows.map Grid.ofRows
private theorem box13257_14_gram3_right_eq : splitChild? row13257Orientation.signs box13257_14_gram3_run0 0 0 3 4 (64368638844808) true = box13257_14_gram3_right := by decide +kernel

private def box13257_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_14_gram3_left.bind (run row13257Orientation.signs 13 0x607370436043403163ba43bab3a9a3b763b7a794b394a3949743))).map Grid.toRows)
private def box13257_14_gram4_run0 : Option (Grid 12) := box13257_14_gram4_run0Rows.map Grid.ofRows
private theorem box13257_14_gram4_run0_eq : (box13257_14_gram3_left.bind (run row13257Orientation.signs 13 0x607370436043403163ba43bab3a9a3b763b7a794b394a3949743)) = box13257_14_gram4_run0 := by decide +kernel

private theorem box13257_14_gram4_run : box13257_14_gram3_left.bind (run row13257Orientation.signs 13 0x607370436043403163ba43bab3a9a3b763b7a794b394a3949743) = box13257_14_gram4_run0 :=
  box13257_14_gram4_run0_eq

def box13257_14_gram4 : Tree 12 := .close 13 0x607370436043403163ba43bab3a9a3b763b7a794b394a3949743
private theorem box13257_14_gram4_checked : box13257_14_gram4.checkToFrom row13257Orientation.signs (fun _ => false) box13257_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box13257_14_gram4_run (by decide +kernel)

private def box13257_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_14_gram3_right.bind (run row13257Orientation.signs 16 0x407370a6a076a784a08470846084867487648740864084a9a8948493a0414031))).map Grid.toRows)
private def box13257_14_gram5_run0 : Option (Grid 12) := box13257_14_gram5_run0Rows.map Grid.ofRows
private theorem box13257_14_gram5_run0_eq : (box13257_14_gram3_right.bind (run row13257Orientation.signs 16 0x407370a6a076a784a08470846084867487648740864084a9a8948493a0414031)) = box13257_14_gram5_run0 := by decide +kernel

private theorem box13257_14_gram5_run : box13257_14_gram3_right.bind (run row13257Orientation.signs 16 0x407370a6a076a784a08470846084867487648740864084a9a8948493a0414031) = box13257_14_gram5_run0 :=
  box13257_14_gram5_run0_eq

def box13257_14_gram5 : Tree 12 := .close 16 0x407370a6a076a784a08470846084867487648740864084a9a8948493a0414031
private theorem box13257_14_gram5_checked : box13257_14_gram5.checkToFrom row13257Orientation.signs (fun _ => false) box13257_14_gram3_right = true :=
  Tree.checkToFrom_close_eq box13257_14_gram5_run (by decide +kernel)

def box13257_14_gram3 : Tree 12 := .split 9 0xa76575b995a8a89484a9a89484a9a8948493 3 4 (64368638844808) box13257_14_gram4 box13257_14_gram5
private theorem box13257_14_gram3_checked : box13257_14_gram3.checkToFrom row13257Orientation.signs (fun _ => false) box13257_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box13257_14_gram3_run box13257_14_gram3_left_eq box13257_14_gram3_right_eq box13257_14_gram4_checked box13257_14_gram5_checked

private def box13257_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_14_gram2_right.bind (run row13257Orientation.signs 1 0x9031))).map Grid.toRows)
private def box13257_14_gram6_run0 : Option (Grid 12) := box13257_14_gram6_run0Rows.map Grid.ofRows
private theorem box13257_14_gram6_run0_eq : (box13257_14_gram2_right.bind (run row13257Orientation.signs 1 0x9031)) = box13257_14_gram6_run0 := by decide +kernel

private theorem box13257_14_gram6_run : box13257_14_gram2_right.bind (run row13257Orientation.signs 1 0x9031) = box13257_14_gram6_run0 :=
  box13257_14_gram6_run0_eq

private def box13257_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_14_gram6_run0 0 0 3 4 (64368638844808) false).map Grid.toRows)
private def box13257_14_gram6_left : Option (Grid 12) := box13257_14_gram6_leftRows.map Grid.ofRows
private theorem box13257_14_gram6_left_eq : splitChild? row13257Orientation.signs box13257_14_gram6_run0 0 0 3 4 (64368638844808) false = box13257_14_gram6_left := by decide +kernel

private def box13257_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_14_gram6_run0 0 0 3 4 (64368638844808) true).map Grid.toRows)
private def box13257_14_gram6_right : Option (Grid 12) := box13257_14_gram6_rightRows.map Grid.ofRows
private theorem box13257_14_gram6_right_eq : splitChild? row13257Orientation.signs box13257_14_gram6_run0 0 0 3 4 (64368638844808) true = box13257_14_gram6_right := by decide +kernel

private def box13257_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_14_gram6_left.bind (run row13257Orientation.signs 11 0x61747164617361bab6946374964363b7b394b1949143))).map Grid.toRows)
private def box13257_14_gram7_run0 : Option (Grid 12) := box13257_14_gram7_run0Rows.map Grid.ofRows
private theorem box13257_14_gram7_run0_eq : (box13257_14_gram6_left.bind (run row13257Orientation.signs 11 0x61747164617361bab6946374964363b7b394b1949143)) = box13257_14_gram7_run0 := by decide +kernel

private theorem box13257_14_gram7_run : box13257_14_gram6_left.bind (run row13257Orientation.signs 11 0x61747164617361bab6946374964363b7b394b1949143) = box13257_14_gram7_run0 :=
  box13257_14_gram7_run0_eq

def box13257_14_gram7 : Tree 12 := .close 11 0x61747164617361bab6946374964363b7b394b1949143
private theorem box13257_14_gram7_checked : box13257_14_gram7.checkToFrom row13257Orientation.signs (fun _ => false) box13257_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box13257_14_gram7_run (by decide +kernel)

private def box13257_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_14_gram6_right.bind (run row13257Orientation.signs 6 0x874080438490849390434031))).map Grid.toRows)
private def box13257_14_gram8_run0 : Option (Grid 12) := box13257_14_gram8_run0Rows.map Grid.ofRows
private theorem box13257_14_gram8_run0_eq : (box13257_14_gram6_right.bind (run row13257Orientation.signs 6 0x874080438490849390434031)) = box13257_14_gram8_run0 := by decide +kernel

private theorem box13257_14_gram8_run : box13257_14_gram6_right.bind (run row13257Orientation.signs 6 0x874080438490849390434031) = box13257_14_gram8_run0 :=
  box13257_14_gram8_run0_eq

private def box13257_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_14_gram8_run0 0 0 3 9 (97309804089540) false).map Grid.toRows)
private def box13257_14_gram8_left : Option (Grid 12) := box13257_14_gram8_leftRows.map Grid.ofRows
private theorem box13257_14_gram8_left_eq : splitChild? row13257Orientation.signs box13257_14_gram8_run0 0 0 3 9 (97309804089540) false = box13257_14_gram8_left := by decide +kernel

private def box13257_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_14_gram8_run0 0 0 3 9 (97309804089540) true).map Grid.toRows)
private def box13257_14_gram8_right : Option (Grid 12) := box13257_14_gram8_rightRows.map Grid.ofRows
private theorem box13257_14_gram8_right_eq : splitChild? row13257Orientation.signs box13257_14_gram8_run0 0 0 3 9 (97309804089540) true = box13257_14_gram8_right := by decide +kernel

private def box13257_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_14_gram8_left.bind (run row13257Orientation.signs 12 0x807487647043864043baa3b7b397a794b394a39484939783))).map Grid.toRows)
private def box13257_14_gram9_run0 : Option (Grid 12) := box13257_14_gram9_run0Rows.map Grid.ofRows
private theorem box13257_14_gram9_run0_eq : (box13257_14_gram8_left.bind (run row13257Orientation.signs 12 0x807487647043864043baa3b7b397a794b394a39484939783)) = box13257_14_gram9_run0 := by decide +kernel

private theorem box13257_14_gram9_run : box13257_14_gram8_left.bind (run row13257Orientation.signs 12 0x807487647043864043baa3b7b397a794b394a39484939783) = box13257_14_gram9_run0 :=
  box13257_14_gram9_run0_eq

def box13257_14_gram9 : Tree 12 := .close 12 0x807487647043864043baa3b7b397a794b394a39484939783
private theorem box13257_14_gram9_checked : box13257_14_gram9.checkToFrom row13257Orientation.signs (fun _ => false) box13257_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box13257_14_gram9_run (by decide +kernel)

private def box13257_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_14_gram8_right.bind (run row13257Orientation.signs 10 0x43bab3a9a3b7b397a79497838740b394a3948493))).map Grid.toRows)
private def box13257_14_gram10_run0 : Option (Grid 12) := box13257_14_gram10_run0Rows.map Grid.ofRows
private theorem box13257_14_gram10_run0_eq : (box13257_14_gram8_right.bind (run row13257Orientation.signs 10 0x43bab3a9a3b7b397a79497838740b394a3948493)) = box13257_14_gram10_run0 := by decide +kernel

private theorem box13257_14_gram10_run : box13257_14_gram8_right.bind (run row13257Orientation.signs 10 0x43bab3a9a3b7b397a79497838740b394a3948493) = box13257_14_gram10_run0 :=
  box13257_14_gram10_run0_eq

def box13257_14_gram10 : Tree 12 := .close 10 0x43bab3a9a3b7b397a79497838740b394a3948493
private theorem box13257_14_gram10_checked : box13257_14_gram10.checkToFrom row13257Orientation.signs (fun _ => false) box13257_14_gram8_right = true :=
  Tree.checkToFrom_close_eq box13257_14_gram10_run (by decide +kernel)

def box13257_14_gram8 : Tree 12 := .split 6 0x874080438490849390434031 3 9 (97309804089540) box13257_14_gram9 box13257_14_gram10
private theorem box13257_14_gram8_checked : box13257_14_gram8.checkToFrom row13257Orientation.signs (fun _ => false) box13257_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box13257_14_gram8_run box13257_14_gram8_left_eq box13257_14_gram8_right_eq box13257_14_gram9_checked box13257_14_gram10_checked

def box13257_14_gram6 : Tree 12 := .split 1 0x9031 3 4 (64368638844808) box13257_14_gram7 box13257_14_gram8
private theorem box13257_14_gram6_checked : box13257_14_gram6.checkToFrom row13257Orientation.signs (fun _ => false) box13257_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box13257_14_gram6_run box13257_14_gram6_left_eq box13257_14_gram6_right_eq box13257_14_gram7_checked box13257_14_gram8_checked

def box13257_14_gram2 : Tree 12 := .split 0 0x0 3 9 (74831993377561) box13257_14_gram3 box13257_14_gram6
private theorem box13257_14_gram2_checked : box13257_14_gram2.checkToFrom row13257Orientation.signs (fun _ => false) box13257_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box13257_14_gram2_run box13257_14_gram2_left_eq box13257_14_gram2_right_eq box13257_14_gram3_checked box13257_14_gram6_checked

private def box13257_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_14_gram1_right.bind (run row13257Orientation.signs 21 0x60747064704370814031874043106084867487648143403187408640431084a9a8948493403143104031))).map Grid.toRows)
private def box13257_14_gram11_run0 : Option (Grid 12) := box13257_14_gram11_run0Rows.map Grid.ofRows
private theorem box13257_14_gram11_run0_eq : (box13257_14_gram1_right.bind (run row13257Orientation.signs 21 0x60747064704370814031874043106084867487648143403187408640431084a9a8948493403143104031)) = box13257_14_gram11_run0 := by decide +kernel

private theorem box13257_14_gram11_run : box13257_14_gram1_right.bind (run row13257Orientation.signs 21 0x60747064704370814031874043106084867487648143403187408640431084a9a8948493403143104031) = box13257_14_gram11_run0 :=
  box13257_14_gram11_run0_eq

def box13257_14_gram11 : Tree 12 := .close 21 0x60747064704370814031874043106084867487648143403187408640431084a9a8948493403143104031
private theorem box13257_14_gram11_checked : box13257_14_gram11.checkToFrom row13257Orientation.signs (fun _ => false) box13257_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box13257_14_gram11_run (by decide +kernel)

def box13257_14_gram1 : Tree 12 := .split 1 0x43b9 3 4 (98860905736015) box13257_14_gram2 box13257_14_gram11
private theorem box13257_14_gram1_checked : box13257_14_gram1.checkToFrom row13257Orientation.signs (fun _ => false) box13257_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box13257_14_gram1_run box13257_14_gram1_left_eq box13257_14_gram1_right_eq box13257_14_gram2_checked box13257_14_gram11_checked

private theorem box13257_14_gram12_run : box13257_14_gram0_right.bind (run row13257Orientation.signs 0 0x0) = box13257_14_gram0_right :=
  run_from_zero row13257Orientation.signs 0 box13257_14_gram0_right

private def box13257_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_14_gram0_right 0 0 3 4 (115344141586572) false).map Grid.toRows)
private def box13257_14_gram12_left : Option (Grid 12) := box13257_14_gram12_leftRows.map Grid.ofRows
private theorem box13257_14_gram12_left_eq : splitChild? row13257Orientation.signs box13257_14_gram0_right 0 0 3 4 (115344141586572) false = box13257_14_gram12_left := by decide +kernel

private def box13257_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_14_gram0_right 0 0 3 4 (115344141586572) true).map Grid.toRows)
private def box13257_14_gram12_right : Option (Grid 12) := box13257_14_gram12_rightRows.map Grid.ofRows
private theorem box13257_14_gram12_right_eq : splitChild? row13257Orientation.signs box13257_14_gram0_right 0 0 3 4 (115344141586572) true = box13257_14_gram12_right := by decide +kernel

private theorem box13257_14_gram13_run : box13257_14_gram12_left.bind (run row13257Orientation.signs 0 0x0) = box13257_14_gram12_left :=
  run_from_zero row13257Orientation.signs 0 box13257_14_gram12_left

private def box13257_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_14_gram12_left 0 0 3 9 (164743236225479) false).map Grid.toRows)
private def box13257_14_gram13_left : Option (Grid 12) := box13257_14_gram13_leftRows.map Grid.ofRows
private theorem box13257_14_gram13_left_eq : splitChild? row13257Orientation.signs box13257_14_gram12_left 0 0 3 9 (164743236225479) false = box13257_14_gram13_left := by decide +kernel

private def box13257_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_14_gram12_left 0 0 3 9 (164743236225479) true).map Grid.toRows)
private def box13257_14_gram13_right : Option (Grid 12) := box13257_14_gram13_rightRows.map Grid.ofRows
private theorem box13257_14_gram13_right_eq : splitChild? row13257Orientation.signs box13257_14_gram12_left 0 0 3 9 (164743236225479) true = box13257_14_gram13_right := by decide +kernel

private theorem box13257_14_gram14_run : box13257_14_gram13_left.bind (run row13257Orientation.signs 0 0x0) = box13257_14_gram13_left :=
  run_from_zero row13257Orientation.signs 0 box13257_14_gram13_left

private def box13257_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_14_gram13_left 0 0 3 4 (72610256770087) false).map Grid.toRows)
private def box13257_14_gram14_left : Option (Grid 12) := box13257_14_gram14_leftRows.map Grid.ofRows
private theorem box13257_14_gram14_left_eq : splitChild? row13257Orientation.signs box13257_14_gram13_left 0 0 3 4 (72610256770087) false = box13257_14_gram14_left := by decide +kernel

private def box13257_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_14_gram13_left 0 0 3 4 (72610256770087) true).map Grid.toRows)
private def box13257_14_gram14_right : Option (Grid 12) := box13257_14_gram14_rightRows.map Grid.ofRows
private theorem box13257_14_gram14_right_eq : splitChild? row13257Orientation.signs box13257_14_gram13_left 0 0 3 4 (72610256770087) true = box13257_14_gram14_right := by decide +kernel

private def box13257_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_14_gram14_left.bind (run row13257Orientation.signs 10 0x6174716461736374617461ba63b7b394b1949143))).map Grid.toRows)
private def box13257_14_gram15_run0 : Option (Grid 12) := box13257_14_gram15_run0Rows.map Grid.ofRows
private theorem box13257_14_gram15_run0_eq : (box13257_14_gram14_left.bind (run row13257Orientation.signs 10 0x6174716461736374617461ba63b7b394b1949143)) = box13257_14_gram15_run0 := by decide +kernel

private theorem box13257_14_gram15_run : box13257_14_gram14_left.bind (run row13257Orientation.signs 10 0x6174716461736374617461ba63b7b394b1949143) = box13257_14_gram15_run0 :=
  box13257_14_gram15_run0_eq

def box13257_14_gram15 : Tree 12 := .close 10 0x6174716461736374617461ba63b7b394b1949143
private theorem box13257_14_gram15_checked : box13257_14_gram15.checkToFrom row13257Orientation.signs (fun _ => false) box13257_14_gram14_left = true :=
  Tree.checkToFrom_close_eq box13257_14_gram15_run (by decide +kernel)

private def box13257_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_14_gram14_right.bind (run row13257Orientation.signs 21 0x604360324031326063406320431040766074706460436398708460848674876480438740864084934031))).map Grid.toRows)
private def box13257_14_gram16_run0 : Option (Grid 12) := box13257_14_gram16_run0Rows.map Grid.ofRows
private theorem box13257_14_gram16_run0_eq : (box13257_14_gram14_right.bind (run row13257Orientation.signs 21 0x604360324031326063406320431040766074706460436398708460848674876480438740864084934031)) = box13257_14_gram16_run0 := by decide +kernel

private theorem box13257_14_gram16_run : box13257_14_gram14_right.bind (run row13257Orientation.signs 21 0x604360324031326063406320431040766074706460436398708460848674876480438740864084934031) = box13257_14_gram16_run0 :=
  box13257_14_gram16_run0_eq

def box13257_14_gram16 : Tree 12 := .close 21 0x604360324031326063406320431040766074706460436398708460848674876480438740864084934031
private theorem box13257_14_gram16_checked : box13257_14_gram16.checkToFrom row13257Orientation.signs (fun _ => false) box13257_14_gram14_right = true :=
  Tree.checkToFrom_close_eq box13257_14_gram16_run (by decide +kernel)

def box13257_14_gram14 : Tree 12 := .split 0 0x0 3 4 (72610256770087) box13257_14_gram15 box13257_14_gram16
private theorem box13257_14_gram14_checked : box13257_14_gram14.checkToFrom row13257Orientation.signs (fun _ => false) box13257_14_gram13_left = true :=
  Tree.checkToFrom_split_eq box13257_14_gram14_run box13257_14_gram14_left_eq box13257_14_gram14_right_eq box13257_14_gram15_checked box13257_14_gram16_checked

private theorem box13257_14_gram17_run : box13257_14_gram13_right.bind (run row13257Orientation.signs 0 0x0) = box13257_14_gram13_right :=
  run_from_zero row13257Orientation.signs 0 box13257_14_gram13_right

private def box13257_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_14_gram13_right 0 0 3 4 (72610256770087) false).map Grid.toRows)
private def box13257_14_gram17_left : Option (Grid 12) := box13257_14_gram17_leftRows.map Grid.ofRows
private theorem box13257_14_gram17_left_eq : splitChild? row13257Orientation.signs box13257_14_gram13_right 0 0 3 4 (72610256770087) false = box13257_14_gram17_left := by decide +kernel

private def box13257_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_14_gram13_right 0 0 3 4 (72610256770087) true).map Grid.toRows)
private def box13257_14_gram17_right : Option (Grid 12) := box13257_14_gram17_rightRows.map Grid.ofRows
private theorem box13257_14_gram17_right_eq : splitChild? row13257Orientation.signs box13257_14_gram13_right 0 0 3 4 (72610256770087) true = box13257_14_gram17_right := by decide +kernel

private def box13257_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_14_gram17_left.bind (run row13257Orientation.signs 15 0x617361b7b697b6946374617497b1974161ba63b7b3a4a394b1949143a341))).map Grid.toRows)
private def box13257_14_gram18_run0 : Option (Grid 12) := box13257_14_gram18_run0Rows.map Grid.ofRows
private theorem box13257_14_gram18_run0_eq : (box13257_14_gram17_left.bind (run row13257Orientation.signs 15 0x617361b7b697b6946374617497b1974161ba63b7b3a4a394b1949143a341)) = box13257_14_gram18_run0 := by decide +kernel

private theorem box13257_14_gram18_run : box13257_14_gram17_left.bind (run row13257Orientation.signs 15 0x617361b7b697b6946374617497b1974161ba63b7b3a4a394b1949143a341) = box13257_14_gram18_run0 :=
  box13257_14_gram18_run0_eq

def box13257_14_gram18 : Tree 12 := .close 15 0x617361b7b697b6946374617497b1974161ba63b7b3a4a394b1949143a341
private theorem box13257_14_gram18_checked : box13257_14_gram18.checkToFrom row13257Orientation.signs (fun _ => false) box13257_14_gram17_left = true :=
  Tree.checkToFrom_close_eq box13257_14_gram18_run (by decide +kernel)

private def box13257_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_14_gram17_right.bind (run row13257Orientation.signs 31 0x32404210a26565a22130324042106074817342b021307084876487408640b09470846084867487648043b04187408640a394b19484939143904390414031))).map Grid.toRows)
private def box13257_14_gram19_run0 : Option (Grid 12) := box13257_14_gram19_run0Rows.map Grid.ofRows
private theorem box13257_14_gram19_run0_eq : (box13257_14_gram17_right.bind (run row13257Orientation.signs 31 0x32404210a26565a22130324042106074817342b021307084876487408640b09470846084867487648043b04187408640a394b19484939143904390414031)) = box13257_14_gram19_run0 := by decide +kernel

private theorem box13257_14_gram19_run : box13257_14_gram17_right.bind (run row13257Orientation.signs 31 0x32404210a26565a22130324042106074817342b021307084876487408640b09470846084867487648043b04187408640a394b19484939143904390414031) = box13257_14_gram19_run0 :=
  box13257_14_gram19_run0_eq

private def box13257_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_14_gram19_run0 0 0 3 9 (187221046937459) false).map Grid.toRows)
private def box13257_14_gram19_left : Option (Grid 12) := box13257_14_gram19_leftRows.map Grid.ofRows
private theorem box13257_14_gram19_left_eq : splitChild? row13257Orientation.signs box13257_14_gram19_run0 0 0 3 9 (187221046937459) false = box13257_14_gram19_left := by decide +kernel

private def box13257_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_14_gram19_run0 0 0 3 9 (187221046937459) true).map Grid.toRows)
private def box13257_14_gram19_right : Option (Grid 12) := box13257_14_gram19_rightRows.map Grid.ofRows
private theorem box13257_14_gram19_right_eq : splitChild? row13257Orientation.signs box13257_14_gram19_run0 0 0 3 9 (187221046937459) true = box13257_14_gram19_right := by decide +kernel

private def box13257_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_14_gram19_left.bind (run row13257Orientation.signs 18 0x40766074706474838471874070a6a794a094708487648493819397839043a062a2312130))).map Grid.toRows)
private def box13257_14_gram20_run0 : Option (Grid 12) := box13257_14_gram20_run0Rows.map Grid.ofRows
private theorem box13257_14_gram20_run0_eq : (box13257_14_gram19_left.bind (run row13257Orientation.signs 18 0x40766074706474838471874070a6a794a094708487648493819397839043a062a2312130)) = box13257_14_gram20_run0 := by decide +kernel

private theorem box13257_14_gram20_run : box13257_14_gram19_left.bind (run row13257Orientation.signs 18 0x40766074706474838471874070a6a794a094708487648493819397839043a062a2312130) = box13257_14_gram20_run0 :=
  box13257_14_gram20_run0_eq

def box13257_14_gram20 : Tree 12 := .close 18 0x40766074706474838471874070a6a794a094708487648493819397839043a062a2312130
private theorem box13257_14_gram20_checked : box13257_14_gram20.checkToFrom row13257Orientation.signs (fun _ => false) box13257_14_gram19_left = true :=
  Tree.checkToFrom_close_eq box13257_14_gram20_run (by decide +kernel)

private def box13257_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_14_gram19_right.bind (run row13257Orientation.signs 11 0x407660747064604242b04210b0947084849390432130))).map Grid.toRows)
private def box13257_14_gram21_run0 : Option (Grid 12) := box13257_14_gram21_run0Rows.map Grid.ofRows
private theorem box13257_14_gram21_run0_eq : (box13257_14_gram19_right.bind (run row13257Orientation.signs 11 0x407660747064604242b04210b0947084849390432130)) = box13257_14_gram21_run0 := by decide +kernel

private theorem box13257_14_gram21_run : box13257_14_gram19_right.bind (run row13257Orientation.signs 11 0x407660747064604242b04210b0947084849390432130) = box13257_14_gram21_run0 :=
  box13257_14_gram21_run0_eq

def box13257_14_gram21 : Tree 12 := .close 11 0x407660747064604242b04210b0947084849390432130
private theorem box13257_14_gram21_checked : box13257_14_gram21.checkToFrom row13257Orientation.signs (fun _ => false) box13257_14_gram19_right = true :=
  Tree.checkToFrom_close_eq box13257_14_gram21_run (by decide +kernel)

def box13257_14_gram19 : Tree 12 := .split 31 0x32404210a26565a22130324042106074817342b021307084876487408640b09470846084867487648043b04187408640a394b19484939143904390414031 3 9 (187221046937459) box13257_14_gram20 box13257_14_gram21
private theorem box13257_14_gram19_checked : box13257_14_gram19.checkToFrom row13257Orientation.signs (fun _ => false) box13257_14_gram17_right = true :=
  Tree.checkToFrom_split_eq box13257_14_gram19_run box13257_14_gram19_left_eq box13257_14_gram19_right_eq box13257_14_gram20_checked box13257_14_gram21_checked

def box13257_14_gram17 : Tree 12 := .split 0 0x0 3 4 (72610256770087) box13257_14_gram18 box13257_14_gram19
private theorem box13257_14_gram17_checked : box13257_14_gram17.checkToFrom row13257Orientation.signs (fun _ => false) box13257_14_gram13_right = true :=
  Tree.checkToFrom_split_eq box13257_14_gram17_run box13257_14_gram17_left_eq box13257_14_gram17_right_eq box13257_14_gram18_checked box13257_14_gram19_checked

def box13257_14_gram13 : Tree 12 := .split 0 0x0 3 9 (164743236225479) box13257_14_gram14 box13257_14_gram17
private theorem box13257_14_gram13_checked : box13257_14_gram13.checkToFrom row13257Orientation.signs (fun _ => false) box13257_14_gram12_left = true :=
  Tree.checkToFrom_split_eq box13257_14_gram13_run box13257_14_gram13_left_eq box13257_14_gram13_right_eq box13257_14_gram14_checked box13257_14_gram17_checked

private def box13257_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_14_gram12_right.bind (run row13257Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13257_14_gram22_run0 : Option (Grid 12) := box13257_14_gram22_run0Rows.map Grid.ofRows
private theorem box13257_14_gram22_run0_eq : (box13257_14_gram12_right.bind (run row13257Orientation.signs 1 0x3041)) = box13257_14_gram22_run0 := by decide +kernel

private theorem box13257_14_gram22_run : box13257_14_gram12_right.bind (run row13257Orientation.signs 1 0x3041) = box13257_14_gram22_run0 :=
  box13257_14_gram22_run0_eq

def box13257_14_gram22 : Tree 12 := .close 1 0x3041
private theorem box13257_14_gram22_checked : box13257_14_gram22.checkToFrom row13257Orientation.signs (fun _ => false) box13257_14_gram12_right = true :=
  Tree.checkToFrom_close_eq box13257_14_gram22_run (by decide +kernel)

def box13257_14_gram12 : Tree 12 := .split 0 0x0 3 4 (115344141586572) box13257_14_gram13 box13257_14_gram22
private theorem box13257_14_gram12_checked : box13257_14_gram12.checkToFrom row13257Orientation.signs (fun _ => false) box13257_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box13257_14_gram12_run box13257_14_gram12_left_eq box13257_14_gram12_right_eq box13257_14_gram13_checked box13257_14_gram22_checked

def box13257_14_gram0 : Tree 12 := .split 11 0x84a93210a8b996a586a597b496b461a4b674b1749764 3 9 (119787614801520) box13257_14_gram1 box13257_14_gram12
private theorem box13257_14_gram0_checked : box13257_14_gram0.checkToFrom row13257Orientation.signs (fun _ => false) box13257_14_start = true :=
  Tree.checkToFrom_split_eq box13257_14_gram0_run box13257_14_gram0_left_eq box13257_14_gram0_right_eq box13257_14_gram1_checked box13257_14_gram12_checked

def box13257_14 : CoherenceTree 12 := .box box13257_14_gram0

theorem box13257_14_checked : box13257_14.withAngles row13257Pattern row13257Orientation.signs row13257Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13257Pattern) (s := row13257Orientation.signs) (cuts := row13257Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box13257_14_gram0)
    box13257_14_start_eq box13257_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
