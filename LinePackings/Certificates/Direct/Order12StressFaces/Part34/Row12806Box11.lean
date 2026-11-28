module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12806Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12806Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12806 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12806_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12806Pattern row12806Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box12806_11_start : Option (Grid 12) := box12806_11_startRows.map Grid.ofRows
private theorem box12806_11_start_eq : (some (angleStart row12806Pattern row12806Cuts (207851678114774, 208221114021707))) = box12806_11_start := by decide +kernel

private def box12806_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_11_start.bind (run row12806Orientation.signs 6 0x2130321021303210b1a42130))).map Grid.toRows)
private def box12806_11_gram0_run0 : Option (Grid 12) := box12806_11_gram0_run0Rows.map Grid.ofRows
private theorem box12806_11_gram0_run0_eq : (box12806_11_start.bind (run row12806Orientation.signs 6 0x2130321021303210b1a42130)) = box12806_11_gram0_run0 := by decide +kernel

private theorem box12806_11_gram0_run : box12806_11_start.bind (run row12806Orientation.signs 6 0x2130321021303210b1a42130) = box12806_11_gram0_run0 :=
  box12806_11_gram0_run0_eq

private def box12806_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_11_gram0_run0 0 0 3 11 (-116858542213403) false).map Grid.toRows)
private def box12806_11_gram0_left : Option (Grid 12) := box12806_11_gram0_leftRows.map Grid.ofRows
private theorem box12806_11_gram0_left_eq : splitChild? row12806Orientation.signs box12806_11_gram0_run0 0 0 3 11 (-116858542213403) false = box12806_11_gram0_left := by decide +kernel

private def box12806_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_11_gram0_run0 0 0 3 11 (-116858542213403) true).map Grid.toRows)
private def box12806_11_gram0_right : Option (Grid 12) := box12806_11_gram0_rightRows.map Grid.ofRows
private theorem box12806_11_gram0_right_eq : splitChild? row12806Orientation.signs box12806_11_gram0_run0 0 0 3 11 (-116858542213403) true = box12806_11_gram0_right := by decide +kernel

private theorem box12806_11_gram1_run : box12806_11_gram0_left.bind (run row12806Orientation.signs 0 0x0) = box12806_11_gram0_left :=
  run_from_zero row12806Orientation.signs 0 box12806_11_gram0_left

private def box12806_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_11_gram0_left 0 0 3 4 (113624103092562) false).map Grid.toRows)
private def box12806_11_gram1_left : Option (Grid 12) := box12806_11_gram1_leftRows.map Grid.ofRows
private theorem box12806_11_gram1_left_eq : splitChild? row12806Orientation.signs box12806_11_gram0_left 0 0 3 4 (113624103092562) false = box12806_11_gram1_left := by decide +kernel

private def box12806_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_11_gram0_left 0 0 3 4 (113624103092562) true).map Grid.toRows)
private def box12806_11_gram1_right : Option (Grid 12) := box12806_11_gram1_rightRows.map Grid.ofRows
private theorem box12806_11_gram1_right_eq : splitChild? row12806Orientation.signs box12806_11_gram0_left 0 0 3 4 (113624103092562) true = box12806_11_gram1_right := by decide +kernel

private theorem box12806_11_gram2_run : box12806_11_gram1_left.bind (run row12806Orientation.signs 0 0x0) = box12806_11_gram1_left :=
  run_from_zero row12806Orientation.signs 0 box12806_11_gram1_left

private def box12806_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_11_gram1_left 0 0 3 11 (-162539828117555) false).map Grid.toRows)
private def box12806_11_gram2_left : Option (Grid 12) := box12806_11_gram2_leftRows.map Grid.ofRows
private theorem box12806_11_gram2_left_eq : splitChild? row12806Orientation.signs box12806_11_gram1_left 0 0 3 11 (-162539828117555) false = box12806_11_gram2_left := by decide +kernel

private def box12806_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_11_gram1_left 0 0 3 11 (-162539828117555) true).map Grid.toRows)
private def box12806_11_gram2_right : Option (Grid 12) := box12806_11_gram2_rightRows.map Grid.ofRows
private theorem box12806_11_gram2_right_eq : splitChild? row12806Orientation.signs box12806_11_gram1_left 0 0 3 11 (-162539828117555) true = box12806_11_gram2_right := by decide +kernel

private def box12806_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_11_gram2_left.bind (run row12806Orientation.signs 3 0x708387b3b783))).map Grid.toRows)
private def box12806_11_gram3_run0 : Option (Grid 12) := box12806_11_gram3_run0Rows.map Grid.ofRows
private theorem box12806_11_gram3_run0_eq : (box12806_11_gram2_left.bind (run row12806Orientation.signs 3 0x708387b3b783)) = box12806_11_gram3_run0 := by decide +kernel

private theorem box12806_11_gram3_run : box12806_11_gram2_left.bind (run row12806Orientation.signs 3 0x708387b3b783) = box12806_11_gram3_run0 :=
  box12806_11_gram3_run0_eq

private def box12806_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_11_gram3_run0 0 0 3 4 (69560036748830) false).map Grid.toRows)
private def box12806_11_gram3_left : Option (Grid 12) := box12806_11_gram3_leftRows.map Grid.ofRows
private theorem box12806_11_gram3_left_eq : splitChild? row12806Orientation.signs box12806_11_gram3_run0 0 0 3 4 (69560036748830) false = box12806_11_gram3_left := by decide +kernel

private def box12806_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_11_gram3_run0 0 0 3 4 (69560036748830) true).map Grid.toRows)
private def box12806_11_gram3_right : Option (Grid 12) := box12806_11_gram3_rightRows.map Grid.ofRows
private theorem box12806_11_gram3_right_eq : splitChild? row12806Orientation.signs box12806_11_gram3_run0 0 0 3 4 (69560036748830) true = box12806_11_gram3_right := by decide +kernel

private theorem box12806_11_gram4_run : box12806_11_gram3_left.bind (run row12806Orientation.signs 0 0x0) = box12806_11_gram3_left :=
  run_from_zero row12806Orientation.signs 0 box12806_11_gram3_left

private def box12806_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_11_gram3_left 0 0 3 11 (-185380471069631) false).map Grid.toRows)
private def box12806_11_gram4_left : Option (Grid 12) := box12806_11_gram4_leftRows.map Grid.ofRows
private theorem box12806_11_gram4_left_eq : splitChild? row12806Orientation.signs box12806_11_gram3_left 0 0 3 11 (-185380471069631) false = box12806_11_gram4_left := by decide +kernel

private def box12806_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_11_gram3_left 0 0 3 11 (-185380471069631) true).map Grid.toRows)
private def box12806_11_gram4_right : Option (Grid 12) := box12806_11_gram4_rightRows.map Grid.ofRows
private theorem box12806_11_gram4_right_eq : splitChild? row12806Orientation.signs box12806_11_gram3_left 0 0 3 11 (-185380471069631) true = box12806_11_gram4_right := by decide +kernel

private def box12806_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_11_gram4_left.bind (run row12806Orientation.signs 7 0x7083b07374ba74b587b384b3b783))).map Grid.toRows)
private def box12806_11_gram5_run0 : Option (Grid 12) := box12806_11_gram5_run0Rows.map Grid.ofRows
private theorem box12806_11_gram5_run0_eq : (box12806_11_gram4_left.bind (run row12806Orientation.signs 7 0x7083b07374ba74b587b384b3b783)) = box12806_11_gram5_run0 := by decide +kernel

private theorem box12806_11_gram5_run : box12806_11_gram4_left.bind (run row12806Orientation.signs 7 0x7083b07374ba74b587b384b3b783) = box12806_11_gram5_run0 :=
  box12806_11_gram5_run0_eq

private def box12806_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_11_gram5_run0 0 0 3 4 (47528003576964) false).map Grid.toRows)
private def box12806_11_gram5_left : Option (Grid 12) := box12806_11_gram5_leftRows.map Grid.ofRows
private theorem box12806_11_gram5_left_eq : splitChild? row12806Orientation.signs box12806_11_gram5_run0 0 0 3 4 (47528003576964) false = box12806_11_gram5_left := by decide +kernel

private def box12806_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_11_gram5_run0 0 0 3 4 (47528003576964) true).map Grid.toRows)
private def box12806_11_gram5_right : Option (Grid 12) := box12806_11_gram5_rightRows.map Grid.ofRows
private theorem box12806_11_gram5_right_eq : splitChild? row12806Orientation.signs box12806_11_gram5_run0 0 0 3 4 (47528003576964) true = box12806_11_gram5_right := by decide +kernel

private def box12806_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_11_gram5_left.bind (run row12806Orientation.signs 25 0xb084b0838471803184b781b7b087b17575b471b4517487b374b1b741743071b451b470b4b174b1834073b7438143b0434031))).map Grid.toRows)
private def box12806_11_gram6_run0 : Option (Grid 12) := box12806_11_gram6_run0Rows.map Grid.ofRows
private theorem box12806_11_gram6_run0_eq : (box12806_11_gram5_left.bind (run row12806Orientation.signs 25 0xb084b0838471803184b781b7b087b17575b471b4517487b374b1b741743071b451b470b4b174b1834073b7438143b0434031)) = box12806_11_gram6_run0 := by decide +kernel

private theorem box12806_11_gram6_run : box12806_11_gram5_left.bind (run row12806Orientation.signs 25 0xb084b0838471803184b781b7b087b17575b471b4517487b374b1b741743071b451b470b4b174b1834073b7438143b0434031) = box12806_11_gram6_run0 :=
  box12806_11_gram6_run0_eq

def box12806_11_gram6 : Tree 12 := .close 25 0xb084b0838471803184b781b7b087b17575b471b4517487b374b1b741743071b451b470b4b174b1834073b7438143b0434031
private theorem box12806_11_gram6_checked : box12806_11_gram6.checkToFrom row12806Orientation.signs (fun _ => false) box12806_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box12806_11_gram6_run (by decide +kernel)

private def box12806_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_11_gram5_right.bind (run row12806Orientation.signs 4 0x7043403143204031))).map Grid.toRows)
private def box12806_11_gram7_run0 : Option (Grid 12) := box12806_11_gram7_run0Rows.map Grid.ofRows
private theorem box12806_11_gram7_run0_eq : (box12806_11_gram5_right.bind (run row12806Orientation.signs 4 0x7043403143204031)) = box12806_11_gram7_run0 := by decide +kernel

private theorem box12806_11_gram7_run : box12806_11_gram5_right.bind (run row12806Orientation.signs 4 0x7043403143204031) = box12806_11_gram7_run0 :=
  box12806_11_gram7_run0_eq

def box12806_11_gram7 : Tree 12 := .close 4 0x7043403143204031
private theorem box12806_11_gram7_checked : box12806_11_gram7.checkToFrom row12806Orientation.signs (fun _ => false) box12806_11_gram5_right = true :=
  Tree.checkToFrom_close_eq box12806_11_gram7_run (by decide +kernel)

def box12806_11_gram5 : Tree 12 := .split 7 0x7083b07374ba74b587b384b3b783 3 4 (47528003576964) box12806_11_gram6 box12806_11_gram7
private theorem box12806_11_gram5_checked : box12806_11_gram5.checkToFrom row12806Orientation.signs (fun _ => false) box12806_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box12806_11_gram5_run box12806_11_gram5_left_eq box12806_11_gram5_right_eq box12806_11_gram6_checked box12806_11_gram7_checked

private def box12806_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_11_gram4_right.bind (run row12806Orientation.signs 10 0x51bab183814353ba93b8a3b453b484b3b783b073))).map Grid.toRows)
private def box12806_11_gram8_run0 : Option (Grid 12) := box12806_11_gram8_run0Rows.map Grid.ofRows
private theorem box12806_11_gram8_run0_eq : (box12806_11_gram4_right.bind (run row12806Orientation.signs 10 0x51bab183814353ba93b8a3b453b484b3b783b073)) = box12806_11_gram8_run0 := by decide +kernel

private theorem box12806_11_gram8_run : box12806_11_gram4_right.bind (run row12806Orientation.signs 10 0x51bab183814353ba93b8a3b453b484b3b783b073) = box12806_11_gram8_run0 :=
  box12806_11_gram8_run0_eq

private def box12806_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_11_gram8_run0 0 0 3 4 (47528003576964) false).map Grid.toRows)
private def box12806_11_gram8_left : Option (Grid 12) := box12806_11_gram8_leftRows.map Grid.ofRows
private theorem box12806_11_gram8_left_eq : splitChild? row12806Orientation.signs box12806_11_gram8_run0 0 0 3 4 (47528003576964) false = box12806_11_gram8_left := by decide +kernel

private def box12806_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_11_gram8_run0 0 0 3 4 (47528003576964) true).map Grid.toRows)
private def box12806_11_gram8_right : Option (Grid 12) := box12806_11_gram8_rightRows.map Grid.ofRows
private theorem box12806_11_gram8_right_eq : splitChild? row12806Orientation.signs box12806_11_gram8_run0 0 0 3 4 (47528003576964) true = box12806_11_gram8_right := by decide +kernel

private def box12806_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_11_gram8_left.bind (run row12806Orientation.signs 32 0x93549563653293b86375b983b943653293b8937563759765b9436532324075ba93b8b98563754253b9436532b7a1324093856375a15442536532324075ba85b742b551b487b3b173b7a1b2a121a075ba42baa154a0738543a043659270b1b7a1b2a163a7a3b453b451b4a354b183b1438143b0434031))).map Grid.toRows)
private def box12806_11_gram9_run0 : Option (Grid 12) := box12806_11_gram9_run0Rows.map Grid.ofRows
private theorem box12806_11_gram9_run0_eq : (box12806_11_gram8_left.bind (run row12806Orientation.signs 32 0x93549563653293b86375b983b943653293b8937563759765b9436532324075ba93b8b98563754253b9436532b7a1324093856375a15442536532324075ba85b742b551b487b3b173b7a1b2a121a075ba42baa154a0738543a043659270b1b7a1b2a163a7a3b453b451b4a354b183b1438143b0434031)) = box12806_11_gram9_run0 := by decide +kernel

private def box12806_11_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_11_gram9_run0.bind (run row12806Orientation.signs 27 0x93549563653293b86375b983b943653293b8937563759765b9436532324075ba93b8b98563754253b9436532b7a1324093856375a154))).map Grid.toRows)
private def box12806_11_gram9_run32 : Option (Grid 12) := box12806_11_gram9_run32Rows.map Grid.ofRows
private theorem box12806_11_gram9_run32_eq : (box12806_11_gram9_run0.bind (run row12806Orientation.signs 27 0x93549563653293b86375b983b943653293b8937563759765b9436532324075ba93b8b98563754253b9436532b7a1324093856375a154)) = box12806_11_gram9_run32 := by decide +kernel

private theorem box12806_11_gram9_run : box12806_11_gram8_left.bind (run row12806Orientation.signs 59 0x93549563653293b86375b983b943653293b8937563759765b9436532324075ba93b8b98563754253b9436532b7a1324093856375a15442536532324075ba85b742b551b487b3b173b7a1b2a121a075ba42baa154a0738543a043659270b1b7a1b2a163a7a3b453b451b4a354b183b1438143b0434031) = box12806_11_gram9_run32 :=
  run_from_eq row12806Orientation.signs 32 27 0x93549563653293b86375b983b943653293b8937563759765b9436532324075ba93b8b98563754253b9436532b7a1324093856375a15442536532324075ba85b742b551b487b3b173b7a1b2a121a075ba42baa154a0738543a043659270b1b7a1b2a163a7a3b453b451b4a354b183b1438143b0434031 box12806_11_gram9_run0_eq (box12806_11_gram9_run32_eq)

def box12806_11_gram9 : Tree 12 := .close 59 0x93549563653293b86375b983b943653293b8937563759765b9436532324075ba93b8b98563754253b9436532b7a1324093856375a15442536532324075ba85b742b551b487b3b173b7a1b2a121a075ba42baa154a0738543a043659270b1b7a1b2a163a7a3b453b451b4a354b183b1438143b0434031
private theorem box12806_11_gram9_checked : box12806_11_gram9.checkToFrom row12806Orientation.signs (fun _ => false) box12806_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box12806_11_gram9_run (by decide +kernel)

private def box12806_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_11_gram8_right.bind (run row12806Orientation.signs 4 0x4320403143204031))).map Grid.toRows)
private def box12806_11_gram10_run0 : Option (Grid 12) := box12806_11_gram10_run0Rows.map Grid.ofRows
private theorem box12806_11_gram10_run0_eq : (box12806_11_gram8_right.bind (run row12806Orientation.signs 4 0x4320403143204031)) = box12806_11_gram10_run0 := by decide +kernel

private theorem box12806_11_gram10_run : box12806_11_gram8_right.bind (run row12806Orientation.signs 4 0x4320403143204031) = box12806_11_gram10_run0 :=
  box12806_11_gram10_run0_eq

def box12806_11_gram10 : Tree 12 := .close 4 0x4320403143204031
private theorem box12806_11_gram10_checked : box12806_11_gram10.checkToFrom row12806Orientation.signs (fun _ => false) box12806_11_gram8_right = true :=
  Tree.checkToFrom_close_eq box12806_11_gram10_run (by decide +kernel)

def box12806_11_gram8 : Tree 12 := .split 10 0x51bab183814353ba93b8a3b453b484b3b783b073 3 4 (47528003576964) box12806_11_gram9 box12806_11_gram10
private theorem box12806_11_gram8_checked : box12806_11_gram8.checkToFrom row12806Orientation.signs (fun _ => false) box12806_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box12806_11_gram8_run box12806_11_gram8_left_eq box12806_11_gram8_right_eq box12806_11_gram9_checked box12806_11_gram10_checked

def box12806_11_gram4 : Tree 12 := .split 0 0x0 3 11 (-185380471069631) box12806_11_gram5 box12806_11_gram8
private theorem box12806_11_gram4_checked : box12806_11_gram4.checkToFrom row12806Orientation.signs (fun _ => false) box12806_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box12806_11_gram4_run box12806_11_gram4_left_eq box12806_11_gram4_right_eq box12806_11_gram5_checked box12806_11_gram8_checked

private def box12806_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_11_gram3_right.bind (run row12806Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12806_11_gram11_run0 : Option (Grid 12) := box12806_11_gram11_run0Rows.map Grid.ofRows
private theorem box12806_11_gram11_run0_eq : (box12806_11_gram3_right.bind (run row12806Orientation.signs 2 0x43204031)) = box12806_11_gram11_run0 := by decide +kernel

private theorem box12806_11_gram11_run : box12806_11_gram3_right.bind (run row12806Orientation.signs 2 0x43204031) = box12806_11_gram11_run0 :=
  box12806_11_gram11_run0_eq

def box12806_11_gram11 : Tree 12 := .close 2 0x43204031
private theorem box12806_11_gram11_checked : box12806_11_gram11.checkToFrom row12806Orientation.signs (fun _ => false) box12806_11_gram3_right = true :=
  Tree.checkToFrom_close_eq box12806_11_gram11_run (by decide +kernel)

def box12806_11_gram3 : Tree 12 := .split 3 0x708387b3b783 3 4 (69560036748830) box12806_11_gram4 box12806_11_gram11
private theorem box12806_11_gram3_checked : box12806_11_gram3.checkToFrom row12806Orientation.signs (fun _ => false) box12806_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box12806_11_gram3_run box12806_11_gram3_left_eq box12806_11_gram3_right_eq box12806_11_gram4_checked box12806_11_gram11_checked

private theorem box12806_11_gram12_run : box12806_11_gram2_right.bind (run row12806Orientation.signs 0 0x0) = box12806_11_gram2_right :=
  run_from_zero row12806Orientation.signs 0 box12806_11_gram2_right

private def box12806_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_11_gram2_right 0 0 3 4 (69560036748830) false).map Grid.toRows)
private def box12806_11_gram12_left : Option (Grid 12) := box12806_11_gram12_leftRows.map Grid.ofRows
private theorem box12806_11_gram12_left_eq : splitChild? row12806Orientation.signs box12806_11_gram2_right 0 0 3 4 (69560036748830) false = box12806_11_gram12_left := by decide +kernel

private def box12806_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_11_gram2_right 0 0 3 4 (69560036748830) true).map Grid.toRows)
private def box12806_11_gram12_right : Option (Grid 12) := box12806_11_gram12_rightRows.map Grid.ofRows
private theorem box12806_11_gram12_right_eq : splitChild? row12806Orientation.signs box12806_11_gram2_right 0 0 3 4 (69560036748830) true = box12806_11_gram12_right := by decide +kernel

private def box12806_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_11_gram12_left.bind (run row12806Orientation.signs 5 0x814353baa3b484b34031))).map Grid.toRows)
private def box12806_11_gram13_run0 : Option (Grid 12) := box12806_11_gram13_run0Rows.map Grid.ofRows
private theorem box12806_11_gram13_run0_eq : (box12806_11_gram12_left.bind (run row12806Orientation.signs 5 0x814353baa3b484b34031)) = box12806_11_gram13_run0 := by decide +kernel

private theorem box12806_11_gram13_run : box12806_11_gram12_left.bind (run row12806Orientation.signs 5 0x814353baa3b484b34031) = box12806_11_gram13_run0 :=
  box12806_11_gram13_run0_eq

private def box12806_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_11_gram13_run0 0 0 3 11 (-139699185165479) false).map Grid.toRows)
private def box12806_11_gram13_left : Option (Grid 12) := box12806_11_gram13_leftRows.map Grid.ofRows
private theorem box12806_11_gram13_left_eq : splitChild? row12806Orientation.signs box12806_11_gram13_run0 0 0 3 11 (-139699185165479) false = box12806_11_gram13_left := by decide +kernel

private def box12806_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_11_gram13_run0 0 0 3 11 (-139699185165479) true).map Grid.toRows)
private def box12806_11_gram13_right : Option (Grid 12) := box12806_11_gram13_rightRows.map Grid.ofRows
private theorem box12806_11_gram13_right_eq : splitChild? row12806Orientation.signs box12806_11_gram13_run0 0 0 3 11 (-139699185165479) true = box12806_11_gram13_right := by decide +kernel

private def box12806_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_11_gram13_left.bind (run row12806Orientation.signs 19 0x4253324021b4b18381734253b243324087b34253324042b542bab7a1b2a1b183814353b484b3))).map Grid.toRows)
private def box12806_11_gram14_run0 : Option (Grid 12) := box12806_11_gram14_run0Rows.map Grid.ofRows
private theorem box12806_11_gram14_run0_eq : (box12806_11_gram13_left.bind (run row12806Orientation.signs 19 0x4253324021b4b18381734253b243324087b34253324042b542bab7a1b2a1b183814353b484b3)) = box12806_11_gram14_run0 := by decide +kernel

private theorem box12806_11_gram14_run : box12806_11_gram13_left.bind (run row12806Orientation.signs 19 0x4253324021b4b18381734253b243324087b34253324042b542bab7a1b2a1b183814353b484b3) = box12806_11_gram14_run0 :=
  box12806_11_gram14_run0_eq

private def box12806_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_11_gram14_run0 0 0 3 4 (47528003576964) false).map Grid.toRows)
private def box12806_11_gram14_left : Option (Grid 12) := box12806_11_gram14_leftRows.map Grid.ofRows
private theorem box12806_11_gram14_left_eq : splitChild? row12806Orientation.signs box12806_11_gram14_run0 0 0 3 4 (47528003576964) false = box12806_11_gram14_left := by decide +kernel

private def box12806_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_11_gram14_run0 0 0 3 4 (47528003576964) true).map Grid.toRows)
private def box12806_11_gram14_right : Option (Grid 12) := box12806_11_gram14_rightRows.map Grid.ofRows
private theorem box12806_11_gram14_right_eq : splitChild? row12806Orientation.signs box12806_11_gram14_run0 0 0 3 4 (47528003576964) true = box12806_11_gram14_right := by decide +kernel

private def box12806_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_11_gram14_left.bind (run row12806Orientation.signs 20 0x21a7729697539543924393b8b94393b8b943938521b493848453425385433240213053b484b34031))).map Grid.toRows)
private def box12806_11_gram15_run0 : Option (Grid 12) := box12806_11_gram15_run0Rows.map Grid.ofRows
private theorem box12806_11_gram15_run0_eq : (box12806_11_gram14_left.bind (run row12806Orientation.signs 20 0x21a7729697539543924393b8b94393b8b943938521b493848453425385433240213053b484b34031)) = box12806_11_gram15_run0 := by decide +kernel

private theorem box12806_11_gram15_run : box12806_11_gram14_left.bind (run row12806Orientation.signs 20 0x21a7729697539543924393b8b94393b8b943938521b493848453425385433240213053b484b34031) = box12806_11_gram15_run0 :=
  box12806_11_gram15_run0_eq

def box12806_11_gram15 : Tree 12 := .close 20 0x21a7729697539543924393b8b94393b8b943938521b493848453425385433240213053b484b34031
private theorem box12806_11_gram15_checked : box12806_11_gram15.checkToFrom row12806Orientation.signs (fun _ => false) box12806_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box12806_11_gram15_run (by decide +kernel)

private def box12806_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_11_gram14_right.bind (run row12806Orientation.signs 22 0xa0737053a3425342a0427042504232417231423140317430213043203210a2b5b24321433241a04140312130))).map Grid.toRows)
private def box12806_11_gram16_run0 : Option (Grid 12) := box12806_11_gram16_run0Rows.map Grid.ofRows
private theorem box12806_11_gram16_run0_eq : (box12806_11_gram14_right.bind (run row12806Orientation.signs 22 0xa0737053a3425342a0427042504232417231423140317430213043203210a2b5b24321433241a04140312130)) = box12806_11_gram16_run0 := by decide +kernel

private theorem box12806_11_gram16_run : box12806_11_gram14_right.bind (run row12806Orientation.signs 22 0xa0737053a3425342a0427042504232417231423140317430213043203210a2b5b24321433241a04140312130) = box12806_11_gram16_run0 :=
  box12806_11_gram16_run0_eq

def box12806_11_gram16 : Tree 12 := .close 22 0xa0737053a3425342a0427042504232417231423140317430213043203210a2b5b24321433241a04140312130
private theorem box12806_11_gram16_checked : box12806_11_gram16.checkToFrom row12806Orientation.signs (fun _ => false) box12806_11_gram14_right = true :=
  Tree.checkToFrom_close_eq box12806_11_gram16_run (by decide +kernel)

def box12806_11_gram14 : Tree 12 := .split 19 0x4253324021b4b18381734253b243324087b34253324042b542bab7a1b2a1b183814353b484b3 3 4 (47528003576964) box12806_11_gram15 box12806_11_gram16
private theorem box12806_11_gram14_checked : box12806_11_gram14.checkToFrom row12806Orientation.signs (fun _ => false) box12806_11_gram13_left = true :=
  Tree.checkToFrom_split_eq box12806_11_gram14_run box12806_11_gram14_left_eq box12806_11_gram14_right_eq box12806_11_gram15_checked box12806_11_gram16_checked

private def box12806_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_11_gram13_right.bind (run row12806Orientation.signs 32 0x312032b421b4b18343212130321032b421b481b3b1424321213032b44321213042b532b421b4b1838173b243324042b587b3b243b7a132404253321042ba215451b4b1838143b2a151ba53b484b3b183))).map Grid.toRows)
private def box12806_11_gram17_run0 : Option (Grid 12) := box12806_11_gram17_run0Rows.map Grid.ofRows
private theorem box12806_11_gram17_run0_eq : (box12806_11_gram13_right.bind (run row12806Orientation.signs 32 0x312032b421b4b18343212130321032b421b481b3b1424321213032b44321213042b532b421b4b1838173b243324042b587b3b243b7a132404253321042ba215451b4b1838143b2a151ba53b484b3b183)) = box12806_11_gram17_run0 := by decide +kernel

private def box12806_11_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_11_gram17_run0.bind (run row12806Orientation.signs 8 0x312032b421b4b18343212130321032b4))).map Grid.toRows)
private def box12806_11_gram17_run32 : Option (Grid 12) := box12806_11_gram17_run32Rows.map Grid.ofRows
private theorem box12806_11_gram17_run32_eq : (box12806_11_gram17_run0.bind (run row12806Orientation.signs 8 0x312032b421b4b18343212130321032b4)) = box12806_11_gram17_run32 := by decide +kernel

private theorem box12806_11_gram17_run : box12806_11_gram13_right.bind (run row12806Orientation.signs 40 0x312032b421b4b18343212130321032b421b481b3b1424321213032b44321213042b532b421b4b1838173b243324042b587b3b243b7a132404253321042ba215451b4b1838143b2a151ba53b484b3b183) = box12806_11_gram17_run32 :=
  run_from_eq row12806Orientation.signs 32 8 0x312032b421b4b18343212130321032b421b481b3b1424321213032b44321213042b532b421b4b1838173b243324042b587b3b243b7a132404253321042ba215451b4b1838143b2a151ba53b484b3b183 box12806_11_gram17_run0_eq (box12806_11_gram17_run32_eq)

def box12806_11_gram17 : Tree 12 := .close 40 0x312032b421b4b18343212130321032b421b481b3b1424321213032b44321213042b532b421b4b1838173b243324042b587b3b243b7a132404253321042ba215451b4b1838143b2a151ba53b484b3b183
private theorem box12806_11_gram17_checked : box12806_11_gram17.checkToFrom row12806Orientation.signs (fun _ => false) box12806_11_gram13_right = true :=
  Tree.checkToFrom_close_eq box12806_11_gram17_run (by decide +kernel)

def box12806_11_gram13 : Tree 12 := .split 5 0x814353baa3b484b34031 3 11 (-139699185165479) box12806_11_gram14 box12806_11_gram17
private theorem box12806_11_gram13_checked : box12806_11_gram13.checkToFrom row12806Orientation.signs (fun _ => false) box12806_11_gram12_left = true :=
  Tree.checkToFrom_split_eq box12806_11_gram13_run box12806_11_gram13_left_eq box12806_11_gram13_right_eq box12806_11_gram14_checked box12806_11_gram17_checked

private def box12806_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_11_gram12_right.bind (run row12806Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12806_11_gram18_run0 : Option (Grid 12) := box12806_11_gram18_run0Rows.map Grid.ofRows
private theorem box12806_11_gram18_run0_eq : (box12806_11_gram12_right.bind (run row12806Orientation.signs 2 0x43204031)) = box12806_11_gram18_run0 := by decide +kernel

private theorem box12806_11_gram18_run : box12806_11_gram12_right.bind (run row12806Orientation.signs 2 0x43204031) = box12806_11_gram18_run0 :=
  box12806_11_gram18_run0_eq

def box12806_11_gram18 : Tree 12 := .close 2 0x43204031
private theorem box12806_11_gram18_checked : box12806_11_gram18.checkToFrom row12806Orientation.signs (fun _ => false) box12806_11_gram12_right = true :=
  Tree.checkToFrom_close_eq box12806_11_gram18_run (by decide +kernel)

def box12806_11_gram12 : Tree 12 := .split 0 0x0 3 4 (69560036748830) box12806_11_gram13 box12806_11_gram18
private theorem box12806_11_gram12_checked : box12806_11_gram12.checkToFrom row12806Orientation.signs (fun _ => false) box12806_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box12806_11_gram12_run box12806_11_gram12_left_eq box12806_11_gram12_right_eq box12806_11_gram13_checked box12806_11_gram18_checked

def box12806_11_gram2 : Tree 12 := .split 0 0x0 3 11 (-162539828117555) box12806_11_gram3 box12806_11_gram12
private theorem box12806_11_gram2_checked : box12806_11_gram2.checkToFrom row12806Orientation.signs (fun _ => false) box12806_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box12806_11_gram2_run box12806_11_gram2_left_eq box12806_11_gram2_right_eq box12806_11_gram3_checked box12806_11_gram12_checked

private def box12806_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_11_gram1_right.bind (run row12806Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12806_11_gram19_run0 : Option (Grid 12) := box12806_11_gram19_run0Rows.map Grid.ofRows
private theorem box12806_11_gram19_run0_eq : (box12806_11_gram1_right.bind (run row12806Orientation.signs 1 0x3041)) = box12806_11_gram19_run0 := by decide +kernel

private theorem box12806_11_gram19_run : box12806_11_gram1_right.bind (run row12806Orientation.signs 1 0x3041) = box12806_11_gram19_run0 :=
  box12806_11_gram19_run0_eq

def box12806_11_gram19 : Tree 12 := .close 1 0x3041
private theorem box12806_11_gram19_checked : box12806_11_gram19.checkToFrom row12806Orientation.signs (fun _ => false) box12806_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box12806_11_gram19_run (by decide +kernel)

def box12806_11_gram1 : Tree 12 := .split 0 0x0 3 4 (113624103092562) box12806_11_gram2 box12806_11_gram19
private theorem box12806_11_gram1_checked : box12806_11_gram1.checkToFrom row12806Orientation.signs (fun _ => false) box12806_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box12806_11_gram1_run box12806_11_gram1_left_eq box12806_11_gram1_right_eq box12806_11_gram2_checked box12806_11_gram19_checked

private def box12806_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_11_gram0_right.bind (run row12806Orientation.signs 1 0xb083))).map Grid.toRows)
private def box12806_11_gram20_run0 : Option (Grid 12) := box12806_11_gram20_run0Rows.map Grid.ofRows
private theorem box12806_11_gram20_run0_eq : (box12806_11_gram0_right.bind (run row12806Orientation.signs 1 0xb083)) = box12806_11_gram20_run0 := by decide +kernel

private theorem box12806_11_gram20_run : box12806_11_gram0_right.bind (run row12806Orientation.signs 1 0xb083) = box12806_11_gram20_run0 :=
  box12806_11_gram20_run0_eq

private def box12806_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_11_gram20_run0 0 0 3 4 (108609923435078) false).map Grid.toRows)
private def box12806_11_gram20_left : Option (Grid 12) := box12806_11_gram20_leftRows.map Grid.ofRows
private theorem box12806_11_gram20_left_eq : splitChild? row12806Orientation.signs box12806_11_gram20_run0 0 0 3 4 (108609923435078) false = box12806_11_gram20_left := by decide +kernel

private def box12806_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_11_gram20_run0 0 0 3 4 (108609923435078) true).map Grid.toRows)
private def box12806_11_gram20_right : Option (Grid 12) := box12806_11_gram20_rightRows.map Grid.ofRows
private theorem box12806_11_gram20_right_eq : splitChild? row12806Orientation.signs box12806_11_gram20_run0 0 0 3 4 (108609923435078) true = box12806_11_gram20_right := by decide +kernel

private theorem box12806_11_gram21_run : box12806_11_gram20_left.bind (run row12806Orientation.signs 0 0x0) = box12806_11_gram20_left :=
  run_from_zero row12806Orientation.signs 0 box12806_11_gram20_left

private def box12806_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_11_gram20_left 0 0 3 11 (-71177256309251) false).map Grid.toRows)
private def box12806_11_gram21_left : Option (Grid 12) := box12806_11_gram21_leftRows.map Grid.ofRows
private theorem box12806_11_gram21_left_eq : splitChild? row12806Orientation.signs box12806_11_gram20_left 0 0 3 11 (-71177256309251) false = box12806_11_gram21_left := by decide +kernel

private def box12806_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_11_gram20_left 0 0 3 11 (-71177256309251) true).map Grid.toRows)
private def box12806_11_gram21_right : Option (Grid 12) := box12806_11_gram21_rightRows.map Grid.ofRows
private theorem box12806_11_gram21_right_eq : splitChild? row12806Orientation.signs box12806_11_gram20_left 0 0 3 11 (-71177256309251) true = box12806_11_gram21_right := by decide +kernel

private def box12806_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_11_gram21_left.bind (run row12806Orientation.signs 2 0x53baa3b4))).map Grid.toRows)
private def box12806_11_gram22_run0 : Option (Grid 12) := box12806_11_gram22_run0Rows.map Grid.ofRows
private theorem box12806_11_gram22_run0_eq : (box12806_11_gram21_left.bind (run row12806Orientation.signs 2 0x53baa3b4)) = box12806_11_gram22_run0 := by decide +kernel

private theorem box12806_11_gram22_run : box12806_11_gram21_left.bind (run row12806Orientation.signs 2 0x53baa3b4) = box12806_11_gram22_run0 :=
  box12806_11_gram22_run0_eq

private def box12806_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_11_gram22_run0 0 0 3 4 (67052946920088) false).map Grid.toRows)
private def box12806_11_gram22_left : Option (Grid 12) := box12806_11_gram22_leftRows.map Grid.ofRows
private theorem box12806_11_gram22_left_eq : splitChild? row12806Orientation.signs box12806_11_gram22_run0 0 0 3 4 (67052946920088) false = box12806_11_gram22_left := by decide +kernel

private def box12806_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_11_gram22_run0 0 0 3 4 (67052946920088) true).map Grid.toRows)
private def box12806_11_gram22_right : Option (Grid 12) := box12806_11_gram22_rightRows.map Grid.ofRows
private theorem box12806_11_gram22_right_eq : splitChild? row12806Orientation.signs box12806_11_gram22_run0 0 0 3 4 (67052946920088) true = box12806_11_gram22_right := by decide +kernel

private def box12806_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_11_gram22_left.bind (run row12806Orientation.signs 3 0x8143a0414031))).map Grid.toRows)
private def box12806_11_gram23_run0 : Option (Grid 12) := box12806_11_gram23_run0Rows.map Grid.ofRows
private theorem box12806_11_gram23_run0_eq : (box12806_11_gram22_left.bind (run row12806Orientation.signs 3 0x8143a0414031)) = box12806_11_gram23_run0 := by decide +kernel

private theorem box12806_11_gram23_run : box12806_11_gram22_left.bind (run row12806Orientation.signs 3 0x8143a0414031) = box12806_11_gram23_run0 :=
  box12806_11_gram23_run0_eq

private def box12806_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_11_gram23_run0 0 0 3 11 (-94017899261327) false).map Grid.toRows)
private def box12806_11_gram23_left : Option (Grid 12) := box12806_11_gram23_leftRows.map Grid.ofRows
private theorem box12806_11_gram23_left_eq : splitChild? row12806Orientation.signs box12806_11_gram23_run0 0 0 3 11 (-94017899261327) false = box12806_11_gram23_left := by decide +kernel

private def box12806_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_11_gram23_run0 0 0 3 11 (-94017899261327) true).map Grid.toRows)
private def box12806_11_gram23_right : Option (Grid 12) := box12806_11_gram23_rightRows.map Grid.ofRows
private theorem box12806_11_gram23_right_eq : splitChild? row12806Orientation.signs box12806_11_gram23_run0 0 0 3 11 (-94017899261327) true = box12806_11_gram23_right := by decide +kernel

private def box12806_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_11_gram23_left.bind (run row12806Orientation.signs 28 0x10b3b183b342b142b04242b1b2414031324021304320321032b421b44253b243321042ba2154b04351b4b1838143b2a151ba53b484b3b183))).map Grid.toRows)
private def box12806_11_gram24_run0 : Option (Grid 12) := box12806_11_gram24_run0Rows.map Grid.ofRows
private theorem box12806_11_gram24_run0_eq : (box12806_11_gram23_left.bind (run row12806Orientation.signs 28 0x10b3b183b342b142b04242b1b2414031324021304320321032b421b44253b243321042ba2154b04351b4b1838143b2a151ba53b484b3b183)) = box12806_11_gram24_run0 := by decide +kernel

private theorem box12806_11_gram24_run : box12806_11_gram23_left.bind (run row12806Orientation.signs 28 0x10b3b183b342b142b04242b1b2414031324021304320321032b421b44253b243321042ba2154b04351b4b1838143b2a151ba53b484b3b183) = box12806_11_gram24_run0 :=
  box12806_11_gram24_run0_eq

def box12806_11_gram24 : Tree 12 := .close 28 0x10b3b183b342b142b04242b1b2414031324021304320321032b421b44253b243321042ba2154b04351b4b1838143b2a151ba53b484b3b183
private theorem box12806_11_gram24_checked : box12806_11_gram24.checkToFrom row12806Orientation.signs (fun _ => false) box12806_11_gram23_left = true :=
  Tree.checkToFrom_close_eq box12806_11_gram24_run (by decide +kernel)

private def box12806_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_11_gram23_right.bind (run row12806Orientation.signs 16 0x312032b421b44253b243324042b542bab2a121a0a0b4b1838143b04353b484b3))).map Grid.toRows)
private def box12806_11_gram25_run0 : Option (Grid 12) := box12806_11_gram25_run0Rows.map Grid.ofRows
private theorem box12806_11_gram25_run0_eq : (box12806_11_gram23_right.bind (run row12806Orientation.signs 16 0x312032b421b44253b243324042b542bab2a121a0a0b4b1838143b04353b484b3)) = box12806_11_gram25_run0 := by decide +kernel

private theorem box12806_11_gram25_run : box12806_11_gram23_right.bind (run row12806Orientation.signs 16 0x312032b421b44253b243324042b542bab2a121a0a0b4b1838143b04353b484b3) = box12806_11_gram25_run0 :=
  box12806_11_gram25_run0_eq

def box12806_11_gram25 : Tree 12 := .close 16 0x312032b421b44253b243324042b542bab2a121a0a0b4b1838143b04353b484b3
private theorem box12806_11_gram25_checked : box12806_11_gram25.checkToFrom row12806Orientation.signs (fun _ => false) box12806_11_gram23_right = true :=
  Tree.checkToFrom_close_eq box12806_11_gram25_run (by decide +kernel)

def box12806_11_gram23 : Tree 12 := .split 3 0x8143a0414031 3 11 (-94017899261327) box12806_11_gram24 box12806_11_gram25
private theorem box12806_11_gram23_checked : box12806_11_gram23.checkToFrom row12806Orientation.signs (fun _ => false) box12806_11_gram22_left = true :=
  Tree.checkToFrom_split_eq box12806_11_gram23_run box12806_11_gram23_left_eq box12806_11_gram23_right_eq box12806_11_gram24_checked box12806_11_gram25_checked

private def box12806_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_11_gram22_right.bind (run row12806Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12806_11_gram26_run0 : Option (Grid 12) := box12806_11_gram26_run0Rows.map Grid.ofRows
private theorem box12806_11_gram26_run0_eq : (box12806_11_gram22_right.bind (run row12806Orientation.signs 2 0x43204031)) = box12806_11_gram26_run0 := by decide +kernel

private theorem box12806_11_gram26_run : box12806_11_gram22_right.bind (run row12806Orientation.signs 2 0x43204031) = box12806_11_gram26_run0 :=
  box12806_11_gram26_run0_eq

def box12806_11_gram26 : Tree 12 := .close 2 0x43204031
private theorem box12806_11_gram26_checked : box12806_11_gram26.checkToFrom row12806Orientation.signs (fun _ => false) box12806_11_gram22_right = true :=
  Tree.checkToFrom_close_eq box12806_11_gram26_run (by decide +kernel)

def box12806_11_gram22 : Tree 12 := .split 2 0x53baa3b4 3 4 (67052946920088) box12806_11_gram23 box12806_11_gram26
private theorem box12806_11_gram22_checked : box12806_11_gram22.checkToFrom row12806Orientation.signs (fun _ => false) box12806_11_gram21_left = true :=
  Tree.checkToFrom_split_eq box12806_11_gram22_run box12806_11_gram22_left_eq box12806_11_gram22_right_eq box12806_11_gram23_checked box12806_11_gram26_checked

private theorem box12806_11_gram27_run : box12806_11_gram21_right.bind (run row12806Orientation.signs 0 0x0) = box12806_11_gram21_right :=
  run_from_zero row12806Orientation.signs 0 box12806_11_gram21_right

private def box12806_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_11_gram21_right 0 0 3 4 (67052946920088) false).map Grid.toRows)
private def box12806_11_gram27_left : Option (Grid 12) := box12806_11_gram27_leftRows.map Grid.ofRows
private theorem box12806_11_gram27_left_eq : splitChild? row12806Orientation.signs box12806_11_gram21_right 0 0 3 4 (67052946920088) false = box12806_11_gram27_left := by decide +kernel

private def box12806_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_11_gram21_right 0 0 3 4 (67052946920088) true).map Grid.toRows)
private def box12806_11_gram27_right : Option (Grid 12) := box12806_11_gram27_rightRows.map Grid.ofRows
private theorem box12806_11_gram27_right_eq : splitChild? row12806Orientation.signs box12806_11_gram21_right 0 0 3 4 (67052946920088) true = box12806_11_gram27_right := by decide +kernel

private def box12806_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_11_gram27_left.bind (run row12806Orientation.signs 16 0xb432b240324042b5b243321042bab24321a042baa0b4b243b043b041a0414031))).map Grid.toRows)
private def box12806_11_gram28_run0 : Option (Grid 12) := box12806_11_gram28_run0Rows.map Grid.ofRows
private theorem box12806_11_gram28_run0_eq : (box12806_11_gram27_left.bind (run row12806Orientation.signs 16 0xb432b240324042b5b243321042bab24321a042baa0b4b243b043b041a0414031)) = box12806_11_gram28_run0 := by decide +kernel

private theorem box12806_11_gram28_run : box12806_11_gram27_left.bind (run row12806Orientation.signs 16 0xb432b240324042b5b243321042bab24321a042baa0b4b243b043b041a0414031) = box12806_11_gram28_run0 :=
  box12806_11_gram28_run0_eq

def box12806_11_gram28 : Tree 12 := .close 16 0xb432b240324042b5b243321042bab24321a042baa0b4b243b043b041a0414031
private theorem box12806_11_gram28_checked : box12806_11_gram28.checkToFrom row12806Orientation.signs (fun _ => false) box12806_11_gram27_left = true :=
  Tree.checkToFrom_close_eq box12806_11_gram28_run (by decide +kernel)

private def box12806_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_11_gram27_right.bind (run row12806Orientation.signs 4 0x10b4b143b0434031))).map Grid.toRows)
private def box12806_11_gram29_run0 : Option (Grid 12) := box12806_11_gram29_run0Rows.map Grid.ofRows
private theorem box12806_11_gram29_run0_eq : (box12806_11_gram27_right.bind (run row12806Orientation.signs 4 0x10b4b143b0434031)) = box12806_11_gram29_run0 := by decide +kernel

private theorem box12806_11_gram29_run : box12806_11_gram27_right.bind (run row12806Orientation.signs 4 0x10b4b143b0434031) = box12806_11_gram29_run0 :=
  box12806_11_gram29_run0_eq

def box12806_11_gram29 : Tree 12 := .close 4 0x10b4b143b0434031
private theorem box12806_11_gram29_checked : box12806_11_gram29.checkToFrom row12806Orientation.signs (fun _ => false) box12806_11_gram27_right = true :=
  Tree.checkToFrom_close_eq box12806_11_gram29_run (by decide +kernel)

def box12806_11_gram27 : Tree 12 := .split 0 0x0 3 4 (67052946920088) box12806_11_gram28 box12806_11_gram29
private theorem box12806_11_gram27_checked : box12806_11_gram27.checkToFrom row12806Orientation.signs (fun _ => false) box12806_11_gram21_right = true :=
  Tree.checkToFrom_split_eq box12806_11_gram27_run box12806_11_gram27_left_eq box12806_11_gram27_right_eq box12806_11_gram28_checked box12806_11_gram29_checked

def box12806_11_gram21 : Tree 12 := .split 0 0x0 3 11 (-71177256309251) box12806_11_gram22 box12806_11_gram27
private theorem box12806_11_gram21_checked : box12806_11_gram21.checkToFrom row12806Orientation.signs (fun _ => false) box12806_11_gram20_left = true :=
  Tree.checkToFrom_split_eq box12806_11_gram21_run box12806_11_gram21_left_eq box12806_11_gram21_right_eq box12806_11_gram22_checked box12806_11_gram27_checked

private def box12806_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_11_gram20_right.bind (run row12806Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12806_11_gram30_run0 : Option (Grid 12) := box12806_11_gram30_run0Rows.map Grid.ofRows
private theorem box12806_11_gram30_run0_eq : (box12806_11_gram20_right.bind (run row12806Orientation.signs 1 0x3041)) = box12806_11_gram30_run0 := by decide +kernel

private theorem box12806_11_gram30_run : box12806_11_gram20_right.bind (run row12806Orientation.signs 1 0x3041) = box12806_11_gram30_run0 :=
  box12806_11_gram30_run0_eq

def box12806_11_gram30 : Tree 12 := .close 1 0x3041
private theorem box12806_11_gram30_checked : box12806_11_gram30.checkToFrom row12806Orientation.signs (fun _ => false) box12806_11_gram20_right = true :=
  Tree.checkToFrom_close_eq box12806_11_gram30_run (by decide +kernel)

def box12806_11_gram20 : Tree 12 := .split 1 0xb083 3 4 (108609923435078) box12806_11_gram21 box12806_11_gram30
private theorem box12806_11_gram20_checked : box12806_11_gram20.checkToFrom row12806Orientation.signs (fun _ => false) box12806_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box12806_11_gram20_run box12806_11_gram20_left_eq box12806_11_gram20_right_eq box12806_11_gram21_checked box12806_11_gram30_checked

def box12806_11_gram0 : Tree 12 := .split 6 0x2130321021303210b1a42130 3 11 (-116858542213403) box12806_11_gram1 box12806_11_gram20
private theorem box12806_11_gram0_checked : box12806_11_gram0.checkToFrom row12806Orientation.signs (fun _ => false) box12806_11_start = true :=
  Tree.checkToFrom_split_eq box12806_11_gram0_run box12806_11_gram0_left_eq box12806_11_gram0_right_eq box12806_11_gram1_checked box12806_11_gram20_checked

def box12806_11 : CoherenceTree 12 := .box box12806_11_gram0

theorem box12806_11_checked : box12806_11.withAngles row12806Pattern row12806Orientation.signs row12806Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12806Pattern) (s := row12806Orientation.signs) (cuts := row12806Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box12806_11_gram0)
    box12806_11_start_eq box12806_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
