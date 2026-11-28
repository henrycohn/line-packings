module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12806Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12806Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12806 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12806_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12806Pattern row12806Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box12806_12_start : Option (Grid 12) := box12806_12_startRows.map Grid.ofRows
private theorem box12806_12_start_eq : (some (angleStart row12806Pattern row12806Cuts (208221114021707, 208590549928640))) = box12806_12_start := by decide +kernel

private def box12806_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_12_start.bind (run row12806Orientation.signs 10 0x2130321021303210213032102130b9a54295b1a4))).map Grid.toRows)
private def box12806_12_gram0_run0 : Option (Grid 12) := box12806_12_gram0_run0Rows.map Grid.ofRows
private theorem box12806_12_gram0_run0_eq : (box12806_12_start.bind (run row12806Orientation.signs 10 0x2130321021303210213032102130b9a54295b1a4)) = box12806_12_gram0_run0 := by decide +kernel

private theorem box12806_12_gram0_run : box12806_12_start.bind (run row12806Orientation.signs 10 0x2130321021303210213032102130b9a54295b1a4) = box12806_12_gram0_run0 :=
  box12806_12_gram0_run0_eq

private def box12806_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_12_gram0_run0 0 0 3 11 (-117589355706549) false).map Grid.toRows)
private def box12806_12_gram0_left : Option (Grid 12) := box12806_12_gram0_leftRows.map Grid.ofRows
private theorem box12806_12_gram0_left_eq : splitChild? row12806Orientation.signs box12806_12_gram0_run0 0 0 3 11 (-117589355706549) false = box12806_12_gram0_left := by decide +kernel

private def box12806_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_12_gram0_run0 0 0 3 11 (-117589355706549) true).map Grid.toRows)
private def box12806_12_gram0_right : Option (Grid 12) := box12806_12_gram0_rightRows.map Grid.ofRows
private theorem box12806_12_gram0_right_eq : splitChild? row12806Orientation.signs box12806_12_gram0_run0 0 0 3 11 (-117589355706549) true = box12806_12_gram0_right := by decide +kernel

private theorem box12806_12_gram1_run : box12806_12_gram0_left.bind (run row12806Orientation.signs 0 0x0) = box12806_12_gram0_left :=
  run_from_zero row12806Orientation.signs 0 box12806_12_gram0_left

private def box12806_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_12_gram0_left 0 0 3 4 (113718984572452) false).map Grid.toRows)
private def box12806_12_gram1_left : Option (Grid 12) := box12806_12_gram1_leftRows.map Grid.ofRows
private theorem box12806_12_gram1_left_eq : splitChild? row12806Orientation.signs box12806_12_gram0_left 0 0 3 4 (113718984572452) false = box12806_12_gram1_left := by decide +kernel

private def box12806_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_12_gram0_left 0 0 3 4 (113718984572452) true).map Grid.toRows)
private def box12806_12_gram1_right : Option (Grid 12) := box12806_12_gram1_rightRows.map Grid.ofRows
private theorem box12806_12_gram1_right_eq : splitChild? row12806Orientation.signs box12806_12_gram0_left 0 0 3 4 (113718984572452) true = box12806_12_gram1_right := by decide +kernel

private theorem box12806_12_gram2_run : box12806_12_gram1_left.bind (run row12806Orientation.signs 0 0x0) = box12806_12_gram1_left :=
  run_from_zero row12806Orientation.signs 0 box12806_12_gram1_left

private def box12806_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_12_gram1_left 0 0 3 11 (-163089952817595) false).map Grid.toRows)
private def box12806_12_gram2_left : Option (Grid 12) := box12806_12_gram2_leftRows.map Grid.ofRows
private theorem box12806_12_gram2_left_eq : splitChild? row12806Orientation.signs box12806_12_gram1_left 0 0 3 11 (-163089952817595) false = box12806_12_gram2_left := by decide +kernel

private def box12806_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_12_gram1_left 0 0 3 11 (-163089952817595) true).map Grid.toRows)
private def box12806_12_gram2_right : Option (Grid 12) := box12806_12_gram2_rightRows.map Grid.ofRows
private theorem box12806_12_gram2_right_eq : splitChild? row12806Orientation.signs box12806_12_gram1_left 0 0 3 11 (-163089952817595) true = box12806_12_gram2_right := by decide +kernel

private def box12806_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_12_gram2_left.bind (run row12806Orientation.signs 1 0xb783))).map Grid.toRows)
private def box12806_12_gram3_run0 : Option (Grid 12) := box12806_12_gram3_run0Rows.map Grid.ofRows
private theorem box12806_12_gram3_run0_eq : (box12806_12_gram2_left.bind (run row12806Orientation.signs 1 0xb783)) = box12806_12_gram3_run0 := by decide +kernel

private theorem box12806_12_gram3_run : box12806_12_gram2_left.bind (run row12806Orientation.signs 1 0xb783) = box12806_12_gram3_run0 :=
  box12806_12_gram3_run0_eq

private def box12806_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_12_gram3_run0 0 0 3 4 (70153573028455) false).map Grid.toRows)
private def box12806_12_gram3_left : Option (Grid 12) := box12806_12_gram3_leftRows.map Grid.ofRows
private theorem box12806_12_gram3_left_eq : splitChild? row12806Orientation.signs box12806_12_gram3_run0 0 0 3 4 (70153573028455) false = box12806_12_gram3_left := by decide +kernel

private def box12806_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_12_gram3_run0 0 0 3 4 (70153573028455) true).map Grid.toRows)
private def box12806_12_gram3_right : Option (Grid 12) := box12806_12_gram3_rightRows.map Grid.ofRows
private theorem box12806_12_gram3_right_eq : splitChild? row12806Orientation.signs box12806_12_gram3_run0 0 0 3 4 (70153573028455) true = box12806_12_gram3_right := by decide +kernel

private theorem box12806_12_gram4_run : box12806_12_gram3_left.bind (run row12806Orientation.signs 0 0x0) = box12806_12_gram3_left :=
  run_from_zero row12806Orientation.signs 0 box12806_12_gram3_left

private def box12806_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_12_gram3_left 0 0 3 11 (-185840251373118) false).map Grid.toRows)
private def box12806_12_gram4_left : Option (Grid 12) := box12806_12_gram4_leftRows.map Grid.ofRows
private theorem box12806_12_gram4_left_eq : splitChild? row12806Orientation.signs box12806_12_gram3_left 0 0 3 11 (-185840251373118) false = box12806_12_gram4_left := by decide +kernel

private def box12806_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_12_gram3_left 0 0 3 11 (-185840251373118) true).map Grid.toRows)
private def box12806_12_gram4_right : Option (Grid 12) := box12806_12_gram4_rightRows.map Grid.ofRows
private theorem box12806_12_gram4_right_eq : splitChild? row12806Orientation.signs box12806_12_gram3_left 0 0 3 11 (-185840251373118) true = box12806_12_gram4_right := by decide +kernel

private def box12806_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_12_gram4_left.bind (run row12806Orientation.signs 5 0xb07374ba74b584b3b783))).map Grid.toRows)
private def box12806_12_gram5_run0 : Option (Grid 12) := box12806_12_gram5_run0Rows.map Grid.ofRows
private theorem box12806_12_gram5_run0_eq : (box12806_12_gram4_left.bind (run row12806Orientation.signs 5 0xb07374ba74b584b3b783)) = box12806_12_gram5_run0 := by decide +kernel

private theorem box12806_12_gram5_run : box12806_12_gram4_left.bind (run row12806Orientation.signs 5 0xb07374ba74b584b3b783) = box12806_12_gram5_run0 :=
  box12806_12_gram5_run0_eq

private def box12806_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_12_gram5_run0 0 0 3 4 (48370867256456) false).map Grid.toRows)
private def box12806_12_gram5_left : Option (Grid 12) := box12806_12_gram5_leftRows.map Grid.ofRows
private theorem box12806_12_gram5_left_eq : splitChild? row12806Orientation.signs box12806_12_gram5_run0 0 0 3 4 (48370867256456) false = box12806_12_gram5_left := by decide +kernel

private def box12806_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_12_gram5_run0 0 0 3 4 (48370867256456) true).map Grid.toRows)
private def box12806_12_gram5_right : Option (Grid 12) := box12806_12_gram5_rightRows.map Grid.ofRows
private theorem box12806_12_gram5_right_eq : splitChild? row12806Orientation.signs box12806_12_gram5_run0 0 0 3 4 (48370867256456) true = box12806_12_gram5_right := by decide +kernel

private def box12806_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_12_gram5_left.bind (run row12806Orientation.signs 32 0xb08440b18471b031803171b884b781b7b187b08774b587b1b7a1b03181b7b154a15471b451b4b1745174b07374ba51ba51b470b487b3b183b173b7438143b0434031))).map Grid.toRows)
private def box12806_12_gram6_run0 : Option (Grid 12) := box12806_12_gram6_run0Rows.map Grid.ofRows
private theorem box12806_12_gram6_run0_eq : (box12806_12_gram5_left.bind (run row12806Orientation.signs 32 0xb08440b18471b031803171b884b781b7b187b08774b587b1b7a1b03181b7b154a15471b451b4b1745174b07374ba51ba51b470b487b3b183b173b7438143b0434031)) = box12806_12_gram6_run0 := by decide +kernel

private def box12806_12_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_12_gram6_run0.bind (run row12806Orientation.signs 1 0xb084))).map Grid.toRows)
private def box12806_12_gram6_run32 : Option (Grid 12) := box12806_12_gram6_run32Rows.map Grid.ofRows
private theorem box12806_12_gram6_run32_eq : (box12806_12_gram6_run0.bind (run row12806Orientation.signs 1 0xb084)) = box12806_12_gram6_run32 := by decide +kernel

private theorem box12806_12_gram6_run : box12806_12_gram5_left.bind (run row12806Orientation.signs 33 0xb08440b18471b031803171b884b781b7b187b08774b587b1b7a1b03181b7b154a15471b451b4b1745174b07374ba51ba51b470b487b3b183b173b7438143b0434031) = box12806_12_gram6_run32 :=
  run_from_eq row12806Orientation.signs 32 1 0xb08440b18471b031803171b884b781b7b187b08774b587b1b7a1b03181b7b154a15471b451b4b1745174b07374ba51ba51b470b487b3b183b173b7438143b0434031 box12806_12_gram6_run0_eq (box12806_12_gram6_run32_eq)

def box12806_12_gram6 : Tree 12 := .close 33 0xb08440b18471b031803171b884b781b7b187b08774b587b1b7a1b03181b7b154a15471b451b4b1745174b07374ba51ba51b470b487b3b183b173b7438143b0434031
private theorem box12806_12_gram6_checked : box12806_12_gram6.checkToFrom row12806Orientation.signs (fun _ => false) box12806_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box12806_12_gram6_run (by decide +kernel)

private def box12806_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_12_gram5_right.bind (run row12806Orientation.signs 5 0x7043432070b4b0434031))).map Grid.toRows)
private def box12806_12_gram7_run0 : Option (Grid 12) := box12806_12_gram7_run0Rows.map Grid.ofRows
private theorem box12806_12_gram7_run0_eq : (box12806_12_gram5_right.bind (run row12806Orientation.signs 5 0x7043432070b4b0434031)) = box12806_12_gram7_run0 := by decide +kernel

private theorem box12806_12_gram7_run : box12806_12_gram5_right.bind (run row12806Orientation.signs 5 0x7043432070b4b0434031) = box12806_12_gram7_run0 :=
  box12806_12_gram7_run0_eq

def box12806_12_gram7 : Tree 12 := .close 5 0x7043432070b4b0434031
private theorem box12806_12_gram7_checked : box12806_12_gram7.checkToFrom row12806Orientation.signs (fun _ => false) box12806_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box12806_12_gram7_run (by decide +kernel)

def box12806_12_gram5 : Tree 12 := .split 5 0xb07374ba74b584b3b783 3 4 (48370867256456) box12806_12_gram6 box12806_12_gram7
private theorem box12806_12_gram5_checked : box12806_12_gram5.checkToFrom row12806Orientation.signs (fun _ => false) box12806_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box12806_12_gram5_run box12806_12_gram5_left_eq box12806_12_gram5_right_eq box12806_12_gram6_checked box12806_12_gram7_checked

private def box12806_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_12_gram4_right.bind (run row12806Orientation.signs 10 0x51bab183814353ba93b8a3b453b484b3b783b073))).map Grid.toRows)
private def box12806_12_gram8_run0 : Option (Grid 12) := box12806_12_gram8_run0Rows.map Grid.ofRows
private theorem box12806_12_gram8_run0_eq : (box12806_12_gram4_right.bind (run row12806Orientation.signs 10 0x51bab183814353ba93b8a3b453b484b3b783b073)) = box12806_12_gram8_run0 := by decide +kernel

private theorem box12806_12_gram8_run : box12806_12_gram4_right.bind (run row12806Orientation.signs 10 0x51bab183814353ba93b8a3b453b484b3b783b073) = box12806_12_gram8_run0 :=
  box12806_12_gram8_run0_eq

private def box12806_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_12_gram8_run0 0 0 3 4 (48370867256456) false).map Grid.toRows)
private def box12806_12_gram8_left : Option (Grid 12) := box12806_12_gram8_leftRows.map Grid.ofRows
private theorem box12806_12_gram8_left_eq : splitChild? row12806Orientation.signs box12806_12_gram8_run0 0 0 3 4 (48370867256456) false = box12806_12_gram8_left := by decide +kernel

private def box12806_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_12_gram8_run0 0 0 3 4 (48370867256456) true).map Grid.toRows)
private def box12806_12_gram8_right : Option (Grid 12) := box12806_12_gram8_rightRows.map Grid.ofRows
private theorem box12806_12_gram8_right_eq : splitChild? row12806Orientation.signs box12806_12_gram8_run0 0 0 3 4 (48370867256456) true = box12806_12_gram8_right := by decide +kernel

private def box12806_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_12_gram8_left.bind (run row12806Orientation.signs 32 0x32a7729697539543924393b89365b983b943653293b89365b9436375936565326375653263754253653232406375425365323240637542536532324042b5b2a121a075ba42baa0736592b7a170a8a0b4a154a8b387b3a073a04370b1b7a1b2a163a7a3b453b451b4a354b183b1438143b0434031))).map Grid.toRows)
private def box12806_12_gram9_run0 : Option (Grid 12) := box12806_12_gram9_run0Rows.map Grid.ofRows
private theorem box12806_12_gram9_run0_eq : (box12806_12_gram8_left.bind (run row12806Orientation.signs 32 0x32a7729697539543924393b89365b983b943653293b89365b9436375936565326375653263754253653232406375425365323240637542536532324042b5b2a121a075ba42baa0736592b7a170a8a0b4a154a8b387b3a073a04370b1b7a1b2a163a7a3b453b451b4a354b183b1438143b0434031)) = box12806_12_gram9_run0 := by decide +kernel

private def box12806_12_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_12_gram9_run0.bind (run row12806Orientation.signs 26 0x32a7729697539543924393b89365b983b943653293b89365b9436375936565326375653263754253653232406375425365323240))).map Grid.toRows)
private def box12806_12_gram9_run32 : Option (Grid 12) := box12806_12_gram9_run32Rows.map Grid.ofRows
private theorem box12806_12_gram9_run32_eq : (box12806_12_gram9_run0.bind (run row12806Orientation.signs 26 0x32a7729697539543924393b89365b983b943653293b89365b9436375936565326375653263754253653232406375425365323240)) = box12806_12_gram9_run32 := by decide +kernel

private theorem box12806_12_gram9_run : box12806_12_gram8_left.bind (run row12806Orientation.signs 58 0x32a7729697539543924393b89365b983b943653293b89365b9436375936565326375653263754253653232406375425365323240637542536532324042b5b2a121a075ba42baa0736592b7a170a8a0b4a154a8b387b3a073a04370b1b7a1b2a163a7a3b453b451b4a354b183b1438143b0434031) = box12806_12_gram9_run32 :=
  run_from_eq row12806Orientation.signs 32 26 0x32a7729697539543924393b89365b983b943653293b89365b9436375936565326375653263754253653232406375425365323240637542536532324042b5b2a121a075ba42baa0736592b7a170a8a0b4a154a8b387b3a073a04370b1b7a1b2a163a7a3b453b451b4a354b183b1438143b0434031 box12806_12_gram9_run0_eq (box12806_12_gram9_run32_eq)

def box12806_12_gram9 : Tree 12 := .close 58 0x32a7729697539543924393b89365b983b943653293b89365b9436375936565326375653263754253653232406375425365323240637542536532324042b5b2a121a075ba42baa0736592b7a170a8a0b4a154a8b387b3a073a04370b1b7a1b2a163a7a3b453b451b4a354b183b1438143b0434031
private theorem box12806_12_gram9_checked : box12806_12_gram9.checkToFrom row12806Orientation.signs (fun _ => false) box12806_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box12806_12_gram9_run (by decide +kernel)

private def box12806_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_12_gram8_right.bind (run row12806Orientation.signs 4 0x4320403143204031))).map Grid.toRows)
private def box12806_12_gram10_run0 : Option (Grid 12) := box12806_12_gram10_run0Rows.map Grid.ofRows
private theorem box12806_12_gram10_run0_eq : (box12806_12_gram8_right.bind (run row12806Orientation.signs 4 0x4320403143204031)) = box12806_12_gram10_run0 := by decide +kernel

private theorem box12806_12_gram10_run : box12806_12_gram8_right.bind (run row12806Orientation.signs 4 0x4320403143204031) = box12806_12_gram10_run0 :=
  box12806_12_gram10_run0_eq

def box12806_12_gram10 : Tree 12 := .close 4 0x4320403143204031
private theorem box12806_12_gram10_checked : box12806_12_gram10.checkToFrom row12806Orientation.signs (fun _ => false) box12806_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box12806_12_gram10_run (by decide +kernel)

def box12806_12_gram8 : Tree 12 := .split 10 0x51bab183814353ba93b8a3b453b484b3b783b073 3 4 (48370867256456) box12806_12_gram9 box12806_12_gram10
private theorem box12806_12_gram8_checked : box12806_12_gram8.checkToFrom row12806Orientation.signs (fun _ => false) box12806_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box12806_12_gram8_run box12806_12_gram8_left_eq box12806_12_gram8_right_eq box12806_12_gram9_checked box12806_12_gram10_checked

def box12806_12_gram4 : Tree 12 := .split 0 0x0 3 11 (-185840251373118) box12806_12_gram5 box12806_12_gram8
private theorem box12806_12_gram4_checked : box12806_12_gram4.checkToFrom row12806Orientation.signs (fun _ => false) box12806_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box12806_12_gram4_run box12806_12_gram4_left_eq box12806_12_gram4_right_eq box12806_12_gram5_checked box12806_12_gram8_checked

private def box12806_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_12_gram3_right.bind (run row12806Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12806_12_gram11_run0 : Option (Grid 12) := box12806_12_gram11_run0Rows.map Grid.ofRows
private theorem box12806_12_gram11_run0_eq : (box12806_12_gram3_right.bind (run row12806Orientation.signs 2 0x43204031)) = box12806_12_gram11_run0 := by decide +kernel

private theorem box12806_12_gram11_run : box12806_12_gram3_right.bind (run row12806Orientation.signs 2 0x43204031) = box12806_12_gram11_run0 :=
  box12806_12_gram11_run0_eq

def box12806_12_gram11 : Tree 12 := .close 2 0x43204031
private theorem box12806_12_gram11_checked : box12806_12_gram11.checkToFrom row12806Orientation.signs (fun _ => false) box12806_12_gram3_right = true :=
  Tree.checkToFrom_close_eq box12806_12_gram11_run (by decide +kernel)

def box12806_12_gram3 : Tree 12 := .split 1 0xb783 3 4 (70153573028455) box12806_12_gram4 box12806_12_gram11
private theorem box12806_12_gram3_checked : box12806_12_gram3.checkToFrom row12806Orientation.signs (fun _ => false) box12806_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box12806_12_gram3_run box12806_12_gram3_left_eq box12806_12_gram3_right_eq box12806_12_gram4_checked box12806_12_gram11_checked

private theorem box12806_12_gram12_run : box12806_12_gram2_right.bind (run row12806Orientation.signs 0 0x0) = box12806_12_gram2_right :=
  run_from_zero row12806Orientation.signs 0 box12806_12_gram2_right

private def box12806_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_12_gram2_right 0 0 3 4 (70153573028455) false).map Grid.toRows)
private def box12806_12_gram12_left : Option (Grid 12) := box12806_12_gram12_leftRows.map Grid.ofRows
private theorem box12806_12_gram12_left_eq : splitChild? row12806Orientation.signs box12806_12_gram2_right 0 0 3 4 (70153573028455) false = box12806_12_gram12_left := by decide +kernel

private def box12806_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_12_gram2_right 0 0 3 4 (70153573028455) true).map Grid.toRows)
private def box12806_12_gram12_right : Option (Grid 12) := box12806_12_gram12_rightRows.map Grid.ofRows
private theorem box12806_12_gram12_right_eq : splitChild? row12806Orientation.signs box12806_12_gram2_right 0 0 3 4 (70153573028455) true = box12806_12_gram12_right := by decide +kernel

private def box12806_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_12_gram12_left.bind (run row12806Orientation.signs 3 0x53baa3b44031))).map Grid.toRows)
private def box12806_12_gram13_run0 : Option (Grid 12) := box12806_12_gram13_run0Rows.map Grid.ofRows
private theorem box12806_12_gram13_run0_eq : (box12806_12_gram12_left.bind (run row12806Orientation.signs 3 0x53baa3b44031)) = box12806_12_gram13_run0 := by decide +kernel

private theorem box12806_12_gram13_run : box12806_12_gram12_left.bind (run row12806Orientation.signs 3 0x53baa3b44031) = box12806_12_gram13_run0 :=
  box12806_12_gram13_run0_eq

private def box12806_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_12_gram13_run0 0 0 3 11 (-140339654262072) false).map Grid.toRows)
private def box12806_12_gram13_left : Option (Grid 12) := box12806_12_gram13_leftRows.map Grid.ofRows
private theorem box12806_12_gram13_left_eq : splitChild? row12806Orientation.signs box12806_12_gram13_run0 0 0 3 11 (-140339654262072) false = box12806_12_gram13_left := by decide +kernel

private def box12806_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_12_gram13_run0 0 0 3 11 (-140339654262072) true).map Grid.toRows)
private def box12806_12_gram13_right : Option (Grid 12) := box12806_12_gram13_rightRows.map Grid.ofRows
private theorem box12806_12_gram13_right_eq : splitChild? row12806Orientation.signs box12806_12_gram13_run0 0 0 3 11 (-140339654262072) true = box12806_12_gram13_right := by decide +kernel

private def box12806_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_12_gram13_left.bind (run row12806Orientation.signs 32 0x324042b521b44253b2433240b18381734253324087b34253324042b5b2a12130321042ba2154b7a1b2a151b4b183817387b3b7a151bab7a3b1838143a3b453b484b3))).map Grid.toRows)
private def box12806_12_gram14_run0 : Option (Grid 12) := box12806_12_gram14_run0Rows.map Grid.ofRows
private theorem box12806_12_gram14_run0_eq : (box12806_12_gram13_left.bind (run row12806Orientation.signs 32 0x324042b521b44253b2433240b18381734253324087b34253324042b5b2a12130321042ba2154b7a1b2a151b4b183817387b3b7a151bab7a3b1838143a3b453b484b3)) = box12806_12_gram14_run0 := by decide +kernel

private def box12806_12_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_12_gram14_run0.bind (run row12806Orientation.signs 1 0x3240))).map Grid.toRows)
private def box12806_12_gram14_run32 : Option (Grid 12) := box12806_12_gram14_run32Rows.map Grid.ofRows
private theorem box12806_12_gram14_run32_eq : (box12806_12_gram14_run0.bind (run row12806Orientation.signs 1 0x3240)) = box12806_12_gram14_run32 := by decide +kernel

private theorem box12806_12_gram14_run : box12806_12_gram13_left.bind (run row12806Orientation.signs 33 0x324042b521b44253b2433240b18381734253324087b34253324042b5b2a12130321042ba2154b7a1b2a151b4b183817387b3b7a151bab7a3b1838143a3b453b484b3) = box12806_12_gram14_run32 :=
  run_from_eq row12806Orientation.signs 32 1 0x324042b521b44253b2433240b18381734253324087b34253324042b5b2a12130321042ba2154b7a1b2a151b4b183817387b3b7a151bab7a3b1838143a3b453b484b3 box12806_12_gram14_run0_eq (box12806_12_gram14_run32_eq)

private def box12806_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_12_gram14_run32 0 0 3 4 (48370867256456) false).map Grid.toRows)
private def box12806_12_gram14_left : Option (Grid 12) := box12806_12_gram14_leftRows.map Grid.ofRows
private theorem box12806_12_gram14_left_eq : splitChild? row12806Orientation.signs box12806_12_gram14_run32 0 0 3 4 (48370867256456) false = box12806_12_gram14_left := by decide +kernel

private def box12806_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_12_gram14_run32 0 0 3 4 (48370867256456) true).map Grid.toRows)
private def box12806_12_gram14_right : Option (Grid 12) := box12806_12_gram14_rightRows.map Grid.ofRows
private theorem box12806_12_gram14_right_eq : splitChild? row12806Orientation.signs box12806_12_gram14_run32 0 0 3 4 (48370867256456) true = box12806_12_gram14_right := by decide +kernel

private def box12806_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_12_gram14_left.bind (run row12806Orientation.signs 24 0x21a7729697539543924393b8b94393b8b94393b8a2b5b943b243938521b493848453725342538543324053b484b34031))).map Grid.toRows)
private def box12806_12_gram15_run0 : Option (Grid 12) := box12806_12_gram15_run0Rows.map Grid.ofRows
private theorem box12806_12_gram15_run0_eq : (box12806_12_gram14_left.bind (run row12806Orientation.signs 24 0x21a7729697539543924393b8b94393b8b94393b8a2b5b943b243938521b493848453725342538543324053b484b34031)) = box12806_12_gram15_run0 := by decide +kernel

private theorem box12806_12_gram15_run : box12806_12_gram14_left.bind (run row12806Orientation.signs 24 0x21a7729697539543924393b8b94393b8b94393b8a2b5b943b243938521b493848453725342538543324053b484b34031) = box12806_12_gram15_run0 :=
  box12806_12_gram15_run0_eq

def box12806_12_gram15 : Tree 12 := .close 24 0x21a7729697539543924393b8b94393b8b94393b8a2b5b943b243938521b493848453725342538543324053b484b34031
private theorem box12806_12_gram15_checked : box12806_12_gram15.checkToFrom row12806Orientation.signs (fun _ => false) box12806_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box12806_12_gram15_run (by decide +kernel)

private def box12806_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_12_gram14_right.bind (run row12806Orientation.signs 19 0x30a7a35470a3a073a3425342a042703232414231403121304320321021433241a04140312130))).map Grid.toRows)
private def box12806_12_gram16_run0 : Option (Grid 12) := box12806_12_gram16_run0Rows.map Grid.ofRows
private theorem box12806_12_gram16_run0_eq : (box12806_12_gram14_right.bind (run row12806Orientation.signs 19 0x30a7a35470a3a073a3425342a042703232414231403121304320321021433241a04140312130)) = box12806_12_gram16_run0 := by decide +kernel

private theorem box12806_12_gram16_run : box12806_12_gram14_right.bind (run row12806Orientation.signs 19 0x30a7a35470a3a073a3425342a042703232414231403121304320321021433241a04140312130) = box12806_12_gram16_run0 :=
  box12806_12_gram16_run0_eq

def box12806_12_gram16 : Tree 12 := .close 19 0x30a7a35470a3a073a3425342a042703232414231403121304320321021433241a04140312130
private theorem box12806_12_gram16_checked : box12806_12_gram16.checkToFrom row12806Orientation.signs (fun _ => false) box12806_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box12806_12_gram16_run (by decide +kernel)

def box12806_12_gram14 : Tree 12 := .split 33 0x324042b521b44253b2433240b18381734253324087b34253324042b5b2a12130321042ba2154b7a1b2a151b4b183817387b3b7a151bab7a3b1838143a3b453b484b3 3 4 (48370867256456) box12806_12_gram15 box12806_12_gram16
private theorem box12806_12_gram14_checked : box12806_12_gram14.checkToFrom row12806Orientation.signs (fun _ => false) box12806_12_gram13_left = true :=
  Tree.checkToFrom_split_eq box12806_12_gram14_run box12806_12_gram14_left_eq box12806_12_gram14_right_eq box12806_12_gram15_checked box12806_12_gram16_checked

private def box12806_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_12_gram13_right.bind (run row12806Orientation.signs 14 0x324042b5b24332404253324042b542bab2a151bab183814353b484b3))).map Grid.toRows)
private def box12806_12_gram17_run0 : Option (Grid 12) := box12806_12_gram17_run0Rows.map Grid.ofRows
private theorem box12806_12_gram17_run0_eq : (box12806_12_gram13_right.bind (run row12806Orientation.signs 14 0x324042b5b24332404253324042b542bab2a151bab183814353b484b3)) = box12806_12_gram17_run0 := by decide +kernel

private theorem box12806_12_gram17_run : box12806_12_gram13_right.bind (run row12806Orientation.signs 14 0x324042b5b24332404253324042b542bab2a151bab183814353b484b3) = box12806_12_gram17_run0 :=
  box12806_12_gram17_run0_eq

private def box12806_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_12_gram17_run0 0 0 3 4 (48370867256456) false).map Grid.toRows)
private def box12806_12_gram17_left : Option (Grid 12) := box12806_12_gram17_leftRows.map Grid.ofRows
private theorem box12806_12_gram17_left_eq : splitChild? row12806Orientation.signs box12806_12_gram17_run0 0 0 3 4 (48370867256456) false = box12806_12_gram17_left := by decide +kernel

private def box12806_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_12_gram17_run0 0 0 3 4 (48370867256456) true).map Grid.toRows)
private def box12806_12_gram17_right : Option (Grid 12) := box12806_12_gram17_rightRows.map Grid.ofRows
private theorem box12806_12_gram17_right_eq : splitChild? row12806Orientation.signs box12806_12_gram17_run0 0 0 3 4 (48370867256456) true = box12806_12_gram17_right := by decide +kernel

private def box12806_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_12_gram17_left.bind (run row12806Orientation.signs 32 0x809690768695609597859765906550b4908487b384b3b7a370a384538543b043804386b295629062b6526052b342a342b042a0426532a03260325032403242b170b1b7a1b24192418231403143215021213063203210a2b542b553b432b484b381b3b24391436052b142b042432150213240213082b542b59385a3b453b432b451b421b4b1834253b24381434031))).map Grid.toRows)
private def box12806_12_gram18_run0 : Option (Grid 12) := box12806_12_gram18_run0Rows.map Grid.ofRows
private theorem box12806_12_gram18_run0_eq : (box12806_12_gram17_left.bind (run row12806Orientation.signs 32 0x809690768695609597859765906550b4908487b384b3b7a370a384538543b043804386b295629062b6526052b342a342b042a0426532a03260325032403242b170b1b7a1b24192418231403143215021213063203210a2b542b553b432b484b381b3b24391436052b142b042432150213240213082b542b59385a3b453b432b451b421b4b1834253b24381434031)) = box12806_12_gram18_run0 := by decide +kernel

private def box12806_12_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_12_gram18_run0.bind (run row12806Orientation.signs 32 0x809690768695609597859765906550b4908487b384b3b7a370a384538543b043804386b295629062b6526052b342a342b042a0426532a03260325032403242b170b1b7a1b2419241823140314321))).map Grid.toRows)
private def box12806_12_gram18_run32 : Option (Grid 12) := box12806_12_gram18_run32Rows.map Grid.ofRows
private theorem box12806_12_gram18_run32_eq : (box12806_12_gram18_run0.bind (run row12806Orientation.signs 32 0x809690768695609597859765906550b4908487b384b3b7a370a384538543b043804386b295629062b6526052b342a342b042a0426532a03260325032403242b170b1b7a1b2419241823140314321)) = box12806_12_gram18_run32 := by decide +kernel

private def box12806_12_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_12_gram18_run32.bind (run row12806Orientation.signs 7 0x8096907686956095978597659065))).map Grid.toRows)
private def box12806_12_gram18_run64 : Option (Grid 12) := box12806_12_gram18_run64Rows.map Grid.ofRows
private theorem box12806_12_gram18_run64_eq : (box12806_12_gram18_run32.bind (run row12806Orientation.signs 7 0x8096907686956095978597659065)) = box12806_12_gram18_run64 := by decide +kernel

private theorem box12806_12_gram18_run : box12806_12_gram17_left.bind (run row12806Orientation.signs 71 0x809690768695609597859765906550b4908487b384b3b7a370a384538543b043804386b295629062b6526052b342a342b042a0426532a03260325032403242b170b1b7a1b24192418231403143215021213063203210a2b542b553b432b484b381b3b24391436052b142b042432150213240213082b542b59385a3b453b432b451b421b4b1834253b24381434031) = box12806_12_gram18_run64 :=
  run_from_eq row12806Orientation.signs 32 39 0x809690768695609597859765906550b4908487b384b3b7a370a384538543b043804386b295629062b6526052b342a342b042a0426532a03260325032403242b170b1b7a1b24192418231403143215021213063203210a2b542b553b432b484b381b3b24391436052b142b042432150213240213082b542b59385a3b453b432b451b421b4b1834253b24381434031 box12806_12_gram18_run0_eq (run_from_eq row12806Orientation.signs 32 7 0x809690768695609597859765906550b4908487b384b3b7a370a384538543b043804386b295629062b6526052b342a342b042a0426532a03260325032403242b170b1b7a1b2419241823140314321 box12806_12_gram18_run32_eq (box12806_12_gram18_run64_eq))

def box12806_12_gram18 : Tree 12 := .close 71 0x809690768695609597859765906550b4908487b384b3b7a370a384538543b043804386b295629062b6526052b342a342b042a0426532a03260325032403242b170b1b7a1b24192418231403143215021213063203210a2b542b553b432b484b381b3b24391436052b142b042432150213240213082b542b59385a3b453b432b451b421b4b1834253b24381434031
private theorem box12806_12_gram18_checked : box12806_12_gram18.checkToFrom row12806Orientation.signs (fun _ => false) box12806_12_gram17_left = true :=
  Tree.checkToFrom_close_eq box12806_12_gram18_run (by decide +kernel)

private def box12806_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_12_gram17_right.bind (run row12806Orientation.signs 5 0x312032b421b4b243b143))).map Grid.toRows)
private def box12806_12_gram19_run0 : Option (Grid 12) := box12806_12_gram19_run0Rows.map Grid.ofRows
private theorem box12806_12_gram19_run0_eq : (box12806_12_gram17_right.bind (run row12806Orientation.signs 5 0x312032b421b4b243b143)) = box12806_12_gram19_run0 := by decide +kernel

private theorem box12806_12_gram19_run : box12806_12_gram17_right.bind (run row12806Orientation.signs 5 0x312032b421b4b243b143) = box12806_12_gram19_run0 :=
  box12806_12_gram19_run0_eq

def box12806_12_gram19 : Tree 12 := .close 5 0x312032b421b4b243b143
private theorem box12806_12_gram19_checked : box12806_12_gram19.checkToFrom row12806Orientation.signs (fun _ => false) box12806_12_gram17_right = true :=
  Tree.checkToFrom_close_eq box12806_12_gram19_run (by decide +kernel)

def box12806_12_gram17 : Tree 12 := .split 14 0x324042b5b24332404253324042b542bab2a151bab183814353b484b3 3 4 (48370867256456) box12806_12_gram18 box12806_12_gram19
private theorem box12806_12_gram17_checked : box12806_12_gram17.checkToFrom row12806Orientation.signs (fun _ => false) box12806_12_gram13_right = true :=
  Tree.checkToFrom_split_eq box12806_12_gram17_run box12806_12_gram17_left_eq box12806_12_gram17_right_eq box12806_12_gram18_checked box12806_12_gram19_checked

def box12806_12_gram13 : Tree 12 := .split 3 0x53baa3b44031 3 11 (-140339654262072) box12806_12_gram14 box12806_12_gram17
private theorem box12806_12_gram13_checked : box12806_12_gram13.checkToFrom row12806Orientation.signs (fun _ => false) box12806_12_gram12_left = true :=
  Tree.checkToFrom_split_eq box12806_12_gram13_run box12806_12_gram13_left_eq box12806_12_gram13_right_eq box12806_12_gram14_checked box12806_12_gram17_checked

private def box12806_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_12_gram12_right.bind (run row12806Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12806_12_gram20_run0 : Option (Grid 12) := box12806_12_gram20_run0Rows.map Grid.ofRows
private theorem box12806_12_gram20_run0_eq : (box12806_12_gram12_right.bind (run row12806Orientation.signs 2 0x43204031)) = box12806_12_gram20_run0 := by decide +kernel

private theorem box12806_12_gram20_run : box12806_12_gram12_right.bind (run row12806Orientation.signs 2 0x43204031) = box12806_12_gram20_run0 :=
  box12806_12_gram20_run0_eq

def box12806_12_gram20 : Tree 12 := .close 2 0x43204031
private theorem box12806_12_gram20_checked : box12806_12_gram20.checkToFrom row12806Orientation.signs (fun _ => false) box12806_12_gram12_right = true :=
  Tree.checkToFrom_close_eq box12806_12_gram20_run (by decide +kernel)

def box12806_12_gram12 : Tree 12 := .split 0 0x0 3 4 (70153573028455) box12806_12_gram13 box12806_12_gram20
private theorem box12806_12_gram12_checked : box12806_12_gram12.checkToFrom row12806Orientation.signs (fun _ => false) box12806_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box12806_12_gram12_run box12806_12_gram12_left_eq box12806_12_gram12_right_eq box12806_12_gram13_checked box12806_12_gram20_checked

def box12806_12_gram2 : Tree 12 := .split 0 0x0 3 11 (-163089952817595) box12806_12_gram3 box12806_12_gram12
private theorem box12806_12_gram2_checked : box12806_12_gram2.checkToFrom row12806Orientation.signs (fun _ => false) box12806_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box12806_12_gram2_run box12806_12_gram2_left_eq box12806_12_gram2_right_eq box12806_12_gram3_checked box12806_12_gram12_checked

private def box12806_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_12_gram1_right.bind (run row12806Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12806_12_gram21_run0 : Option (Grid 12) := box12806_12_gram21_run0Rows.map Grid.ofRows
private theorem box12806_12_gram21_run0_eq : (box12806_12_gram1_right.bind (run row12806Orientation.signs 1 0x3041)) = box12806_12_gram21_run0 := by decide +kernel

private theorem box12806_12_gram21_run : box12806_12_gram1_right.bind (run row12806Orientation.signs 1 0x3041) = box12806_12_gram21_run0 :=
  box12806_12_gram21_run0_eq

def box12806_12_gram21 : Tree 12 := .close 1 0x3041
private theorem box12806_12_gram21_checked : box12806_12_gram21.checkToFrom row12806Orientation.signs (fun _ => false) box12806_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box12806_12_gram21_run (by decide +kernel)

def box12806_12_gram1 : Tree 12 := .split 0 0x0 3 4 (113718984572452) box12806_12_gram2 box12806_12_gram21
private theorem box12806_12_gram1_checked : box12806_12_gram1.checkToFrom row12806Orientation.signs (fun _ => false) box12806_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box12806_12_gram1_run box12806_12_gram1_left_eq box12806_12_gram1_right_eq box12806_12_gram2_checked box12806_12_gram21_checked

private theorem box12806_12_gram22_run : box12806_12_gram0_right.bind (run row12806Orientation.signs 0 0x0) = box12806_12_gram0_right :=
  run_from_zero row12806Orientation.signs 0 box12806_12_gram0_right

private def box12806_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_12_gram0_right 0 0 3 4 (108543342980145) false).map Grid.toRows)
private def box12806_12_gram22_left : Option (Grid 12) := box12806_12_gram22_leftRows.map Grid.ofRows
private theorem box12806_12_gram22_left_eq : splitChild? row12806Orientation.signs box12806_12_gram0_right 0 0 3 4 (108543342980145) false = box12806_12_gram22_left := by decide +kernel

private def box12806_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_12_gram0_right 0 0 3 4 (108543342980145) true).map Grid.toRows)
private def box12806_12_gram22_right : Option (Grid 12) := box12806_12_gram22_rightRows.map Grid.ofRows
private theorem box12806_12_gram22_right_eq : splitChild? row12806Orientation.signs box12806_12_gram0_right 0 0 3 4 (108543342980145) true = box12806_12_gram22_right := by decide +kernel

private theorem box12806_12_gram23_run : box12806_12_gram22_left.bind (run row12806Orientation.signs 0 0x0) = box12806_12_gram22_left :=
  run_from_zero row12806Orientation.signs 0 box12806_12_gram22_left

private def box12806_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_12_gram22_left 0 0 3 11 (-72088758595504) false).map Grid.toRows)
private def box12806_12_gram23_left : Option (Grid 12) := box12806_12_gram23_leftRows.map Grid.ofRows
private theorem box12806_12_gram23_left_eq : splitChild? row12806Orientation.signs box12806_12_gram22_left 0 0 3 11 (-72088758595504) false = box12806_12_gram23_left := by decide +kernel

private def box12806_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_12_gram22_left 0 0 3 11 (-72088758595504) true).map Grid.toRows)
private def box12806_12_gram23_right : Option (Grid 12) := box12806_12_gram23_rightRows.map Grid.ofRows
private theorem box12806_12_gram23_right_eq : splitChild? row12806Orientation.signs box12806_12_gram22_left 0 0 3 11 (-72088758595504) true = box12806_12_gram23_right := by decide +kernel

private def box12806_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_12_gram23_left.bind (run row12806Orientation.signs 3 0x53baa3b4b083))).map Grid.toRows)
private def box12806_12_gram24_run0 : Option (Grid 12) := box12806_12_gram24_run0Rows.map Grid.ofRows
private theorem box12806_12_gram24_run0_eq : (box12806_12_gram23_left.bind (run row12806Orientation.signs 3 0x53baa3b4b083)) = box12806_12_gram24_run0 := by decide +kernel

private theorem box12806_12_gram24_run : box12806_12_gram23_left.bind (run row12806Orientation.signs 3 0x53baa3b4b083) = box12806_12_gram24_run0 :=
  box12806_12_gram24_run0_eq

private def box12806_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_12_gram24_run0 0 0 3 4 (67565752232301) false).map Grid.toRows)
private def box12806_12_gram24_left : Option (Grid 12) := box12806_12_gram24_leftRows.map Grid.ofRows
private theorem box12806_12_gram24_left_eq : splitChild? row12806Orientation.signs box12806_12_gram24_run0 0 0 3 4 (67565752232301) false = box12806_12_gram24_left := by decide +kernel

private def box12806_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_12_gram24_run0 0 0 3 4 (67565752232301) true).map Grid.toRows)
private def box12806_12_gram24_right : Option (Grid 12) := box12806_12_gram24_rightRows.map Grid.ofRows
private theorem box12806_12_gram24_right_eq : splitChild? row12806Orientation.signs box12806_12_gram24_run0 0 0 3 4 (67565752232301) true = box12806_12_gram24_right := by decide +kernel

private def box12806_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_12_gram24_left.bind (run row12806Orientation.signs 2 0xa0414031))).map Grid.toRows)
private def box12806_12_gram25_run0 : Option (Grid 12) := box12806_12_gram25_run0Rows.map Grid.ofRows
private theorem box12806_12_gram25_run0_eq : (box12806_12_gram24_left.bind (run row12806Orientation.signs 2 0xa0414031)) = box12806_12_gram25_run0 := by decide +kernel

private theorem box12806_12_gram25_run : box12806_12_gram24_left.bind (run row12806Orientation.signs 2 0xa0414031) = box12806_12_gram25_run0 :=
  box12806_12_gram25_run0_eq

private def box12806_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_12_gram25_run0 0 0 3 11 (-94839057151027) false).map Grid.toRows)
private def box12806_12_gram25_left : Option (Grid 12) := box12806_12_gram25_leftRows.map Grid.ofRows
private theorem box12806_12_gram25_left_eq : splitChild? row12806Orientation.signs box12806_12_gram25_run0 0 0 3 11 (-94839057151027) false = box12806_12_gram25_left := by decide +kernel

private def box12806_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_12_gram25_run0 0 0 3 11 (-94839057151027) true).map Grid.toRows)
private def box12806_12_gram25_right : Option (Grid 12) := box12806_12_gram25_rightRows.map Grid.ofRows
private theorem box12806_12_gram25_right_eq : splitChild? row12806Orientation.signs box12806_12_gram25_run0 0 0 3 11 (-94839057151027) true = box12806_12_gram25_right := by decide +kernel

private def box12806_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_12_gram25_left.bind (run row12806Orientation.signs 20 0xb432b24132414321324042302130432032b421b44253b243324042b542bab2a1b183814353b484b3))).map Grid.toRows)
private def box12806_12_gram26_run0 : Option (Grid 12) := box12806_12_gram26_run0Rows.map Grid.ofRows
private theorem box12806_12_gram26_run0_eq : (box12806_12_gram25_left.bind (run row12806Orientation.signs 20 0xb432b24132414321324042302130432032b421b44253b243324042b542bab2a1b183814353b484b3)) = box12806_12_gram26_run0 := by decide +kernel

private theorem box12806_12_gram26_run : box12806_12_gram25_left.bind (run row12806Orientation.signs 20 0xb432b24132414321324042302130432032b421b44253b243324042b542bab2a1b183814353b484b3) = box12806_12_gram26_run0 :=
  box12806_12_gram26_run0_eq

def box12806_12_gram26 : Tree 12 := .close 20 0xb432b24132414321324042302130432032b421b44253b243324042b542bab2a1b183814353b484b3
private theorem box12806_12_gram26_checked : box12806_12_gram26.checkToFrom row12806Orientation.signs (fun _ => false) box12806_12_gram25_left = true :=
  Tree.checkToFrom_close_eq box12806_12_gram26_run (by decide +kernel)

private def box12806_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_12_gram25_right.bind (run row12806Orientation.signs 11 0x321042bab2a121a0a0b440b151bab1838143b04384b3))).map Grid.toRows)
private def box12806_12_gram27_run0 : Option (Grid 12) := box12806_12_gram27_run0Rows.map Grid.ofRows
private theorem box12806_12_gram27_run0_eq : (box12806_12_gram25_right.bind (run row12806Orientation.signs 11 0x321042bab2a121a0a0b440b151bab1838143b04384b3)) = box12806_12_gram27_run0 := by decide +kernel

private theorem box12806_12_gram27_run : box12806_12_gram25_right.bind (run row12806Orientation.signs 11 0x321042bab2a121a0a0b440b151bab1838143b04384b3) = box12806_12_gram27_run0 :=
  box12806_12_gram27_run0_eq

private def box12806_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_12_gram27_run0 0 0 3 4 (47076956858379) false).map Grid.toRows)
private def box12806_12_gram27_left : Option (Grid 12) := box12806_12_gram27_leftRows.map Grid.ofRows
private theorem box12806_12_gram27_left_eq : splitChild? row12806Orientation.signs box12806_12_gram27_run0 0 0 3 4 (47076956858379) false = box12806_12_gram27_left := by decide +kernel

private def box12806_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_12_gram27_run0 0 0 3 4 (47076956858379) true).map Grid.toRows)
private def box12806_12_gram27_right : Option (Grid 12) := box12806_12_gram27_rightRows.map Grid.ofRows
private theorem box12806_12_gram27_right_eq : splitChild? row12806Orientation.signs box12806_12_gram27_run0 0 0 3 4 (47076956858379) true = box12806_12_gram27_right := by decide +kernel

private def box12806_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_12_gram27_left.bind (run row12806Orientation.signs 7 0x40b3b042b24042b5b243b0434031))).map Grid.toRows)
private def box12806_12_gram28_run0 : Option (Grid 12) := box12806_12_gram28_run0Rows.map Grid.ofRows
private theorem box12806_12_gram28_run0_eq : (box12806_12_gram27_left.bind (run row12806Orientation.signs 7 0x40b3b042b24042b5b243b0434031)) = box12806_12_gram28_run0 := by decide +kernel

private theorem box12806_12_gram28_run : box12806_12_gram27_left.bind (run row12806Orientation.signs 7 0x40b3b042b24042b5b243b0434031) = box12806_12_gram28_run0 :=
  box12806_12_gram28_run0_eq

def box12806_12_gram28 : Tree 12 := .close 7 0x40b3b042b24042b5b243b0434031
private theorem box12806_12_gram28_checked : box12806_12_gram28.checkToFrom row12806Orientation.signs (fun _ => false) box12806_12_gram27_left = true :=
  Tree.checkToFrom_close_eq box12806_12_gram28_run (by decide +kernel)

private def box12806_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_12_gram27_right.bind (run row12806Orientation.signs 2 0x43b55341))).map Grid.toRows)
private def box12806_12_gram29_run0 : Option (Grid 12) := box12806_12_gram29_run0Rows.map Grid.ofRows
private theorem box12806_12_gram29_run0_eq : (box12806_12_gram27_right.bind (run row12806Orientation.signs 2 0x43b55341)) = box12806_12_gram29_run0 := by decide +kernel

private theorem box12806_12_gram29_run : box12806_12_gram27_right.bind (run row12806Orientation.signs 2 0x43b55341) = box12806_12_gram29_run0 :=
  box12806_12_gram29_run0_eq

def box12806_12_gram29 : Tree 12 := .close 2 0x43b55341
private theorem box12806_12_gram29_checked : box12806_12_gram29.checkToFrom row12806Orientation.signs (fun _ => false) box12806_12_gram27_right = true :=
  Tree.checkToFrom_close_eq box12806_12_gram29_run (by decide +kernel)

def box12806_12_gram27 : Tree 12 := .split 11 0x321042bab2a121a0a0b440b151bab1838143b04384b3 3 4 (47076956858379) box12806_12_gram28 box12806_12_gram29
private theorem box12806_12_gram27_checked : box12806_12_gram27.checkToFrom row12806Orientation.signs (fun _ => false) box12806_12_gram25_right = true :=
  Tree.checkToFrom_split_eq box12806_12_gram27_run box12806_12_gram27_left_eq box12806_12_gram27_right_eq box12806_12_gram28_checked box12806_12_gram29_checked

def box12806_12_gram25 : Tree 12 := .split 2 0xa0414031 3 11 (-94839057151027) box12806_12_gram26 box12806_12_gram27
private theorem box12806_12_gram25_checked : box12806_12_gram25.checkToFrom row12806Orientation.signs (fun _ => false) box12806_12_gram24_left = true :=
  Tree.checkToFrom_split_eq box12806_12_gram25_run box12806_12_gram25_left_eq box12806_12_gram25_right_eq box12806_12_gram26_checked box12806_12_gram27_checked

private def box12806_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_12_gram24_right.bind (run row12806Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12806_12_gram30_run0 : Option (Grid 12) := box12806_12_gram30_run0Rows.map Grid.ofRows
private theorem box12806_12_gram30_run0_eq : (box12806_12_gram24_right.bind (run row12806Orientation.signs 2 0x43204031)) = box12806_12_gram30_run0 := by decide +kernel

private theorem box12806_12_gram30_run : box12806_12_gram24_right.bind (run row12806Orientation.signs 2 0x43204031) = box12806_12_gram30_run0 :=
  box12806_12_gram30_run0_eq

def box12806_12_gram30 : Tree 12 := .close 2 0x43204031
private theorem box12806_12_gram30_checked : box12806_12_gram30.checkToFrom row12806Orientation.signs (fun _ => false) box12806_12_gram24_right = true :=
  Tree.checkToFrom_close_eq box12806_12_gram30_run (by decide +kernel)

def box12806_12_gram24 : Tree 12 := .split 3 0x53baa3b4b083 3 4 (67565752232301) box12806_12_gram25 box12806_12_gram30
private theorem box12806_12_gram24_checked : box12806_12_gram24.checkToFrom row12806Orientation.signs (fun _ => false) box12806_12_gram23_left = true :=
  Tree.checkToFrom_split_eq box12806_12_gram24_run box12806_12_gram24_left_eq box12806_12_gram24_right_eq box12806_12_gram25_checked box12806_12_gram30_checked

private def box12806_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_12_gram23_right.bind (run row12806Orientation.signs 1 0xb083))).map Grid.toRows)
private def box12806_12_gram31_run0 : Option (Grid 12) := box12806_12_gram31_run0Rows.map Grid.ofRows
private theorem box12806_12_gram31_run0_eq : (box12806_12_gram23_right.bind (run row12806Orientation.signs 1 0xb083)) = box12806_12_gram31_run0 := by decide +kernel

private theorem box12806_12_gram31_run : box12806_12_gram23_right.bind (run row12806Orientation.signs 1 0xb083) = box12806_12_gram31_run0 :=
  box12806_12_gram31_run0_eq

private def box12806_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_12_gram31_run0 0 0 3 4 (67565752232301) false).map Grid.toRows)
private def box12806_12_gram31_left : Option (Grid 12) := box12806_12_gram31_leftRows.map Grid.ofRows
private theorem box12806_12_gram31_left_eq : splitChild? row12806Orientation.signs box12806_12_gram31_run0 0 0 3 4 (67565752232301) false = box12806_12_gram31_left := by decide +kernel

private def box12806_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_12_gram31_run0 0 0 3 4 (67565752232301) true).map Grid.toRows)
private def box12806_12_gram31_right : Option (Grid 12) := box12806_12_gram31_rightRows.map Grid.ofRows
private theorem box12806_12_gram31_right_eq : splitChild? row12806Orientation.signs box12806_12_gram31_run0 0 0 3 4 (67565752232301) true = box12806_12_gram31_right := by decide +kernel

private def box12806_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_12_gram31_left.bind (run row12806Orientation.signs 16 0xb432b240324042b5b243321042bab24321a042baa0b4b243b043b041a0414031))).map Grid.toRows)
private def box12806_12_gram32_run0 : Option (Grid 12) := box12806_12_gram32_run0Rows.map Grid.ofRows
private theorem box12806_12_gram32_run0_eq : (box12806_12_gram31_left.bind (run row12806Orientation.signs 16 0xb432b240324042b5b243321042bab24321a042baa0b4b243b043b041a0414031)) = box12806_12_gram32_run0 := by decide +kernel

private theorem box12806_12_gram32_run : box12806_12_gram31_left.bind (run row12806Orientation.signs 16 0xb432b240324042b5b243321042bab24321a042baa0b4b243b043b041a0414031) = box12806_12_gram32_run0 :=
  box12806_12_gram32_run0_eq

def box12806_12_gram32 : Tree 12 := .close 16 0xb432b240324042b5b243321042bab24321a042baa0b4b243b043b041a0414031
private theorem box12806_12_gram32_checked : box12806_12_gram32.checkToFrom row12806Orientation.signs (fun _ => false) box12806_12_gram31_left = true :=
  Tree.checkToFrom_close_eq box12806_12_gram32_run (by decide +kernel)

private def box12806_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_12_gram31_right.bind (run row12806Orientation.signs 4 0x10b4b143b0434031))).map Grid.toRows)
private def box12806_12_gram33_run0 : Option (Grid 12) := box12806_12_gram33_run0Rows.map Grid.ofRows
private theorem box12806_12_gram33_run0_eq : (box12806_12_gram31_right.bind (run row12806Orientation.signs 4 0x10b4b143b0434031)) = box12806_12_gram33_run0 := by decide +kernel

private theorem box12806_12_gram33_run : box12806_12_gram31_right.bind (run row12806Orientation.signs 4 0x10b4b143b0434031) = box12806_12_gram33_run0 :=
  box12806_12_gram33_run0_eq

def box12806_12_gram33 : Tree 12 := .close 4 0x10b4b143b0434031
private theorem box12806_12_gram33_checked : box12806_12_gram33.checkToFrom row12806Orientation.signs (fun _ => false) box12806_12_gram31_right = true :=
  Tree.checkToFrom_close_eq box12806_12_gram33_run (by decide +kernel)

def box12806_12_gram31 : Tree 12 := .split 1 0xb083 3 4 (67565752232301) box12806_12_gram32 box12806_12_gram33
private theorem box12806_12_gram31_checked : box12806_12_gram31.checkToFrom row12806Orientation.signs (fun _ => false) box12806_12_gram23_right = true :=
  Tree.checkToFrom_split_eq box12806_12_gram31_run box12806_12_gram31_left_eq box12806_12_gram31_right_eq box12806_12_gram32_checked box12806_12_gram33_checked

def box12806_12_gram23 : Tree 12 := .split 0 0x0 3 11 (-72088758595504) box12806_12_gram24 box12806_12_gram31
private theorem box12806_12_gram23_checked : box12806_12_gram23.checkToFrom row12806Orientation.signs (fun _ => false) box12806_12_gram22_left = true :=
  Tree.checkToFrom_split_eq box12806_12_gram23_run box12806_12_gram23_left_eq box12806_12_gram23_right_eq box12806_12_gram24_checked box12806_12_gram31_checked

private def box12806_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_12_gram22_right.bind (run row12806Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12806_12_gram34_run0 : Option (Grid 12) := box12806_12_gram34_run0Rows.map Grid.ofRows
private theorem box12806_12_gram34_run0_eq : (box12806_12_gram22_right.bind (run row12806Orientation.signs 1 0x3041)) = box12806_12_gram34_run0 := by decide +kernel

private theorem box12806_12_gram34_run : box12806_12_gram22_right.bind (run row12806Orientation.signs 1 0x3041) = box12806_12_gram34_run0 :=
  box12806_12_gram34_run0_eq

def box12806_12_gram34 : Tree 12 := .close 1 0x3041
private theorem box12806_12_gram34_checked : box12806_12_gram34.checkToFrom row12806Orientation.signs (fun _ => false) box12806_12_gram22_right = true :=
  Tree.checkToFrom_close_eq box12806_12_gram34_run (by decide +kernel)

def box12806_12_gram22 : Tree 12 := .split 0 0x0 3 4 (108543342980145) box12806_12_gram23 box12806_12_gram34
private theorem box12806_12_gram22_checked : box12806_12_gram22.checkToFrom row12806Orientation.signs (fun _ => false) box12806_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box12806_12_gram22_run box12806_12_gram22_left_eq box12806_12_gram22_right_eq box12806_12_gram23_checked box12806_12_gram34_checked

def box12806_12_gram0 : Tree 12 := .split 10 0x2130321021303210213032102130b9a54295b1a4 3 11 (-117589355706549) box12806_12_gram1 box12806_12_gram22
private theorem box12806_12_gram0_checked : box12806_12_gram0.checkToFrom row12806Orientation.signs (fun _ => false) box12806_12_start = true :=
  Tree.checkToFrom_split_eq box12806_12_gram0_run box12806_12_gram0_left_eq box12806_12_gram0_right_eq box12806_12_gram1_checked box12806_12_gram22_checked

def box12806_12 : CoherenceTree 12 := .box box12806_12_gram0

theorem box12806_12_checked : box12806_12.withAngles row12806Pattern row12806Orientation.signs row12806Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12806Pattern) (s := row12806Orientation.signs) (cuts := row12806Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box12806_12_gram0)
    box12806_12_start_eq box12806_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
