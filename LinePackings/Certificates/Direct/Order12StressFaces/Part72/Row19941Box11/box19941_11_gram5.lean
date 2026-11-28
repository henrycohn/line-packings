module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box11.Bounds

/-! # Gram checks for row 19941 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram4_left.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_11_gram5_run0 : Option (Grid 12) := box19941_11_gram5_run0Rows.map Grid.ofRows
private theorem box19941_11_gram5_run0_eq : (box19941_11_gram4_left.bind (run row19941Orientation.signs 1 0xb731)) = box19941_11_gram5_run0 := by decide +kernel

private theorem box19941_11_gram5_run : box19941_11_gram4_left.bind (run row19941Orientation.signs 1 0xb731) = box19941_11_gram5_run0 :=
  box19941_11_gram5_run0_eq

private def box19941_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram5_run0 0 0 4 11 (66143816184664) false).map Grid.toRows)
private def box19941_11_gram5_left : Option (Grid 12) := box19941_11_gram5_leftRows.map Grid.ofRows
private theorem box19941_11_gram5_left_eq : splitChild? row19941Orientation.signs box19941_11_gram5_run0 0 0 4 11 (66143816184664) false = box19941_11_gram5_left := by decide +kernel

private def box19941_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram5_run0 0 0 4 11 (66143816184664) true).map Grid.toRows)
private def box19941_11_gram5_right : Option (Grid 12) := box19941_11_gram5_rightRows.map Grid.ofRows
private theorem box19941_11_gram5_right_eq : splitChild? row19941Orientation.signs box19941_11_gram5_run0 0 0 4 11 (66143816184664) true = box19941_11_gram5_right := by decide +kernel

private theorem box19941_11_gram6_run : box19941_11_gram5_left.bind (run row19941Orientation.signs 0 0x0) = box19941_11_gram5_left :=
  run_from_zero row19941Orientation.signs 0 box19941_11_gram5_left

private def box19941_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram5_left 0 0 1 11 (42833702452090) false).map Grid.toRows)
private def box19941_11_gram6_left : Option (Grid 12) := box19941_11_gram6_leftRows.map Grid.ofRows
private theorem box19941_11_gram6_left_eq : splitChild? row19941Orientation.signs box19941_11_gram5_left 0 0 1 11 (42833702452090) false = box19941_11_gram6_left := by decide +kernel

private def box19941_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram5_left 0 0 1 11 (42833702452090) true).map Grid.toRows)
private def box19941_11_gram6_right : Option (Grid 12) := box19941_11_gram6_rightRows.map Grid.ofRows
private theorem box19941_11_gram6_right_eq : splitChild? row19941Orientation.signs box19941_11_gram5_left 0 0 1 11 (42833702452090) true = box19941_11_gram6_right := by decide +kernel

private def box19941_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram6_left.bind (run row19941Orientation.signs 7 0x2130321074ba215353b1b731b031))).map Grid.toRows)
private def box19941_11_gram7_run0 : Option (Grid 12) := box19941_11_gram7_run0Rows.map Grid.ofRows
private theorem box19941_11_gram7_run0_eq : (box19941_11_gram6_left.bind (run row19941Orientation.signs 7 0x2130321074ba215353b1b731b031)) = box19941_11_gram7_run0 := by decide +kernel

private theorem box19941_11_gram7_run : box19941_11_gram6_left.bind (run row19941Orientation.signs 7 0x2130321074ba215353b1b731b031) = box19941_11_gram7_run0 :=
  box19941_11_gram7_run0_eq

private def box19941_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram7_run0 0 0 3 11 (-182694384847536) false).map Grid.toRows)
private def box19941_11_gram7_left : Option (Grid 12) := box19941_11_gram7_leftRows.map Grid.ofRows
private theorem box19941_11_gram7_left_eq : splitChild? row19941Orientation.signs box19941_11_gram7_run0 0 0 3 11 (-182694384847536) false = box19941_11_gram7_left := by decide +kernel

private def box19941_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram7_run0 0 0 3 11 (-182694384847536) true).map Grid.toRows)
private def box19941_11_gram7_right : Option (Grid 12) := box19941_11_gram7_rightRows.map Grid.ofRows
private theorem box19941_11_gram7_right_eq : splitChild? row19941Orientation.signs box19941_11_gram7_run0 0 0 3 11 (-182694384847536) true = box19941_11_gram7_right := by decide +kernel

private def box19941_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram7_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_11_gram8_run0 : Option (Grid 12) := box19941_11_gram8_run0Rows.map Grid.ofRows
private theorem box19941_11_gram8_run0_eq : (box19941_11_gram7_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_11_gram8_run0 := by decide +kernel

private theorem box19941_11_gram8_run : box19941_11_gram7_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_11_gram8_run0 :=
  box19941_11_gram8_run0_eq

def box19941_11_gram8 : Tree 12 := .close 1 0xb031
private theorem box19941_11_gram8_checked : box19941_11_gram8.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram8_run (by decide +kernel)

private def box19941_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram7_right.bind (run row19941Orientation.signs 14 0xb07370b1b07370b1708187b381b3b652b0526052b251502121303210))).map Grid.toRows)
private def box19941_11_gram9_run0 : Option (Grid 12) := box19941_11_gram9_run0Rows.map Grid.ofRows
private theorem box19941_11_gram9_run0_eq : (box19941_11_gram7_right.bind (run row19941Orientation.signs 14 0xb07370b1b07370b1708187b381b3b652b0526052b251502121303210)) = box19941_11_gram9_run0 := by decide +kernel

private theorem box19941_11_gram9_run : box19941_11_gram7_right.bind (run row19941Orientation.signs 14 0xb07370b1b07370b1708187b381b3b652b0526052b251502121303210) = box19941_11_gram9_run0 :=
  box19941_11_gram9_run0_eq

private def box19941_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram9_run0 0 0 4 11 (42833702452090) false).map Grid.toRows)
private def box19941_11_gram9_left : Option (Grid 12) := box19941_11_gram9_leftRows.map Grid.ofRows
private theorem box19941_11_gram9_left_eq : splitChild? row19941Orientation.signs box19941_11_gram9_run0 0 0 4 11 (42833702452090) false = box19941_11_gram9_left := by decide +kernel

private def box19941_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram9_run0 0 0 4 11 (42833702452090) true).map Grid.toRows)
private def box19941_11_gram9_right : Option (Grid 12) := box19941_11_gram9_rightRows.map Grid.ofRows
private theorem box19941_11_gram9_right_eq : splitChild? row19941Orientation.signs box19941_11_gram9_run0 0 0 4 11 (42833702452090) true = box19941_11_gram9_right := by decide +kernel

private def box19941_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram9_left.bind (run row19941Orientation.signs 5 0x612060b4b67143b140b1))).map Grid.toRows)
private def box19941_11_gram10_run0 : Option (Grid 12) := box19941_11_gram10_run0Rows.map Grid.ofRows
private theorem box19941_11_gram10_run0_eq : (box19941_11_gram9_left.bind (run row19941Orientation.signs 5 0x612060b4b67143b140b1)) = box19941_11_gram10_run0 := by decide +kernel

private theorem box19941_11_gram10_run : box19941_11_gram9_left.bind (run row19941Orientation.signs 5 0x612060b4b67143b140b1) = box19941_11_gram10_run0 :=
  box19941_11_gram10_run0_eq

private def box19941_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram10_run0 0 0 1 11 (31178645585803) false).map Grid.toRows)
private def box19941_11_gram10_left : Option (Grid 12) := box19941_11_gram10_leftRows.map Grid.ofRows
private theorem box19941_11_gram10_left_eq : splitChild? row19941Orientation.signs box19941_11_gram10_run0 0 0 1 11 (31178645585803) false = box19941_11_gram10_left := by decide +kernel

private def box19941_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram10_run0 0 0 1 11 (31178645585803) true).map Grid.toRows)
private def box19941_11_gram10_right : Option (Grid 12) := box19941_11_gram10_rightRows.map Grid.ofRows
private theorem box19941_11_gram10_right_eq : splitChild? row19941Orientation.signs box19941_11_gram10_run0 0 0 1 11 (31178645585803) true = box19941_11_gram10_right := by decide +kernel

private def box19941_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram10_left.bind (run row19941Orientation.signs 28 0x86406498849686946052653264b140b1b671b051502186b084b021306120321061b460b42153b652b05264b153b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_11_gram11_run0 : Option (Grid 12) := box19941_11_gram11_run0Rows.map Grid.ofRows
private theorem box19941_11_gram11_run0_eq : (box19941_11_gram10_left.bind (run row19941Orientation.signs 28 0x86406498849686946052653264b140b1b671b051502186b084b021306120321061b460b42153b652b05264b153b140b1b671b251b731b031)) = box19941_11_gram11_run0 := by decide +kernel

private theorem box19941_11_gram11_run : box19941_11_gram10_left.bind (run row19941Orientation.signs 28 0x86406498849686946052653264b140b1b671b051502186b084b021306120321061b460b42153b652b05264b153b140b1b671b251b731b031) = box19941_11_gram11_run0 :=
  box19941_11_gram11_run0_eq

def box19941_11_gram11 : Tree 12 := .close 28 0x86406498849686946052653264b140b1b671b051502186b084b021306120321061b460b42153b652b05264b153b140b1b671b251b731b031
private theorem box19941_11_gram11_checked : box19941_11_gram11.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram11_run (by decide +kernel)

private def box19941_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram10_right.bind (run row19941Orientation.signs 29 0x86406498849686946052653264b140b1b671502186b084b021306120321061b460b4b0732153b65264b153b170b140b1b671b251b341b731b031))).map Grid.toRows)
private def box19941_11_gram12_run0 : Option (Grid 12) := box19941_11_gram12_run0Rows.map Grid.ofRows
private theorem box19941_11_gram12_run0_eq : (box19941_11_gram10_right.bind (run row19941Orientation.signs 29 0x86406498849686946052653264b140b1b671502186b084b021306120321061b460b4b0732153b65264b153b170b140b1b671b251b341b731b031)) = box19941_11_gram12_run0 := by decide +kernel

private theorem box19941_11_gram12_run : box19941_11_gram10_right.bind (run row19941Orientation.signs 29 0x86406498849686946052653264b140b1b671502186b084b021306120321061b460b4b0732153b65264b153b170b140b1b671b251b341b731b031) = box19941_11_gram12_run0 :=
  box19941_11_gram12_run0_eq

def box19941_11_gram12 : Tree 12 := .close 29 0x86406498849686946052653264b140b1b671502186b084b021306120321061b460b4b0732153b65264b153b170b140b1b671b251b341b731b031
private theorem box19941_11_gram12_checked : box19941_11_gram12.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram10_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram12_run (by decide +kernel)

def box19941_11_gram10 : Tree 12 := .split 5 0x612060b4b67143b140b1 1 11 (31178645585803) box19941_11_gram11 box19941_11_gram12
private theorem box19941_11_gram10_checked : box19941_11_gram10.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram9_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram10_run box19941_11_gram10_left_eq box19941_11_gram10_right_eq box19941_11_gram11_checked box19941_11_gram12_checked

private def box19941_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram9_right.bind (run row19941Orientation.signs 7 0xa7b1b7a171bab1a7a1b4b7a474b1))).map Grid.toRows)
private def box19941_11_gram13_run0 : Option (Grid 12) := box19941_11_gram13_run0Rows.map Grid.ofRows
private theorem box19941_11_gram13_run0_eq : (box19941_11_gram9_right.bind (run row19941Orientation.signs 7 0xa7b1b7a171bab1a7a1b4b7a474b1)) = box19941_11_gram13_run0 := by decide +kernel

private theorem box19941_11_gram13_run : box19941_11_gram9_right.bind (run row19941Orientation.signs 7 0xa7b1b7a171bab1a7a1b4b7a474b1) = box19941_11_gram13_run0 :=
  box19941_11_gram13_run0_eq

def box19941_11_gram13 : Tree 12 := .close 7 0xa7b1b7a171bab1a7a1b4b7a474b1
private theorem box19941_11_gram13_checked : box19941_11_gram13.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram9_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram13_run (by decide +kernel)

def box19941_11_gram9 : Tree 12 := .split 14 0xb07370b1b07370b1708187b381b3b652b0526052b251502121303210 4 11 (42833702452090) box19941_11_gram10 box19941_11_gram13
private theorem box19941_11_gram9_checked : box19941_11_gram9.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram7_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram9_run box19941_11_gram9_left_eq box19941_11_gram9_right_eq box19941_11_gram10_checked box19941_11_gram13_checked

def box19941_11_gram7 : Tree 12 := .split 7 0x2130321074ba215353b1b731b031 3 11 (-182694384847536) box19941_11_gram8 box19941_11_gram9
private theorem box19941_11_gram7_checked : box19941_11_gram7.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram6_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram7_run box19941_11_gram7_left_eq box19941_11_gram7_right_eq box19941_11_gram8_checked box19941_11_gram9_checked

private def box19941_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram6_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_11_gram14_run0 : Option (Grid 12) := box19941_11_gram14_run0Rows.map Grid.ofRows
private theorem box19941_11_gram14_run0_eq : (box19941_11_gram6_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_11_gram14_run0 := by decide +kernel

private theorem box19941_11_gram14_run : box19941_11_gram6_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_11_gram14_run0 :=
  box19941_11_gram14_run0_eq

def box19941_11_gram14 : Tree 12 := .close 1 0xb031
private theorem box19941_11_gram14_checked : box19941_11_gram14.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram14_run (by decide +kernel)

def box19941_11_gram6 : Tree 12 := .split 0 0x0 1 11 (42833702452090) box19941_11_gram7 box19941_11_gram14
private theorem box19941_11_gram6_checked : box19941_11_gram6.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram6_run box19941_11_gram6_left_eq box19941_11_gram6_right_eq box19941_11_gram7_checked box19941_11_gram14_checked

private def box19941_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram5_right.bind (run row19941Orientation.signs 8 0xb1a4b174a17474b1b47174ba71baa1b4))).map Grid.toRows)
private def box19941_11_gram15_run0 : Option (Grid 12) := box19941_11_gram15_run0Rows.map Grid.ofRows
private theorem box19941_11_gram15_run0_eq : (box19941_11_gram5_right.bind (run row19941Orientation.signs 8 0xb1a4b174a17474b1b47174ba71baa1b4)) = box19941_11_gram15_run0 := by decide +kernel

private theorem box19941_11_gram15_run : box19941_11_gram5_right.bind (run row19941Orientation.signs 8 0xb1a4b174a17474b1b47174ba71baa1b4) = box19941_11_gram15_run0 :=
  box19941_11_gram15_run0_eq

def box19941_11_gram15 : Tree 12 := .close 8 0xb1a4b174a17474b1b47174ba71baa1b4
private theorem box19941_11_gram15_checked : box19941_11_gram15.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram5_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram15_run (by decide +kernel)

def box19941_11_gram5 : Tree 12 := .split 1 0xb731 4 11 (66143816184664) box19941_11_gram6 box19941_11_gram15
theorem box19941_11_gram5_checked : box19941_11_gram5.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram5_run box19941_11_gram5_left_eq box19941_11_gram5_right_eq box19941_11_gram6_checked box19941_11_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
