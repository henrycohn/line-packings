module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12129Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12129Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12129 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12129_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12129Pattern row12129Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box12129_3_start : Option (Grid 12) := box12129_3_startRows.map Grid.ofRows
private theorem box12129_3_start_eq : (some (angleStart row12129Pattern row12129Cuts (204896190859312, 205265626766245))) = box12129_3_start := by decide +kernel

private def box12129_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_3_start.bind (run row12129Orientation.signs 25 0x2130321091a4a1942130321091a4a1942130321091a4a1942130321091a4a1942130321097baa6b7a1b791a4a194b1732130))).map Grid.toRows)
private def box12129_3_gram0_run0 : Option (Grid 12) := box12129_3_gram0_run0Rows.map Grid.ofRows
private theorem box12129_3_gram0_run0_eq : (box12129_3_start.bind (run row12129Orientation.signs 25 0x2130321091a4a1942130321091a4a1942130321091a4a1942130321091a4a1942130321097baa6b7a1b791a4a194b1732130)) = box12129_3_gram0_run0 := by decide +kernel

private theorem box12129_3_gram0_run : box12129_3_start.bind (run row12129Orientation.signs 25 0x2130321091a4a1942130321091a4a1942130321091a4a1942130321091a4a1942130321097baa6b7a1b791a4a194b1732130) = box12129_3_gram0_run0 :=
  box12129_3_gram0_run0_eq

private def box12129_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_3_gram0_run0 0 0 3 4 (111046945961443) false).map Grid.toRows)
private def box12129_3_gram0_left : Option (Grid 12) := box12129_3_gram0_leftRows.map Grid.ofRows
private theorem box12129_3_gram0_left_eq : splitChild? row12129Orientation.signs box12129_3_gram0_run0 0 0 3 4 (111046945961443) false = box12129_3_gram0_left := by decide +kernel

private def box12129_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_3_gram0_run0 0 0 3 4 (111046945961443) true).map Grid.toRows)
private def box12129_3_gram0_right : Option (Grid 12) := box12129_3_gram0_rightRows.map Grid.ofRows
private theorem box12129_3_gram0_right_eq : splitChild? row12129Orientation.signs box12129_3_gram0_run0 0 0 3 4 (111046945961443) true = box12129_3_gram0_right := by decide +kernel

private theorem box12129_3_gram1_run : box12129_3_gram0_left.bind (run row12129Orientation.signs 0 0x0) = box12129_3_gram0_left :=
  run_from_zero row12129Orientation.signs 0 box12129_3_gram0_left

private def box12129_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_3_gram0_left 0 0 3 10 (-111046945961444) false).map Grid.toRows)
private def box12129_3_gram1_left : Option (Grid 12) := box12129_3_gram1_leftRows.map Grid.ofRows
private theorem box12129_3_gram1_left_eq : splitChild? row12129Orientation.signs box12129_3_gram0_left 0 0 3 10 (-111046945961444) false = box12129_3_gram1_left := by decide +kernel

private def box12129_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_3_gram0_left 0 0 3 10 (-111046945961444) true).map Grid.toRows)
private def box12129_3_gram1_right : Option (Grid 12) := box12129_3_gram1_rightRows.map Grid.ofRows
private theorem box12129_3_gram1_right_eq : splitChild? row12129Orientation.signs box12129_3_gram0_left 0 0 3 10 (-111046945961444) true = box12129_3_gram1_right := by decide +kernel

private def box12129_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_3_gram1_left.bind (run row12129Orientation.signs 1 0x63a7))).map Grid.toRows)
private def box12129_3_gram2_run0 : Option (Grid 12) := box12129_3_gram2_run0Rows.map Grid.ofRows
private theorem box12129_3_gram2_run0_eq : (box12129_3_gram1_left.bind (run row12129Orientation.signs 1 0x63a7)) = box12129_3_gram2_run0 := by decide +kernel

private theorem box12129_3_gram2_run : box12129_3_gram1_left.bind (run row12129Orientation.signs 1 0x63a7) = box12129_3_gram2_run0 :=
  box12129_3_gram2_run0_eq

private def box12129_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_3_gram2_run0 0 0 3 4 (63937605559042) false).map Grid.toRows)
private def box12129_3_gram2_left : Option (Grid 12) := box12129_3_gram2_leftRows.map Grid.ofRows
private theorem box12129_3_gram2_left_eq : splitChild? row12129Orientation.signs box12129_3_gram2_run0 0 0 3 4 (63937605559042) false = box12129_3_gram2_left := by decide +kernel

private def box12129_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_3_gram2_run0 0 0 3 4 (63937605559042) true).map Grid.toRows)
private def box12129_3_gram2_right : Option (Grid 12) := box12129_3_gram2_rightRows.map Grid.ofRows
private theorem box12129_3_gram2_right_eq : splitChild? row12129Orientation.signs box12129_3_gram2_run0 0 0 3 4 (63937605559042) true = box12129_3_gram2_right := by decide +kernel

private def box12129_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_3_gram2_left.bind (run row12129Orientation.signs 6 0x743040737063604363744031))).map Grid.toRows)
private def box12129_3_gram3_run0 : Option (Grid 12) := box12129_3_gram3_run0Rows.map Grid.ofRows
private theorem box12129_3_gram3_run0_eq : (box12129_3_gram2_left.bind (run row12129Orientation.signs 6 0x743040737063604363744031)) = box12129_3_gram3_run0 := by decide +kernel

private theorem box12129_3_gram3_run : box12129_3_gram2_left.bind (run row12129Orientation.signs 6 0x743040737063604363744031) = box12129_3_gram3_run0 :=
  box12129_3_gram3_run0_eq

def box12129_3_gram3 : Tree 12 := .close 6 0x743040737063604363744031
private theorem box12129_3_gram3_checked : box12129_3_gram3.checkToFrom row12129Orientation.signs (fun _ => false) box12129_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box12129_3_gram3_run (by decide +kernel)

private def box12129_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_3_gram2_right.bind (run row12129Orientation.signs 4 0x7064607370434031))).map Grid.toRows)
private def box12129_3_gram4_run0 : Option (Grid 12) := box12129_3_gram4_run0Rows.map Grid.ofRows
private theorem box12129_3_gram4_run0_eq : (box12129_3_gram2_right.bind (run row12129Orientation.signs 4 0x7064607370434031)) = box12129_3_gram4_run0 := by decide +kernel

private theorem box12129_3_gram4_run : box12129_3_gram2_right.bind (run row12129Orientation.signs 4 0x7064607370434031) = box12129_3_gram4_run0 :=
  box12129_3_gram4_run0_eq

def box12129_3_gram4 : Tree 12 := .close 4 0x7064607370434031
private theorem box12129_3_gram4_checked : box12129_3_gram4.checkToFrom row12129Orientation.signs (fun _ => false) box12129_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box12129_3_gram4_run (by decide +kernel)

def box12129_3_gram2 : Tree 12 := .split 1 0x63a7 3 4 (63937605559042) box12129_3_gram3 box12129_3_gram4
private theorem box12129_3_gram2_checked : box12129_3_gram2.checkToFrom row12129Orientation.signs (fun _ => false) box12129_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box12129_3_gram2_run box12129_3_gram2_left_eq box12129_3_gram2_right_eq box12129_3_gram3_checked box12129_3_gram4_checked

private theorem box12129_3_gram5_run : box12129_3_gram1_right.bind (run row12129Orientation.signs 0 0x0) = box12129_3_gram1_right :=
  run_from_zero row12129Orientation.signs 0 box12129_3_gram1_right

private def box12129_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_3_gram1_right 0 0 3 10 (-63937605559043) false).map Grid.toRows)
private def box12129_3_gram5_left : Option (Grid 12) := box12129_3_gram5_leftRows.map Grid.ofRows
private theorem box12129_3_gram5_left_eq : splitChild? row12129Orientation.signs box12129_3_gram1_right 0 0 3 10 (-63937605559043) false = box12129_3_gram5_left := by decide +kernel

private def box12129_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_3_gram1_right 0 0 3 10 (-63937605559043) true).map Grid.toRows)
private def box12129_3_gram5_right : Option (Grid 12) := box12129_3_gram5_rightRows.map Grid.ofRows
private theorem box12129_3_gram5_right_eq : splitChild? row12129Orientation.signs box12129_3_gram1_right 0 0 3 10 (-63937605559043) true = box12129_3_gram5_right := by decide +kernel

private def box12129_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_3_gram5_left.bind (run row12129Orientation.signs 3 0x637493a763a7))).map Grid.toRows)
private def box12129_3_gram6_run0 : Option (Grid 12) := box12129_3_gram6_run0Rows.map Grid.ofRows
private theorem box12129_3_gram6_run0_eq : (box12129_3_gram5_left.bind (run row12129Orientation.signs 3 0x637493a763a7)) = box12129_3_gram6_run0 := by decide +kernel

private theorem box12129_3_gram6_run : box12129_3_gram5_left.bind (run row12129Orientation.signs 3 0x637493a763a7) = box12129_3_gram6_run0 :=
  box12129_3_gram6_run0_eq

private def box12129_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_3_gram6_run0 0 0 3 4 (63937605559042) false).map Grid.toRows)
private def box12129_3_gram6_left : Option (Grid 12) := box12129_3_gram6_leftRows.map Grid.ofRows
private theorem box12129_3_gram6_left_eq : splitChild? row12129Orientation.signs box12129_3_gram6_run0 0 0 3 4 (63937605559042) false = box12129_3_gram6_left := by decide +kernel

private def box12129_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_3_gram6_run0 0 0 3 4 (63937605559042) true).map Grid.toRows)
private def box12129_3_gram6_right : Option (Grid 12) := box12129_3_gram6_rightRows.map Grid.ofRows
private theorem box12129_3_gram6_right_eq : splitChild? row12129Orientation.signs box12129_3_gram6_run0 0 0 3 4 (63937605559042) true = box12129_3_gram6_right := by decide +kernel

private def box12129_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_3_gram6_left.bind (run row12129Orientation.signs 7 0x6032329193a46374604393414031))).map Grid.toRows)
private def box12129_3_gram7_run0 : Option (Grid 12) := box12129_3_gram7_run0Rows.map Grid.ofRows
private theorem box12129_3_gram7_run0_eq : (box12129_3_gram6_left.bind (run row12129Orientation.signs 7 0x6032329193a46374604393414031)) = box12129_3_gram7_run0 := by decide +kernel

private theorem box12129_3_gram7_run : box12129_3_gram6_left.bind (run row12129Orientation.signs 7 0x6032329193a46374604393414031) = box12129_3_gram7_run0 :=
  box12129_3_gram7_run0_eq

def box12129_3_gram7 : Tree 12 := .close 7 0x6032329193a46374604393414031
private theorem box12129_3_gram7_checked : box12129_3_gram7.checkToFrom row12129Orientation.signs (fun _ => false) box12129_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box12129_3_gram7_run (by decide +kernel)

private def box12129_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_3_gram6_right.bind (run row12129Orientation.signs 4 0x7064607370434031))).map Grid.toRows)
private def box12129_3_gram8_run0 : Option (Grid 12) := box12129_3_gram8_run0Rows.map Grid.ofRows
private theorem box12129_3_gram8_run0_eq : (box12129_3_gram6_right.bind (run row12129Orientation.signs 4 0x7064607370434031)) = box12129_3_gram8_run0 := by decide +kernel

private theorem box12129_3_gram8_run : box12129_3_gram6_right.bind (run row12129Orientation.signs 4 0x7064607370434031) = box12129_3_gram8_run0 :=
  box12129_3_gram8_run0_eq

def box12129_3_gram8 : Tree 12 := .close 4 0x7064607370434031
private theorem box12129_3_gram8_checked : box12129_3_gram8.checkToFrom row12129Orientation.signs (fun _ => false) box12129_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box12129_3_gram8_run (by decide +kernel)

def box12129_3_gram6 : Tree 12 := .split 3 0x637493a763a7 3 4 (63937605559042) box12129_3_gram7 box12129_3_gram8
private theorem box12129_3_gram6_checked : box12129_3_gram6.checkToFrom row12129Orientation.signs (fun _ => false) box12129_3_gram5_left = true :=
  Tree.checkToFrom_split_eq box12129_3_gram6_run box12129_3_gram6_left_eq box12129_3_gram6_right_eq box12129_3_gram7_checked box12129_3_gram8_checked

private def box12129_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_3_gram5_right.bind (run row12129Orientation.signs 1 0x93a7))).map Grid.toRows)
private def box12129_3_gram9_run0 : Option (Grid 12) := box12129_3_gram9_run0Rows.map Grid.ofRows
private theorem box12129_3_gram9_run0_eq : (box12129_3_gram5_right.bind (run row12129Orientation.signs 1 0x93a7)) = box12129_3_gram9_run0 := by decide +kernel

private theorem box12129_3_gram9_run : box12129_3_gram5_right.bind (run row12129Orientation.signs 1 0x93a7) = box12129_3_gram9_run0 :=
  box12129_3_gram9_run0_eq

private def box12129_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_3_gram9_run0 0 0 3 4 (63937605559042) false).map Grid.toRows)
private def box12129_3_gram9_left : Option (Grid 12) := box12129_3_gram9_leftRows.map Grid.ofRows
private theorem box12129_3_gram9_left_eq : splitChild? row12129Orientation.signs box12129_3_gram9_run0 0 0 3 4 (63937605559042) false = box12129_3_gram9_left := by decide +kernel

private def box12129_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_3_gram9_run0 0 0 3 4 (63937605559042) true).map Grid.toRows)
private def box12129_3_gram9_right : Option (Grid 12) := box12129_3_gram9_rightRows.map Grid.ofRows
private theorem box12129_3_gram9_right_eq : splitChild? row12129Orientation.signs box12129_3_gram9_run0 0 0 3 4 (63937605559042) true = box12129_3_gram9_right := by decide +kernel

private def box12129_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_3_gram9_left.bind (run row12129Orientation.signs 3 0x43a993a49341))).map Grid.toRows)
private def box12129_3_gram10_run0 : Option (Grid 12) := box12129_3_gram10_run0Rows.map Grid.ofRows
private theorem box12129_3_gram10_run0_eq : (box12129_3_gram9_left.bind (run row12129Orientation.signs 3 0x43a993a49341)) = box12129_3_gram10_run0 := by decide +kernel

private theorem box12129_3_gram10_run : box12129_3_gram9_left.bind (run row12129Orientation.signs 3 0x43a993a49341) = box12129_3_gram10_run0 :=
  box12129_3_gram10_run0_eq

def box12129_3_gram10 : Tree 12 := .close 3 0x43a993a49341
private theorem box12129_3_gram10_checked : box12129_3_gram10.checkToFrom row12129Orientation.signs (fun _ => false) box12129_3_gram9_left = true :=
  Tree.checkToFrom_close_eq box12129_3_gram10_run (by decide +kernel)

private def box12129_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_3_gram9_right.bind (run row12129Orientation.signs 12 0xb09690a4b07460747064a0737043b0926092a04190414031))).map Grid.toRows)
private def box12129_3_gram11_run0 : Option (Grid 12) := box12129_3_gram11_run0Rows.map Grid.ofRows
private theorem box12129_3_gram11_run0_eq : (box12129_3_gram9_right.bind (run row12129Orientation.signs 12 0xb09690a4b07460747064a0737043b0926092a04190414031)) = box12129_3_gram11_run0 := by decide +kernel

private theorem box12129_3_gram11_run : box12129_3_gram9_right.bind (run row12129Orientation.signs 12 0xb09690a4b07460747064a0737043b0926092a04190414031) = box12129_3_gram11_run0 :=
  box12129_3_gram11_run0_eq

def box12129_3_gram11 : Tree 12 := .close 12 0xb09690a4b07460747064a0737043b0926092a04190414031
private theorem box12129_3_gram11_checked : box12129_3_gram11.checkToFrom row12129Orientation.signs (fun _ => false) box12129_3_gram9_right = true :=
  Tree.checkToFrom_close_eq box12129_3_gram11_run (by decide +kernel)

def box12129_3_gram9 : Tree 12 := .split 1 0x93a7 3 4 (63937605559042) box12129_3_gram10 box12129_3_gram11
private theorem box12129_3_gram9_checked : box12129_3_gram9.checkToFrom row12129Orientation.signs (fun _ => false) box12129_3_gram5_right = true :=
  Tree.checkToFrom_split_eq box12129_3_gram9_run box12129_3_gram9_left_eq box12129_3_gram9_right_eq box12129_3_gram10_checked box12129_3_gram11_checked

def box12129_3_gram5 : Tree 12 := .split 0 0x0 3 10 (-63937605559043) box12129_3_gram6 box12129_3_gram9
private theorem box12129_3_gram5_checked : box12129_3_gram5.checkToFrom row12129Orientation.signs (fun _ => false) box12129_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box12129_3_gram5_run box12129_3_gram5_left_eq box12129_3_gram5_right_eq box12129_3_gram6_checked box12129_3_gram9_checked

def box12129_3_gram1 : Tree 12 := .split 0 0x0 3 10 (-111046945961444) box12129_3_gram2 box12129_3_gram5
private theorem box12129_3_gram1_checked : box12129_3_gram1.checkToFrom row12129Orientation.signs (fun _ => false) box12129_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box12129_3_gram1_run box12129_3_gram1_left_eq box12129_3_gram1_right_eq box12129_3_gram2_checked box12129_3_gram5_checked

private def box12129_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_3_gram0_right.bind (run row12129Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12129_3_gram12_run0 : Option (Grid 12) := box12129_3_gram12_run0Rows.map Grid.ofRows
private theorem box12129_3_gram12_run0_eq : (box12129_3_gram0_right.bind (run row12129Orientation.signs 1 0x3041)) = box12129_3_gram12_run0 := by decide +kernel

private theorem box12129_3_gram12_run : box12129_3_gram0_right.bind (run row12129Orientation.signs 1 0x3041) = box12129_3_gram12_run0 :=
  box12129_3_gram12_run0_eq

def box12129_3_gram12 : Tree 12 := .close 1 0x3041
private theorem box12129_3_gram12_checked : box12129_3_gram12.checkToFrom row12129Orientation.signs (fun _ => false) box12129_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box12129_3_gram12_run (by decide +kernel)

def box12129_3_gram0 : Tree 12 := .split 25 0x2130321091a4a1942130321091a4a1942130321091a4a1942130321091a4a1942130321097baa6b7a1b791a4a194b1732130 3 4 (111046945961443) box12129_3_gram1 box12129_3_gram12
private theorem box12129_3_gram0_checked : box12129_3_gram0.checkToFrom row12129Orientation.signs (fun _ => false) box12129_3_start = true :=
  Tree.checkToFrom_split_eq box12129_3_gram0_run box12129_3_gram0_left_eq box12129_3_gram0_right_eq box12129_3_gram1_checked box12129_3_gram12_checked

def box12129_3 : CoherenceTree 12 := .box box12129_3_gram0

theorem box12129_3_checked : box12129_3.withAngles row12129Pattern row12129Orientation.signs row12129Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12129Pattern) (s := row12129Orientation.signs) (cuts := row12129Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box12129_3_gram0)
    box12129_3_start_eq box12129_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
