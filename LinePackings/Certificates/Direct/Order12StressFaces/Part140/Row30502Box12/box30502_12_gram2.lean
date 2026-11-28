module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box12.Bounds

/-! # Gram checks for row 30502 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30502_12_gram2_run : box30502_12_gram1_left.bind (run row30502Orientation.signs 0 0x0) = box30502_12_gram1_left :=
  run_from_zero row30502Orientation.signs 0 box30502_12_gram1_left

private def box30502_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram1_left 0 0 2 3 (70153573028455) false).map Grid.toRows)
private def box30502_12_gram2_left : Option (Grid 12) := box30502_12_gram2_leftRows.map Grid.ofRows
private theorem box30502_12_gram2_left_eq : splitChild? row30502Orientation.signs box30502_12_gram1_left 0 0 2 3 (70153573028455) false = box30502_12_gram2_left := by decide +kernel

private def box30502_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram1_left 0 0 2 3 (70153573028455) true).map Grid.toRows)
private def box30502_12_gram2_right : Option (Grid 12) := box30502_12_gram2_rightRows.map Grid.ofRows
private theorem box30502_12_gram2_right_eq : splitChild? row30502Orientation.signs box30502_12_gram1_left 0 0 2 3 (70153573028455) true = box30502_12_gram2_right := by decide +kernel

private def box30502_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram2_left.bind (run row30502Orientation.signs 3 0x703232707032))).map Grid.toRows)
private def box30502_12_gram3_run0 : Option (Grid 12) := box30502_12_gram3_run0Rows.map Grid.ofRows
private theorem box30502_12_gram3_run0_eq : (box30502_12_gram2_left.bind (run row30502Orientation.signs 3 0x703232707032)) = box30502_12_gram3_run0 := by decide +kernel

private theorem box30502_12_gram3_run : box30502_12_gram2_left.bind (run row30502Orientation.signs 3 0x703232707032) = box30502_12_gram3_run0 :=
  box30502_12_gram3_run0_eq

def box30502_12_gram3 : Tree 12 := .close 3 0x703232707032
private theorem box30502_12_gram3_checked : box30502_12_gram3.checkToFrom row30502Orientation.signs (fun _ => false) box30502_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box30502_12_gram3_run (by decide +kernel)

private def box30502_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram2_right.bind (run row30502Orientation.signs 3 0x769292767032))).map Grid.toRows)
private def box30502_12_gram4_run0 : Option (Grid 12) := box30502_12_gram4_run0Rows.map Grid.ofRows
private theorem box30502_12_gram4_run0_eq : (box30502_12_gram2_right.bind (run row30502Orientation.signs 3 0x769292767032)) = box30502_12_gram4_run0 := by decide +kernel

private theorem box30502_12_gram4_run : box30502_12_gram2_right.bind (run row30502Orientation.signs 3 0x769292767032) = box30502_12_gram4_run0 :=
  box30502_12_gram4_run0_eq

private def box30502_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram4_run0 0 0 0 5 (93584593220613) false).map Grid.toRows)
private def box30502_12_gram4_left : Option (Grid 12) := box30502_12_gram4_leftRows.map Grid.ofRows
private theorem box30502_12_gram4_left_eq : splitChild? row30502Orientation.signs box30502_12_gram4_run0 0 0 0 5 (93584593220613) false = box30502_12_gram4_left := by decide +kernel

private def box30502_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram4_run0 0 0 0 5 (93584593220613) true).map Grid.toRows)
private def box30502_12_gram4_right : Option (Grid 12) := box30502_12_gram4_rightRows.map Grid.ofRows
private theorem box30502_12_gram4_right_eq : splitChild? row30502Orientation.signs box30502_12_gram4_run0 0 0 0 5 (93584593220613) true = box30502_12_gram4_right := by decide +kernel

private def box30502_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram4_left.bind (run row30502Orientation.signs 10 0x6580856085979876876597627562605250617650))).map Grid.toRows)
private def box30502_12_gram5_run0 : Option (Grid 12) := box30502_12_gram5_run0Rows.map Grid.ofRows
private theorem box30502_12_gram5_run0_eq : (box30502_12_gram4_left.bind (run row30502Orientation.signs 10 0x6580856085979876876597627562605250617650)) = box30502_12_gram5_run0 := by decide +kernel

private theorem box30502_12_gram5_run : box30502_12_gram4_left.bind (run row30502Orientation.signs 10 0x6580856085979876876597627562605250617650) = box30502_12_gram5_run0 :=
  box30502_12_gram5_run0_eq

def box30502_12_gram5 : Tree 12 := .close 10 0x6580856085979876876597627562605250617650
private theorem box30502_12_gram5_checked : box30502_12_gram5.checkToFrom row30502Orientation.signs (fun _ => false) box30502_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box30502_12_gram5_run (by decide +kernel)

private def box30502_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram4_right.bind (run row30502Orientation.signs 8 0x80323280823080656052508660528520))).map Grid.toRows)
private def box30502_12_gram6_run0 : Option (Grid 12) := box30502_12_gram6_run0Rows.map Grid.ofRows
private theorem box30502_12_gram6_run0_eq : (box30502_12_gram4_right.bind (run row30502Orientation.signs 8 0x80323280823080656052508660528520)) = box30502_12_gram6_run0 := by decide +kernel

private theorem box30502_12_gram6_run : box30502_12_gram4_right.bind (run row30502Orientation.signs 8 0x80323280823080656052508660528520) = box30502_12_gram6_run0 :=
  box30502_12_gram6_run0_eq

def box30502_12_gram6 : Tree 12 := .close 8 0x80323280823080656052508660528520
private theorem box30502_12_gram6_checked : box30502_12_gram6.checkToFrom row30502Orientation.signs (fun _ => false) box30502_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box30502_12_gram6_run (by decide +kernel)

def box30502_12_gram4 : Tree 12 := .split 3 0x769292767032 0 5 (93584593220613) box30502_12_gram5 box30502_12_gram6
private theorem box30502_12_gram4_checked : box30502_12_gram4.checkToFrom row30502Orientation.signs (fun _ => false) box30502_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box30502_12_gram4_run box30502_12_gram4_left_eq box30502_12_gram4_right_eq box30502_12_gram5_checked box30502_12_gram6_checked

def box30502_12_gram2 : Tree 12 := .split 0 0x0 2 3 (70153573028455) box30502_12_gram3 box30502_12_gram4
theorem box30502_12_gram2_checked : box30502_12_gram2.checkToFrom row30502Orientation.signs (fun _ => false) box30502_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box30502_12_gram2_run box30502_12_gram2_left_eq box30502_12_gram2_right_eq box30502_12_gram3_checked box30502_12_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
