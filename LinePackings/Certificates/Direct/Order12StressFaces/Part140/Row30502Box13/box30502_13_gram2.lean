module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box13.Bounds

/-! # Gram checks for row 30502 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30502_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram1_left.bind (run row30502Orientation.signs 2 0x85929276))).map Grid.toRows)
private def box30502_13_gram2_run0 : Option (Grid 12) := box30502_13_gram2_run0Rows.map Grid.ofRows
private theorem box30502_13_gram2_run0_eq : (box30502_13_gram1_left.bind (run row30502Orientation.signs 2 0x85929276)) = box30502_13_gram2_run0 := by decide +kernel

private theorem box30502_13_gram2_run : box30502_13_gram1_left.bind (run row30502Orientation.signs 2 0x85929276) = box30502_13_gram2_run0 :=
  box30502_13_gram2_run0_eq

private def box30502_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram2_run0 0 0 2 3 (70745119805688) false).map Grid.toRows)
private def box30502_13_gram2_left : Option (Grid 12) := box30502_13_gram2_leftRows.map Grid.ofRows
private theorem box30502_13_gram2_left_eq : splitChild? row30502Orientation.signs box30502_13_gram2_run0 0 0 2 3 (70745119805688) false = box30502_13_gram2_left := by decide +kernel

private def box30502_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram2_run0 0 0 2 3 (70745119805688) true).map Grid.toRows)
private def box30502_13_gram2_right : Option (Grid 12) := box30502_13_gram2_rightRows.map Grid.ofRows
private theorem box30502_13_gram2_right_eq : splitChild? row30502Orientation.signs box30502_13_gram2_run0 0 0 2 3 (70745119805688) true = box30502_13_gram2_right := by decide +kernel

private def box30502_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram2_left.bind (run row30502Orientation.signs 2 0x73207032))).map Grid.toRows)
private def box30502_13_gram3_run0 : Option (Grid 12) := box30502_13_gram3_run0Rows.map Grid.ofRows
private theorem box30502_13_gram3_run0_eq : (box30502_13_gram2_left.bind (run row30502Orientation.signs 2 0x73207032)) = box30502_13_gram3_run0 := by decide +kernel

private theorem box30502_13_gram3_run : box30502_13_gram2_left.bind (run row30502Orientation.signs 2 0x73207032) = box30502_13_gram3_run0 :=
  box30502_13_gram3_run0_eq

def box30502_13_gram3 : Tree 12 := .close 2 0x73207032
private theorem box30502_13_gram3_checked : box30502_13_gram3.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box30502_13_gram3_run (by decide +kernel)

private def box30502_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram2_right.bind (run row30502Orientation.signs 6 0x539292767692765090757032))).map Grid.toRows)
private def box30502_13_gram4_run0 : Option (Grid 12) := box30502_13_gram4_run0Rows.map Grid.ofRows
private theorem box30502_13_gram4_run0_eq : (box30502_13_gram2_right.bind (run row30502Orientation.signs 6 0x539292767692765090757032)) = box30502_13_gram4_run0 := by decide +kernel

private theorem box30502_13_gram4_run : box30502_13_gram2_right.bind (run row30502Orientation.signs 6 0x539292767692765090757032) = box30502_13_gram4_run0 :=
  box30502_13_gram4_run0_eq

private def box30502_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram4_run0 0 0 0 5 (94360821425833) false).map Grid.toRows)
private def box30502_13_gram4_left : Option (Grid 12) := box30502_13_gram4_leftRows.map Grid.ofRows
private theorem box30502_13_gram4_left_eq : splitChild? row30502Orientation.signs box30502_13_gram4_run0 0 0 0 5 (94360821425833) false = box30502_13_gram4_left := by decide +kernel

private def box30502_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram4_run0 0 0 0 5 (94360821425833) true).map Grid.toRows)
private def box30502_13_gram4_right : Option (Grid 12) := box30502_13_gram4_rightRows.map Grid.ofRows
private theorem box30502_13_gram4_right_eq : splitChild? row30502Orientation.signs box30502_13_gram4_run0 0 0 0 5 (94360821425833) true = box30502_13_gram4_right := by decide +kernel

private def box30502_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram4_left.bind (run row30502Orientation.signs 7 0x5086859398636372605276505320))).map Grid.toRows)
private def box30502_13_gram5_run0 : Option (Grid 12) := box30502_13_gram5_run0Rows.map Grid.ofRows
private theorem box30502_13_gram5_run0_eq : (box30502_13_gram4_left.bind (run row30502Orientation.signs 7 0x5086859398636372605276505320)) = box30502_13_gram5_run0 := by decide +kernel

private theorem box30502_13_gram5_run : box30502_13_gram4_left.bind (run row30502Orientation.signs 7 0x5086859398636372605276505320) = box30502_13_gram5_run0 :=
  box30502_13_gram5_run0_eq

def box30502_13_gram5 : Tree 12 := .close 7 0x5086859398636372605276505320
private theorem box30502_13_gram5_checked : box30502_13_gram5.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box30502_13_gram5_run (by decide +kernel)

private def box30502_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram4_right.bind (run row30502Orientation.signs 24 0x90839863905263813180508681b563958065b18260528560816021506320532031205086816580656052856021508520))).map Grid.toRows)
private def box30502_13_gram6_run0 : Option (Grid 12) := box30502_13_gram6_run0Rows.map Grid.ofRows
private theorem box30502_13_gram6_run0_eq : (box30502_13_gram4_right.bind (run row30502Orientation.signs 24 0x90839863905263813180508681b563958065b18260528560816021506320532031205086816580656052856021508520)) = box30502_13_gram6_run0 := by decide +kernel

private theorem box30502_13_gram6_run : box30502_13_gram4_right.bind (run row30502Orientation.signs 24 0x90839863905263813180508681b563958065b18260528560816021506320532031205086816580656052856021508520) = box30502_13_gram6_run0 :=
  box30502_13_gram6_run0_eq

def box30502_13_gram6 : Tree 12 := .close 24 0x90839863905263813180508681b563958065b18260528560816021506320532031205086816580656052856021508520
private theorem box30502_13_gram6_checked : box30502_13_gram6.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box30502_13_gram6_run (by decide +kernel)

def box30502_13_gram4 : Tree 12 := .split 6 0x539292767692765090757032 0 5 (94360821425833) box30502_13_gram5 box30502_13_gram6
private theorem box30502_13_gram4_checked : box30502_13_gram4.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box30502_13_gram4_run box30502_13_gram4_left_eq box30502_13_gram4_right_eq box30502_13_gram5_checked box30502_13_gram6_checked

def box30502_13_gram2 : Tree 12 := .split 2 0x85929276 2 3 (70745119805688) box30502_13_gram3 box30502_13_gram4
theorem box30502_13_gram2_checked : box30502_13_gram2.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box30502_13_gram2_run box30502_13_gram2_left_eq box30502_13_gram2_right_eq box30502_13_gram3_checked box30502_13_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
