module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26070Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26070Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26070 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26070_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26070Pattern row26070Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box26070_10_start : Option (Grid 12) := box26070_10_startRows.map Grid.ofRows
private theorem box26070_10_start_eq : (some (angleStart row26070Pattern row26070Cuts (207851678114774, 208221114021707))) = box26070_10_start := by decide +kernel

private def box26070_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_10_start.bind (run row26070Orientation.signs 10 0x9173a194a9848193978395719541543143809840))).map Grid.toRows)
private def box26070_10_gram0_run0 : Option (Grid 12) := box26070_10_gram0_run0Rows.map Grid.ofRows
private theorem box26070_10_gram0_run0_eq : (box26070_10_start.bind (run row26070Orientation.signs 10 0x9173a194a9848193978395719541543143809840)) = box26070_10_gram0_run0 := by decide +kernel

private theorem box26070_10_gram0_run : box26070_10_start.bind (run row26070Orientation.signs 10 0x9173a194a9848193978395719541543143809840) = box26070_10_gram0_run0 :=
  box26070_10_gram0_run0_eq

private def box26070_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_10_gram0_run0 0 0 1 10 (98549449118066) false).map Grid.toRows)
private def box26070_10_gram0_left : Option (Grid 12) := box26070_10_gram0_leftRows.map Grid.ofRows
private theorem box26070_10_gram0_left_eq : splitChild? row26070Orientation.signs box26070_10_gram0_run0 0 0 1 10 (98549449118066) false = box26070_10_gram0_left := by decide +kernel

private def box26070_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_10_gram0_run0 0 0 1 10 (98549449118066) true).map Grid.toRows)
private def box26070_10_gram0_right : Option (Grid 12) := box26070_10_gram0_rightRows.map Grid.ofRows
private theorem box26070_10_gram0_right_eq : splitChild? row26070Orientation.signs box26070_10_gram0_run0 0 0 1 10 (98549449118066) true = box26070_10_gram0_right := by decide +kernel

private def box26070_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_10_gram0_left.bind (run row26070Orientation.signs 1 0xa041))).map Grid.toRows)
private def box26070_10_gram1_run0 : Option (Grid 12) := box26070_10_gram1_run0Rows.map Grid.ofRows
private theorem box26070_10_gram1_run0_eq : (box26070_10_gram0_left.bind (run row26070Orientation.signs 1 0xa041)) = box26070_10_gram1_run0 := by decide +kernel

private theorem box26070_10_gram1_run : box26070_10_gram0_left.bind (run row26070Orientation.signs 1 0xa041) = box26070_10_gram1_run0 :=
  box26070_10_gram1_run0_eq

private def box26070_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_10_gram1_run0 0 0 3 10 (-87716568475633) false).map Grid.toRows)
private def box26070_10_gram1_left : Option (Grid 12) := box26070_10_gram1_leftRows.map Grid.ofRows
private theorem box26070_10_gram1_left_eq : splitChild? row26070Orientation.signs box26070_10_gram1_run0 0 0 3 10 (-87716568475633) false = box26070_10_gram1_left := by decide +kernel

private def box26070_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_10_gram1_run0 0 0 3 10 (-87716568475633) true).map Grid.toRows)
private def box26070_10_gram1_right : Option (Grid 12) := box26070_10_gram1_rightRows.map Grid.ofRows
private theorem box26070_10_gram1_right_eq : splitChild? row26070Orientation.signs box26070_10_gram1_run0 0 0 3 10 (-87716568475633) true = box26070_10_gram1_right := by decide +kernel

private def box26070_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_10_gram1_left.bind (run row26070Orientation.signs 3 0xa39595a3a093))).map Grid.toRows)
private def box26070_10_gram2_run0 : Option (Grid 12) := box26070_10_gram2_run0Rows.map Grid.ofRows
private theorem box26070_10_gram2_run0_eq : (box26070_10_gram1_left.bind (run row26070Orientation.signs 3 0xa39595a3a093)) = box26070_10_gram2_run0 := by decide +kernel

private theorem box26070_10_gram2_run : box26070_10_gram1_left.bind (run row26070Orientation.signs 3 0xa39595a3a093) = box26070_10_gram2_run0 :=
  box26070_10_gram2_run0_eq

private def box26070_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_10_gram2_run0 0 0 3 10 (-118452930881027) false).map Grid.toRows)
private def box26070_10_gram2_left : Option (Grid 12) := box26070_10_gram2_leftRows.map Grid.ofRows
private theorem box26070_10_gram2_left_eq : splitChild? row26070Orientation.signs box26070_10_gram2_run0 0 0 3 10 (-118452930881027) false = box26070_10_gram2_left := by decide +kernel

private def box26070_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_10_gram2_run0 0 0 3 10 (-118452930881027) true).map Grid.toRows)
private def box26070_10_gram2_right : Option (Grid 12) := box26070_10_gram2_rightRows.map Grid.ofRows
private theorem box26070_10_gram2_right_eq : splitChild? row26070Orientation.signs box26070_10_gram2_run0 0 0 3 10 (-118452930881027) true = box26070_10_gram2_right := by decide +kernel

private def box26070_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_10_gram2_left.bind (run row26070Orientation.signs 2 0xa093a073))).map Grid.toRows)
private def box26070_10_gram3_run0 : Option (Grid 12) := box26070_10_gram3_run0Rows.map Grid.ofRows
private theorem box26070_10_gram3_run0_eq : (box26070_10_gram2_left.bind (run row26070Orientation.signs 2 0xa093a073)) = box26070_10_gram3_run0 := by decide +kernel

private theorem box26070_10_gram3_run : box26070_10_gram2_left.bind (run row26070Orientation.signs 2 0xa093a073) = box26070_10_gram3_run0 :=
  box26070_10_gram3_run0_eq

def box26070_10_gram3 : Tree 12 := .close 2 0xa093a073
private theorem box26070_10_gram3_checked : box26070_10_gram3.checkToFrom row26070Orientation.signs (fun _ => false) box26070_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box26070_10_gram3_run (by decide +kernel)

private def box26070_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_10_gram2_right.bind (run row26070Orientation.signs 15 0xa97171a991a7a97171a991a7a197978387a198a091a0a940a197a983a073))).map Grid.toRows)
private def box26070_10_gram4_run0 : Option (Grid 12) := box26070_10_gram4_run0Rows.map Grid.ofRows
private theorem box26070_10_gram4_run0_eq : (box26070_10_gram2_right.bind (run row26070Orientation.signs 15 0xa97171a991a7a97171a991a7a197978387a198a091a0a940a197a983a073)) = box26070_10_gram4_run0 := by decide +kernel

private theorem box26070_10_gram4_run : box26070_10_gram2_right.bind (run row26070Orientation.signs 15 0xa97171a991a7a97171a991a7a197978387a198a091a0a940a197a983a073) = box26070_10_gram4_run0 :=
  box26070_10_gram4_run0_eq

def box26070_10_gram4 : Tree 12 := .close 15 0xa97171a991a7a97171a991a7a197978387a198a091a0a940a197a983a073
private theorem box26070_10_gram4_checked : box26070_10_gram4.checkToFrom row26070Orientation.signs (fun _ => false) box26070_10_gram2_right = true :=
  Tree.checkToFrom_close_eq box26070_10_gram4_run (by decide +kernel)

def box26070_10_gram2 : Tree 12 := .split 3 0xa39595a3a093 3 10 (-118452930881027) box26070_10_gram3 box26070_10_gram4
private theorem box26070_10_gram2_checked : box26070_10_gram2.checkToFrom row26070Orientation.signs (fun _ => false) box26070_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box26070_10_gram2_run box26070_10_gram2_left_eq box26070_10_gram2_right_eq box26070_10_gram3_checked box26070_10_gram4_checked

private def box26070_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_10_gram1_right.bind (run row26070Orientation.signs 4 0xa197a94087a3a083))).map Grid.toRows)
private def box26070_10_gram5_run0 : Option (Grid 12) := box26070_10_gram5_run0Rows.map Grid.ofRows
private theorem box26070_10_gram5_run0_eq : (box26070_10_gram1_right.bind (run row26070Orientation.signs 4 0xa197a94087a3a083)) = box26070_10_gram5_run0 := by decide +kernel

private theorem box26070_10_gram5_run : box26070_10_gram1_right.bind (run row26070Orientation.signs 4 0xa197a94087a3a083) = box26070_10_gram5_run0 :=
  box26070_10_gram5_run0_eq

private def box26070_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_10_gram5_run0 0 0 1 10 (66958430846338) false).map Grid.toRows)
private def box26070_10_gram5_left : Option (Grid 12) := box26070_10_gram5_leftRows.map Grid.ofRows
private theorem box26070_10_gram5_left_eq : splitChild? row26070Orientation.signs box26070_10_gram5_run0 0 0 1 10 (66958430846338) false = box26070_10_gram5_left := by decide +kernel

private def box26070_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_10_gram5_run0 0 0 1 10 (66958430846338) true).map Grid.toRows)
private def box26070_10_gram5_right : Option (Grid 12) := box26070_10_gram5_rightRows.map Grid.ofRows
private theorem box26070_10_gram5_right_eq : splitChild? row26070Orientation.signs box26070_10_gram5_run0 0 0 1 10 (66958430846338) true = box26070_10_gram5_right := by decide +kernel

private def box26070_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_10_gram5_left.bind (run row26070Orientation.signs 1 0xa031))).map Grid.toRows)
private def box26070_10_gram6_run0 : Option (Grid 12) := box26070_10_gram6_run0Rows.map Grid.ofRows
private theorem box26070_10_gram6_run0_eq : (box26070_10_gram5_left.bind (run row26070Orientation.signs 1 0xa031)) = box26070_10_gram6_run0 := by decide +kernel

private theorem box26070_10_gram6_run : box26070_10_gram5_left.bind (run row26070Orientation.signs 1 0xa031) = box26070_10_gram6_run0 :=
  box26070_10_gram6_run0_eq

def box26070_10_gram6 : Tree 12 := .close 1 0xa031
private theorem box26070_10_gram6_checked : box26070_10_gram6.checkToFrom row26070Orientation.signs (fun _ => false) box26070_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box26070_10_gram6_run (by decide +kernel)

private def box26070_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_10_gram5_right.bind (run row26070Orientation.signs 6 0xa031a387a083807387a1a081))).map Grid.toRows)
private def box26070_10_gram7_run0 : Option (Grid 12) := box26070_10_gram7_run0Rows.map Grid.ofRows
private theorem box26070_10_gram7_run0_eq : (box26070_10_gram5_right.bind (run row26070Orientation.signs 6 0xa031a387a083807387a1a081)) = box26070_10_gram7_run0 := by decide +kernel

private theorem box26070_10_gram7_run : box26070_10_gram5_right.bind (run row26070Orientation.signs 6 0xa031a387a083807387a1a081) = box26070_10_gram7_run0 :=
  box26070_10_gram7_run0_eq

def box26070_10_gram7 : Tree 12 := .close 6 0xa031a387a083807387a1a081
private theorem box26070_10_gram7_checked : box26070_10_gram7.checkToFrom row26070Orientation.signs (fun _ => false) box26070_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box26070_10_gram7_run (by decide +kernel)

def box26070_10_gram5 : Tree 12 := .split 4 0xa197a94087a3a083 1 10 (66958430846338) box26070_10_gram6 box26070_10_gram7
private theorem box26070_10_gram5_checked : box26070_10_gram5.checkToFrom row26070Orientation.signs (fun _ => false) box26070_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box26070_10_gram5_run box26070_10_gram5_left_eq box26070_10_gram5_right_eq box26070_10_gram6_checked box26070_10_gram7_checked

def box26070_10_gram1 : Tree 12 := .split 1 0xa041 3 10 (-87716568475633) box26070_10_gram2 box26070_10_gram5
private theorem box26070_10_gram1_checked : box26070_10_gram1.checkToFrom row26070Orientation.signs (fun _ => false) box26070_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box26070_10_gram1_run box26070_10_gram1_left_eq box26070_10_gram1_right_eq box26070_10_gram2_checked box26070_10_gram5_checked

private def box26070_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_10_gram0_right.bind (run row26070Orientation.signs 16 0x2130321032712130321032712130321032712130321032712130b1a5ba813271))).map Grid.toRows)
private def box26070_10_gram8_run0 : Option (Grid 12) := box26070_10_gram8_run0Rows.map Grid.ofRows
private theorem box26070_10_gram8_run0_eq : (box26070_10_gram0_right.bind (run row26070Orientation.signs 16 0x2130321032712130321032712130321032712130321032712130b1a5ba813271)) = box26070_10_gram8_run0 := by decide +kernel

private theorem box26070_10_gram8_run : box26070_10_gram0_right.bind (run row26070Orientation.signs 16 0x2130321032712130321032712130321032712130321032712130b1a5ba813271) = box26070_10_gram8_run0 :=
  box26070_10_gram8_run0_eq

private def box26070_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_10_gram8_run0 0 0 3 10 (-89403052314311) false).map Grid.toRows)
private def box26070_10_gram8_left : Option (Grid 12) := box26070_10_gram8_leftRows.map Grid.ofRows
private theorem box26070_10_gram8_left_eq : splitChild? row26070Orientation.signs box26070_10_gram8_run0 0 0 3 10 (-89403052314311) false = box26070_10_gram8_left := by decide +kernel

private def box26070_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_10_gram8_run0 0 0 3 10 (-89403052314311) true).map Grid.toRows)
private def box26070_10_gram8_right : Option (Grid 12) := box26070_10_gram8_rightRows.map Grid.ofRows
private theorem box26070_10_gram8_right_eq : splitChild? row26070Orientation.signs box26070_10_gram8_run0 0 0 3 10 (-89403052314311) true = box26070_10_gram8_right := by decide +kernel

private def box26070_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_10_gram8_left.bind (run row26070Orientation.signs 2 0x91a3a093))).map Grid.toRows)
private def box26070_10_gram9_run0 : Option (Grid 12) := box26070_10_gram9_run0Rows.map Grid.ofRows
private theorem box26070_10_gram9_run0_eq : (box26070_10_gram8_left.bind (run row26070Orientation.signs 2 0x91a3a093)) = box26070_10_gram9_run0 := by decide +kernel

private theorem box26070_10_gram9_run : box26070_10_gram8_left.bind (run row26070Orientation.signs 2 0x91a3a093) = box26070_10_gram9_run0 :=
  box26070_10_gram9_run0_eq

private def box26070_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_10_gram9_run0 0 0 3 10 (-119021370556525) false).map Grid.toRows)
private def box26070_10_gram9_left : Option (Grid 12) := box26070_10_gram9_leftRows.map Grid.ofRows
private theorem box26070_10_gram9_left_eq : splitChild? row26070Orientation.signs box26070_10_gram9_run0 0 0 3 10 (-119021370556525) false = box26070_10_gram9_left := by decide +kernel

private def box26070_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_10_gram9_run0 0 0 3 10 (-119021370556525) true).map Grid.toRows)
private def box26070_10_gram9_right : Option (Grid 12) := box26070_10_gram9_rightRows.map Grid.ofRows
private theorem box26070_10_gram9_right_eq : splitChild? row26070Orientation.signs box26070_10_gram9_run0 0 0 3 10 (-119021370556525) true = box26070_10_gram9_right := by decide +kernel

private def box26070_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_10_gram9_left.bind (run row26070Orientation.signs 1 0xa031))).map Grid.toRows)
private def box26070_10_gram10_run0 : Option (Grid 12) := box26070_10_gram10_run0Rows.map Grid.ofRows
private theorem box26070_10_gram10_run0_eq : (box26070_10_gram9_left.bind (run row26070Orientation.signs 1 0xa031)) = box26070_10_gram10_run0 := by decide +kernel

private theorem box26070_10_gram10_run : box26070_10_gram9_left.bind (run row26070Orientation.signs 1 0xa031) = box26070_10_gram10_run0 :=
  box26070_10_gram10_run0_eq

def box26070_10_gram10 : Tree 12 := .close 1 0xa031
private theorem box26070_10_gram10_checked : box26070_10_gram10.checkToFrom row26070Orientation.signs (fun _ => false) box26070_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box26070_10_gram10_run (by decide +kernel)

private def box26070_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_10_gram9_right.bind (run row26070Orientation.signs 4 0x5097807387a3a073))).map Grid.toRows)
private def box26070_10_gram11_run0 : Option (Grid 12) := box26070_10_gram11_run0Rows.map Grid.ofRows
private theorem box26070_10_gram11_run0_eq : (box26070_10_gram9_right.bind (run row26070Orientation.signs 4 0x5097807387a3a073)) = box26070_10_gram11_run0 := by decide +kernel

private theorem box26070_10_gram11_run : box26070_10_gram9_right.bind (run row26070Orientation.signs 4 0x5097807387a3a073) = box26070_10_gram11_run0 :=
  box26070_10_gram11_run0_eq

private def box26070_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_10_gram11_run0 0 0 1 10 (118653238481097) false).map Grid.toRows)
private def box26070_10_gram11_left : Option (Grid 12) := box26070_10_gram11_leftRows.map Grid.ofRows
private theorem box26070_10_gram11_left_eq : splitChild? row26070Orientation.signs box26070_10_gram11_run0 0 0 1 10 (118653238481097) false = box26070_10_gram11_left := by decide +kernel

private def box26070_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_10_gram11_run0 0 0 1 10 (118653238481097) true).map Grid.toRows)
private def box26070_10_gram11_right : Option (Grid 12) := box26070_10_gram11_rightRows.map Grid.ofRows
private theorem box26070_10_gram11_right_eq : splitChild? row26070Orientation.signs box26070_10_gram11_run0 0 0 1 10 (118653238481097) true = box26070_10_gram11_right := by decide +kernel

private def box26070_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_10_gram11_left.bind (run row26070Orientation.signs 7 0xba81819398404051954154a150a1))).map Grid.toRows)
private def box26070_10_gram12_run0 : Option (Grid 12) := box26070_10_gram12_run0Rows.map Grid.ofRows
private theorem box26070_10_gram12_run0_eq : (box26070_10_gram11_left.bind (run row26070Orientation.signs 7 0xba81819398404051954154a150a1)) = box26070_10_gram12_run0 := by decide +kernel

private theorem box26070_10_gram12_run : box26070_10_gram11_left.bind (run row26070Orientation.signs 7 0xba81819398404051954154a150a1) = box26070_10_gram12_run0 :=
  box26070_10_gram12_run0_eq

private def box26070_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_10_gram12_run0 0 0 3 10 (-104212211435418) false).map Grid.toRows)
private def box26070_10_gram12_left : Option (Grid 12) := box26070_10_gram12_leftRows.map Grid.ofRows
private theorem box26070_10_gram12_left_eq : splitChild? row26070Orientation.signs box26070_10_gram12_run0 0 0 3 10 (-104212211435418) false = box26070_10_gram12_left := by decide +kernel

private def box26070_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_10_gram12_run0 0 0 3 10 (-104212211435418) true).map Grid.toRows)
private def box26070_10_gram12_right : Option (Grid 12) := box26070_10_gram12_rightRows.map Grid.ofRows
private theorem box26070_10_gram12_right_eq : splitChild? row26070Orientation.signs box26070_10_gram12_run0 0 0 3 10 (-104212211435418) true = box26070_10_gram12_right := by decide +kernel

private def box26070_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_10_gram12_left.bind (run row26070Orientation.signs 1 0x91a3))).map Grid.toRows)
private def box26070_10_gram13_run0 : Option (Grid 12) := box26070_10_gram13_run0Rows.map Grid.ofRows
private theorem box26070_10_gram13_run0_eq : (box26070_10_gram12_left.bind (run row26070Orientation.signs 1 0x91a3)) = box26070_10_gram13_run0 := by decide +kernel

private theorem box26070_10_gram13_run : box26070_10_gram12_left.bind (run row26070Orientation.signs 1 0x91a3) = box26070_10_gram13_run0 :=
  box26070_10_gram13_run0_eq

def box26070_10_gram13 : Tree 12 := .close 1 0x91a3
private theorem box26070_10_gram13_checked : box26070_10_gram13.checkToFrom row26070Orientation.signs (fun _ => false) box26070_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box26070_10_gram13_run (by decide +kernel)

private def box26070_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_10_gram12_right.bind (run row26070Orientation.signs 16 0xa073709292b6b9a59783b28182719270a940713098a387a395a390a370a3a073))).map Grid.toRows)
private def box26070_10_gram14_run0 : Option (Grid 12) := box26070_10_gram14_run0Rows.map Grid.ofRows
private theorem box26070_10_gram14_run0_eq : (box26070_10_gram12_right.bind (run row26070Orientation.signs 16 0xa073709292b6b9a59783b28182719270a940713098a387a395a390a370a3a073)) = box26070_10_gram14_run0 := by decide +kernel

private theorem box26070_10_gram14_run : box26070_10_gram12_right.bind (run row26070Orientation.signs 16 0xa073709292b6b9a59783b28182719270a940713098a387a395a390a370a3a073) = box26070_10_gram14_run0 :=
  box26070_10_gram14_run0_eq

def box26070_10_gram14 : Tree 12 := .close 16 0xa073709292b6b9a59783b28182719270a940713098a387a395a390a370a3a073
private theorem box26070_10_gram14_checked : box26070_10_gram14.checkToFrom row26070Orientation.signs (fun _ => false) box26070_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box26070_10_gram14_run (by decide +kernel)

def box26070_10_gram12 : Tree 12 := .split 7 0xba81819398404051954154a150a1 3 10 (-104212211435418) box26070_10_gram13 box26070_10_gram14
private theorem box26070_10_gram12_checked : box26070_10_gram12.checkToFrom row26070Orientation.signs (fun _ => false) box26070_10_gram11_left = true :=
  Tree.checkToFrom_split_eq box26070_10_gram12_run box26070_10_gram12_left_eq box26070_10_gram12_right_eq box26070_10_gram13_checked box26070_10_gram14_checked

private def box26070_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_10_gram11_right.bind (run row26070Orientation.signs 1 0xa031))).map Grid.toRows)
private def box26070_10_gram15_run0 : Option (Grid 12) := box26070_10_gram15_run0Rows.map Grid.ofRows
private theorem box26070_10_gram15_run0_eq : (box26070_10_gram11_right.bind (run row26070Orientation.signs 1 0xa031)) = box26070_10_gram15_run0 := by decide +kernel

private theorem box26070_10_gram15_run : box26070_10_gram11_right.bind (run row26070Orientation.signs 1 0xa031) = box26070_10_gram15_run0 :=
  box26070_10_gram15_run0_eq

def box26070_10_gram15 : Tree 12 := .close 1 0xa031
private theorem box26070_10_gram15_checked : box26070_10_gram15.checkToFrom row26070Orientation.signs (fun _ => false) box26070_10_gram11_right = true :=
  Tree.checkToFrom_close_eq box26070_10_gram15_run (by decide +kernel)

def box26070_10_gram11 : Tree 12 := .split 4 0x5097807387a3a073 1 10 (118653238481097) box26070_10_gram12 box26070_10_gram15
private theorem box26070_10_gram11_checked : box26070_10_gram11.checkToFrom row26070Orientation.signs (fun _ => false) box26070_10_gram9_right = true :=
  Tree.checkToFrom_split_eq box26070_10_gram11_run box26070_10_gram11_left_eq box26070_10_gram11_right_eq box26070_10_gram12_checked box26070_10_gram15_checked

def box26070_10_gram9 : Tree 12 := .split 2 0x91a3a093 3 10 (-119021370556525) box26070_10_gram10 box26070_10_gram11
private theorem box26070_10_gram9_checked : box26070_10_gram9.checkToFrom row26070Orientation.signs (fun _ => false) box26070_10_gram8_left = true :=
  Tree.checkToFrom_split_eq box26070_10_gram9_run box26070_10_gram9_left_eq box26070_10_gram9_right_eq box26070_10_gram10_checked box26070_10_gram11_checked

private theorem box26070_10_gram16_run : box26070_10_gram8_right.bind (run row26070Orientation.signs 0 0x0) = box26070_10_gram8_right :=
  run_from_zero row26070Orientation.signs 0 box26070_10_gram8_right

private def box26070_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_10_gram8_right 0 0 1 10 (135076188474550) false).map Grid.toRows)
private def box26070_10_gram16_left : Option (Grid 12) := box26070_10_gram16_leftRows.map Grid.ofRows
private theorem box26070_10_gram16_left_eq : splitChild? row26070Orientation.signs box26070_10_gram8_right 0 0 1 10 (135076188474550) false = box26070_10_gram16_left := by decide +kernel

private def box26070_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_10_gram8_right 0 0 1 10 (135076188474550) true).map Grid.toRows)
private def box26070_10_gram16_right : Option (Grid 12) := box26070_10_gram16_rightRows.map Grid.ofRows
private theorem box26070_10_gram16_right_eq : splitChild? row26070Orientation.signs box26070_10_gram8_right 0 0 1 10 (135076188474550) true = box26070_10_gram16_right := by decide +kernel

private def box26070_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_10_gram16_left.bind (run row26070Orientation.signs 1 0x54a1))).map Grid.toRows)
private def box26070_10_gram17_run0 : Option (Grid 12) := box26070_10_gram17_run0Rows.map Grid.ofRows
private theorem box26070_10_gram17_run0_eq : (box26070_10_gram16_left.bind (run row26070Orientation.signs 1 0x54a1)) = box26070_10_gram17_run0 := by decide +kernel

private theorem box26070_10_gram17_run : box26070_10_gram16_left.bind (run row26070Orientation.signs 1 0x54a1) = box26070_10_gram17_run0 :=
  box26070_10_gram17_run0_eq

private def box26070_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_10_gram17_run0 0 0 3 10 (-57449511359705) false).map Grid.toRows)
private def box26070_10_gram17_left : Option (Grid 12) := box26070_10_gram17_leftRows.map Grid.ofRows
private theorem box26070_10_gram17_left_eq : splitChild? row26070Orientation.signs box26070_10_gram17_run0 0 0 3 10 (-57449511359705) false = box26070_10_gram17_left := by decide +kernel

private def box26070_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_10_gram17_run0 0 0 3 10 (-57449511359705) true).map Grid.toRows)
private def box26070_10_gram17_right : Option (Grid 12) := box26070_10_gram17_rightRows.map Grid.ofRows
private theorem box26070_10_gram17_right_eq : splitChild? row26070Orientation.signs box26070_10_gram17_run0 0 0 3 10 (-57449511359705) true = box26070_10_gram17_right := by decide +kernel

private def box26070_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_10_gram17_left.bind (run row26070Orientation.signs 14 0x82714051218050978193709397838271984040519541509787a395a3))).map Grid.toRows)
private def box26070_10_gram18_run0 : Option (Grid 12) := box26070_10_gram18_run0Rows.map Grid.ofRows
private theorem box26070_10_gram18_run0_eq : (box26070_10_gram17_left.bind (run row26070Orientation.signs 14 0x82714051218050978193709397838271984040519541509787a395a3)) = box26070_10_gram18_run0 := by decide +kernel

private theorem box26070_10_gram18_run : box26070_10_gram17_left.bind (run row26070Orientation.signs 14 0x82714051218050978193709397838271984040519541509787a395a3) = box26070_10_gram18_run0 :=
  box26070_10_gram18_run0_eq

private def box26070_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_10_gram18_run0 0 0 1 10 (116812818796308) false).map Grid.toRows)
private def box26070_10_gram18_left : Option (Grid 12) := box26070_10_gram18_leftRows.map Grid.ofRows
private theorem box26070_10_gram18_left_eq : splitChild? row26070Orientation.signs box26070_10_gram18_run0 0 0 1 10 (116812818796308) false = box26070_10_gram18_left := by decide +kernel

private def box26070_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_10_gram18_run0 0 0 1 10 (116812818796308) true).map Grid.toRows)
private def box26070_10_gram18_right : Option (Grid 12) := box26070_10_gram18_rightRows.map Grid.ofRows
private theorem box26070_10_gram18_right_eq : splitChild? row26070Orientation.signs box26070_10_gram18_run0 0 0 1 10 (116812818796308) true = box26070_10_gram18_right := by decide +kernel

private def box26070_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_10_gram18_left.bind (run row26070Orientation.signs 2 0x54a1a051))).map Grid.toRows)
private def box26070_10_gram19_run0 : Option (Grid 12) := box26070_10_gram19_run0Rows.map Grid.ofRows
private theorem box26070_10_gram19_run0_eq : (box26070_10_gram18_left.bind (run row26070Orientation.signs 2 0x54a1a051)) = box26070_10_gram19_run0 := by decide +kernel

private theorem box26070_10_gram19_run : box26070_10_gram18_left.bind (run row26070Orientation.signs 2 0x54a1a051) = box26070_10_gram19_run0 :=
  box26070_10_gram19_run0_eq

private def box26070_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_10_gram19_run0 0 0 3 10 (-73426281837008) false).map Grid.toRows)
private def box26070_10_gram19_left : Option (Grid 12) := box26070_10_gram19_leftRows.map Grid.ofRows
private theorem box26070_10_gram19_left_eq : splitChild? row26070Orientation.signs box26070_10_gram19_run0 0 0 3 10 (-73426281837008) false = box26070_10_gram19_left := by decide +kernel

private def box26070_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_10_gram19_run0 0 0 3 10 (-73426281837008) true).map Grid.toRows)
private def box26070_10_gram19_right : Option (Grid 12) := box26070_10_gram19_rightRows.map Grid.ofRows
private theorem box26070_10_gram19_right_eq : splitChild? row26070Orientation.signs box26070_10_gram19_run0 0 0 3 10 (-73426281837008) true = box26070_10_gram19_right := by decide +kernel

private def box26070_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_10_gram19_left.bind (run row26070Orientation.signs 32 0x21b882a7a29792b6b296b1a5b9759541ba21b72192a091a0a2902180a94092b6b296b97590a3a07380737092b72192b6b296b975b2818271b72192a0a297b296b97592a1a27195412180b7a8a29792b6b9759173ba81b281827195412180a940b7a88193978391738271405150a498a387a390a3a093a0734051))).map Grid.toRows)
private def box26070_10_gram20_run0 : Option (Grid 12) := box26070_10_gram20_run0Rows.map Grid.ofRows
private theorem box26070_10_gram20_run0_eq : (box26070_10_gram19_left.bind (run row26070Orientation.signs 32 0x21b882a7a29792b6b296b1a5b9759541ba21b72192a091a0a2902180a94092b6b296b97590a3a07380737092b72192b6b296b975b2818271b72192a0a297b296b97592a1a27195412180b7a8a29792b6b9759173ba81b281827195412180a940b7a88193978391738271405150a498a387a390a3a093a0734051)) = box26070_10_gram20_run0 := by decide +kernel

private def box26070_10_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_10_gram20_run0.bind (run row26070Orientation.signs 29 0x21b882a7a29792b6b296b1a5b9759541ba21b72192a091a0a2902180a94092b6b296b97590a3a07380737092b72192b6b296b975b2818271b721))).map Grid.toRows)
private def box26070_10_gram20_run32 : Option (Grid 12) := box26070_10_gram20_run32Rows.map Grid.ofRows
private theorem box26070_10_gram20_run32_eq : (box26070_10_gram20_run0.bind (run row26070Orientation.signs 29 0x21b882a7a29792b6b296b1a5b9759541ba21b72192a091a0a2902180a94092b6b296b97590a3a07380737092b72192b6b296b975b2818271b721)) = box26070_10_gram20_run32 := by decide +kernel

private theorem box26070_10_gram20_run : box26070_10_gram19_left.bind (run row26070Orientation.signs 61 0x21b882a7a29792b6b296b1a5b9759541ba21b72192a091a0a2902180a94092b6b296b97590a3a07380737092b72192b6b296b975b2818271b72192a0a297b296b97592a1a27195412180b7a8a29792b6b9759173ba81b281827195412180a940b7a88193978391738271405150a498a387a390a3a093a0734051) = box26070_10_gram20_run32 :=
  run_from_eq row26070Orientation.signs 32 29 0x21b882a7a29792b6b296b1a5b9759541ba21b72192a091a0a2902180a94092b6b296b97590a3a07380737092b72192b6b296b975b2818271b72192a0a297b296b97592a1a27195412180b7a8a29792b6b9759173ba81b281827195412180a940b7a88193978391738271405150a498a387a390a3a093a0734051 box26070_10_gram20_run0_eq (box26070_10_gram20_run32_eq)

def box26070_10_gram20 : Tree 12 := .close 61 0x21b882a7a29792b6b296b1a5b9759541ba21b72192a091a0a2902180a94092b6b296b97590a3a07380737092b72192b6b296b975b2818271b72192a0a297b296b97592a1a27195412180b7a8a29792b6b9759173ba81b281827195412180a940b7a88193978391738271405150a498a387a390a3a093a0734051
private theorem box26070_10_gram20_checked : box26070_10_gram20.checkToFrom row26070Orientation.signs (fun _ => false) box26070_10_gram19_left = true :=
  Tree.checkToFrom_close_eq box26070_10_gram20_run (by decide +kernel)

private def box26070_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_10_gram19_right.bind (run row26070Orientation.signs 5 0xa031a130a310a083a031))).map Grid.toRows)
private def box26070_10_gram21_run0 : Option (Grid 12) := box26070_10_gram21_run0Rows.map Grid.ofRows
private theorem box26070_10_gram21_run0_eq : (box26070_10_gram19_right.bind (run row26070Orientation.signs 5 0xa031a130a310a083a031)) = box26070_10_gram21_run0 := by decide +kernel

private theorem box26070_10_gram21_run : box26070_10_gram19_right.bind (run row26070Orientation.signs 5 0xa031a130a310a083a031) = box26070_10_gram21_run0 :=
  box26070_10_gram21_run0_eq

def box26070_10_gram21 : Tree 12 := .close 5 0xa031a130a310a083a031
private theorem box26070_10_gram21_checked : box26070_10_gram21.checkToFrom row26070Orientation.signs (fun _ => false) box26070_10_gram19_right = true :=
  Tree.checkToFrom_close_eq box26070_10_gram21_run (by decide +kernel)

def box26070_10_gram19 : Tree 12 := .split 2 0x54a1a051 3 10 (-73426281837008) box26070_10_gram20 box26070_10_gram21
private theorem box26070_10_gram19_checked : box26070_10_gram19.checkToFrom row26070Orientation.signs (fun _ => false) box26070_10_gram18_left = true :=
  Tree.checkToFrom_split_eq box26070_10_gram19_run box26070_10_gram19_left_eq box26070_10_gram19_right_eq box26070_10_gram20_checked box26070_10_gram21_checked

private def box26070_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_10_gram18_right.bind (run row26070Orientation.signs 24 0x321021b832a7a297219792b6b2968193b281b97192718271a9412180b7a8b1a591a4819397839173ba81827121809840))).map Grid.toRows)
private def box26070_10_gram22_run0 : Option (Grid 12) := box26070_10_gram22_run0Rows.map Grid.ofRows
private theorem box26070_10_gram22_run0_eq : (box26070_10_gram18_right.bind (run row26070Orientation.signs 24 0x321021b832a7a297219792b6b2968193b281b97192718271a9412180b7a8b1a591a4819397839173ba81827121809840)) = box26070_10_gram22_run0 := by decide +kernel

private theorem box26070_10_gram22_run : box26070_10_gram18_right.bind (run row26070Orientation.signs 24 0x321021b832a7a297219792b6b2968193b281b97192718271a9412180b7a8b1a591a4819397839173ba81827121809840) = box26070_10_gram22_run0 :=
  box26070_10_gram22_run0_eq

def box26070_10_gram22 : Tree 12 := .close 24 0x321021b832a7a297219792b6b2968193b281b97192718271a9412180b7a8b1a591a4819397839173ba81827121809840
private theorem box26070_10_gram22_checked : box26070_10_gram22.checkToFrom row26070Orientation.signs (fun _ => false) box26070_10_gram18_right = true :=
  Tree.checkToFrom_close_eq box26070_10_gram22_run (by decide +kernel)

def box26070_10_gram18 : Tree 12 := .split 14 0x82714051218050978193709397838271984040519541509787a395a3 1 10 (116812818796308) box26070_10_gram19 box26070_10_gram22
private theorem box26070_10_gram18_checked : box26070_10_gram18.checkToFrom row26070Orientation.signs (fun _ => false) box26070_10_gram17_left = true :=
  Tree.checkToFrom_split_eq box26070_10_gram18_run box26070_10_gram18_left_eq box26070_10_gram18_right_eq box26070_10_gram19_checked box26070_10_gram22_checked

private def box26070_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_10_gram17_right.bind (run row26070Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box26070_10_gram23_run0 : Option (Grid 12) := box26070_10_gram23_run0Rows.map Grid.ofRows
private theorem box26070_10_gram23_run0_eq : (box26070_10_gram17_right.bind (run row26070Orientation.signs 1 0x87a3)) = box26070_10_gram23_run0 := by decide +kernel

private theorem box26070_10_gram23_run : box26070_10_gram17_right.bind (run row26070Orientation.signs 1 0x87a3) = box26070_10_gram23_run0 :=
  box26070_10_gram23_run0_eq

def box26070_10_gram23 : Tree 12 := .close 1 0x87a3
private theorem box26070_10_gram23_checked : box26070_10_gram23.checkToFrom row26070Orientation.signs (fun _ => false) box26070_10_gram17_right = true :=
  Tree.checkToFrom_close_eq box26070_10_gram23_run (by decide +kernel)

def box26070_10_gram17 : Tree 12 := .split 1 0x54a1 3 10 (-57449511359705) box26070_10_gram18 box26070_10_gram23
private theorem box26070_10_gram17_checked : box26070_10_gram17.checkToFrom row26070Orientation.signs (fun _ => false) box26070_10_gram16_left = true :=
  Tree.checkToFrom_split_eq box26070_10_gram17_run box26070_10_gram17_left_eq box26070_10_gram17_right_eq box26070_10_gram18_checked box26070_10_gram23_checked

private def box26070_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_10_gram16_right.bind (run row26070Orientation.signs 11 0xb2969276b281b97192718271b7a8b1a591a487a1ba81))).map Grid.toRows)
private def box26070_10_gram24_run0 : Option (Grid 12) := box26070_10_gram24_run0Rows.map Grid.ofRows
private theorem box26070_10_gram24_run0_eq : (box26070_10_gram16_right.bind (run row26070Orientation.signs 11 0xb2969276b281b97192718271b7a8b1a591a487a1ba81)) = box26070_10_gram24_run0 := by decide +kernel

private theorem box26070_10_gram24_run : box26070_10_gram16_right.bind (run row26070Orientation.signs 11 0xb2969276b281b97192718271b7a8b1a591a487a1ba81) = box26070_10_gram24_run0 :=
  box26070_10_gram24_run0_eq

def box26070_10_gram24 : Tree 12 := .close 11 0xb2969276b281b97192718271b7a8b1a591a487a1ba81
private theorem box26070_10_gram24_checked : box26070_10_gram24.checkToFrom row26070Orientation.signs (fun _ => false) box26070_10_gram16_right = true :=
  Tree.checkToFrom_close_eq box26070_10_gram24_run (by decide +kernel)

def box26070_10_gram16 : Tree 12 := .split 0 0x0 1 10 (135076188474550) box26070_10_gram17 box26070_10_gram24
private theorem box26070_10_gram16_checked : box26070_10_gram16.checkToFrom row26070Orientation.signs (fun _ => false) box26070_10_gram8_right = true :=
  Tree.checkToFrom_split_eq box26070_10_gram16_run box26070_10_gram16_left_eq box26070_10_gram16_right_eq box26070_10_gram17_checked box26070_10_gram24_checked

def box26070_10_gram8 : Tree 12 := .split 16 0x2130321032712130321032712130321032712130321032712130b1a5ba813271 3 10 (-89403052314311) box26070_10_gram9 box26070_10_gram16
private theorem box26070_10_gram8_checked : box26070_10_gram8.checkToFrom row26070Orientation.signs (fun _ => false) box26070_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box26070_10_gram8_run box26070_10_gram8_left_eq box26070_10_gram8_right_eq box26070_10_gram9_checked box26070_10_gram16_checked

def box26070_10_gram0 : Tree 12 := .split 10 0x9173a194a9848193978395719541543143809840 1 10 (98549449118066) box26070_10_gram1 box26070_10_gram8
private theorem box26070_10_gram0_checked : box26070_10_gram0.checkToFrom row26070Orientation.signs (fun _ => false) box26070_10_start = true :=
  Tree.checkToFrom_split_eq box26070_10_gram0_run box26070_10_gram0_left_eq box26070_10_gram0_right_eq box26070_10_gram1_checked box26070_10_gram8_checked

def box26070_10 : CoherenceTree 12 := .box box26070_10_gram0

theorem box26070_10_checked : box26070_10.withAngles row26070Pattern row26070Orientation.signs row26070Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26070Pattern) (s := row26070Orientation.signs) (cuts := row26070Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box26070_10_gram0)
    box26070_10_start_eq box26070_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
